module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Moving planes and character products

Algebraic steps in *When is the determinant an isomorphism on a McKay
critical group?* The norm argument starts after bounding all conjugates.
The star-ring argument starts after obtaining idempotence of the compression.
-/

@[expose] public section

namespace MovingPlanes

/-- A product of numbers in [0,1] which is at least one has every factor one.
Apply this to the conjugates of a nonzero algebraic integer. -/
theorem norm_rigidity {ι R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (s : Finset ι) (x : ι → R) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hn : 1 ≤ ∏ i ∈ s, x i) {j : ι} (hj : j ∈ s) : x j = 1 := by
  classical
  have hrest : (∏ i ∈ s.erase j, x i) ≤ (1 : R) := by
    apply Finset.prod_le_one₀
    · exact fun i hi => (hx i (Finset.mem_of_mem_erase hi)).1
    · exact fun i hi => (hx i (Finset.mem_of_mem_erase hi)).2
  apply le_antisymm (hx j hj).2
  calc
    1 ≤ ∏ i ∈ s, x i := hn
    _ = x j * ∏ i ∈ s.erase j, x i := (Finset.mul_prod_erase s x hj).symm
    _ ≤ x j * 1 := mul_le_mul_of_nonneg_left hrest (hx j hj).1
    _ = x j := mul_one _

/-- In a proper star ring, self-adjoint idempotents commute when the
compression of the second to the first is idempotent. -/
theorem commuting_projections {R : Type*} [Ring R] [StarRing R] [IsProperStar R]
    {p q : R} (hp : p * p = p) (hq : q * q = q)
    (hp' : star p = p) (hq' : star q = q)
    (hc : p * q * p * (p * q * p) = p * q * p) : p * q = q * p := by
  let x := q * p - p * q * p
  have hpx : p * x = 0 := by
    unfold x
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hp, sub_self]
  have hpqx : p * q * x = 0 := by
    have hcomp : p * q * (p * q * p) = p * q * p := by
      simpa only [← mul_assoc, mul_assoc (p * q) p p, hp] using hc
    unfold x
    rw [mul_sub, hcomp, ← mul_assoc, mul_assoc p q q, hq, sub_self]
  have hx : x = 0 := by
    apply star_mul_self_eq_zero.mp
    have hs : star x = p * q - p * q * p := by
      unfold x
      simp only [star_sub, star_mul, hp', hq', mul_assoc]
    rw [hs, sub_mul, hpqx, mul_assoc, hpx, mul_zero, sub_self]
  have hqp := sub_eq_zero.mp hx
  have hpq := congrArg star hqp
  simp only [star_mul, hp', hq', ← mul_assoc] at hpq
  exact hpq.trans hqp.symm

/-- The fixed set of a product of commuting elements of coprime orders
is the intersection of their fixed sets, for any group action. -/
theorem fixed_product {G X : Type*} [Group G] [MulAction G X]
    {g h : G} (hc : Commute g h) (ho : Nat.Coprime (orderOf g) (orderOf h))
    (v : X) : (g * h) • v = v ↔ g • v = v ∧ h • v = v := by
  constructor
  · intro hv
    have hpow (n : ℕ) : (g * h) ^ n • v = v := by
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ, mul_smul, hv, ih]
    obtain ⟨a, ha⟩ := exists_pow_eq_self_of_coprime ho.symm
    obtain ⟨b, hb⟩ := exists_pow_eq_self_of_coprime ho
    have hg := hpow (orderOf h * a)
    have hh := hpow (orderOf g * b)
    rw [pow_mul, hc.mul_pow, pow_orderOf_eq_one, mul_one, ha] at hg
    rw [pow_mul, hc.mul_pow, pow_orderOf_eq_one, one_mul, hb] at hh
    exact ⟨hg, hh⟩
  · rintro ⟨hg, hh⟩
    rw [mul_smul, hh, hg]

/-- The bound for the number k of nonidentity q-classes in Section 7. -/
theorem class_bound {b m k a : ℕ} (hb : 2 ≤ b) (hm : b ≤ m) (ha : a ≤ b)
    (hprod : m ^ k ≤ b * a) : k ≤ 2 := by
  by_contra! hk
  have hh : b ^ 3 ≤ b ^ 2 := calc
    b ^ 3 ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
    _ ≤ m ^ k := Nat.pow_le_pow_left hm k
    _ ≤ b * a := hprod
    _ ≤ b ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left b ha
  have hpos : 0 < b ^ 2 := Nat.pow_pos (by omega)
  rw [pow_succ b 2] at hh
  nlinarith

/-- Both inequalities are saturated in the two-class case. -/
theorem two_classes {b m a : ℕ} (hb : 2 ≤ b) (hm : b ≤ m) (ha : a ≤ b)
    (hprod : m ^ 2 ≤ b * a) : m = b ∧ a = b := by
  constructor
  · nlinarith
  · nlinarith

/-- Counting the cyclic subgroups of a rank two abelian p-group.
Here h ≥ 3b + 2(a-b) is the elementary counting bound in Section 8. -/
theorem equal_exponents {a b h : ℕ} (hab : b ≤ a)
    (hl : 3 * b + 2 * (a - b) ≤ h) (hu : 2 * h ≤ 3 * (a + b)) :
    a = b ∧ h = 3 * b := by
  omega

#print axioms norm_rigidity
#print axioms commuting_projections
#print axioms fixed_product
#print axioms class_bound
#print axioms two_classes
#print axioms equal_exponents

end MovingPlanes
