module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarEstimates
import Mathlib.Tactic.Linarith

/-! Infinitesimal relative to growth class. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {p : V → Prop}

def Mist (p : V → Prop) (x : V) : Prop :=
  ∀ ⦃r⦄, 0 ≤ r → p r → x * r < 1

lemma Mist.zero : Mist p 0 := by intro r _ _; simp

lemma Mist.mono {x y} (hx : Mist p x) (h : y ≤ x) : Mist p y :=
  fun _ hr k => lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hr) (hx hr k)

instance [AddCut p] : AddCut (Mist p) where
  zero := Mist.zero
  mono _ h f := f.mono h
  add _ _ hx hy := by
    intro r hr k
    have a := AddCut.add (p := p) hr hr k k
    have h := hx (add_nonneg hr hr) a
    have g := hy (add_nonneg hr hr) a
    linarith

instance [MulTo p p p] : MulTo (Mist p) p (Mist p) where
  mul _ h hx hy := by
    intro r hr k
    rw [mul_assoc]
    exact hx (mul_nonneg h hr) (MulTo.mul (p := p) (q := p) h hr hy k)

instance [MulTo p p p] : MulTo p (Mist p) (Mist p) where
  mul a b hx hy := by
    rw [mul_comm]
    exact MulTo.mul (p := Mist p) (q := p) b a hy hx

variable [Alcove p] {x : V}

lemma Mist.lt_one (h : Mist p x) : x < 1 :=
  (mul_one x) ▸ h zero_le_one OneCut.one

lemma Mist.cheaper : BoundLE (Mist p) p :=
  fun _ hx h => AddCut.mono hx h.lt_one.le OneCut.one

lemma mist_inv (hx : 0 ≤ x) (n : ¬ p x) : Mist p x⁻¹ := by
  have : 0 < x := hx.lt_of_ne (by rintro rfl; exact n AddCut.zero)
  intro r _ k
  rw [inv_mul_lt_iff₀ this,mul_one, ← not_le]
  exact fun h => n (AddCut.mono hx h k)

lemma Mist.of_sq (h : Mist p (x*x)) : Mist p x := by
  intro r hr k
  by_contra! ge
  exact (h (mul_nonneg hr hr) (MulTo.mul (p := p) (q := p) hr hr k k)).not_ge
    (by rw [mul_mul_mul_comm]; exact one_le_mul_of_one_le_of_one_le ge ge)

variable {K : Type} [Field K] [Readout V K]

lemma Holds.near_ne {z : K} (h : Holds (Mist p) (z-1)) : z ≠ 0 := by
  have := Mist.lt_one h
  rintro rfl
  rw [zero_sub,AbsoluteValue.map_neg,map_one] at this
  exact lt_irrefl _ this

lemma Holds.near_inv {z : K} (h : Holds (Mist p) (z-1)) : Holds p z⁻¹ := by
  by_contra n
  have a := mist_inv ((abv V).nonneg _) n
  rw [map_inv₀,inv_inv] at a
  have t := show Holds (Mist p) z from a
  simpa using Mist.lt_one (t.sub h)

end OAI.AlgebraicGeometry.ZilberPink.Availability
