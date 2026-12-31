module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Pert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatPertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bilinear gain to passing test

Criterion on frequency and prices used in the statistical residual estimate
([V] D7) and in releasing the mean stress. The key case is two hard inputs,
where we give a simple interpolated sufficient condition.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped StableAttractors.Price

open Stat
attribute [local instance] Run.curr

variable [Cut] [Run]

omit [Run] in
lemma threshold :
    1 < Uexp ∧ Uexp ≤ 1 + 1e-18 ∧ radExp = -1 - 1e-12 ∧ Iexp = 1 - 1e-10 := by
  unfold Uexp radExp Iexp
  price

/-- Surcharge beyond the hard frequency. -/
@[expose] def surcharge (i : ℝ) := (baseReg + 1 : ℝ) * max (i - 1) 0

omit [Run] in
lemma surcharge_zero {i : ℝ} (h : i ≤ 1) : surcharge i = 0 := by
  rw [surcharge, max_eq_right (sub_nonpos.mpr h), mul_zero]

/-- Contract two waves on a noise label (or pair ordinary fields), one hard
and one of frequency exponent j. a,A price of first wave and its equation;
b,B second wave and equation. We require, at every output r:
either the raw source passes directly, or both raw and improved costs pass
the lifted tests. The +0 is the vertex fee. -/
@[expose] def Meet (j a A b B : ℝ) : Prop :=
  0 < j ∧ j ≤ Uexp ∧ a ≤ A - 1 ∧ b ≤ B - j ∧
  ∀ r : ℝ, 0 ≤ r → r ≤ max 1 j → (j < 1 → 1 ≤ r) →
    (a+b+0+2*max 1 j) + 0.505*r + surcharge r < radExp ∨
    (0 < r ∧ (a+b+0+2*max 1 j) - 0.465*r < radExp ∧
     (A+B+0+ |1-j| + 2*(max 1 j - 1) - min 1 (min j r) - r) +
        1.505*r + surcharge r < radExp)

variable {c : ℋ Cell} {j a A b B : ℝ} {x y : ℋ Met}
variable {J : ℋ Type} [∀ [Cur], Fintype J] [∀ [Cur], Nonempty J]

lemma normal_contraction (hc : Roll.Background c)
    (hJ : Few N J) {f g : ℋ (J → Met)}
    (hf : Price 1 1 .sup a (fun (_ : Unit) i (_ : Unit) => f i))
    (hg : Price j j .slice b (fun (_ : Unit) i (_ : Unit) => g i))
    (hF : Price 1 1 .sup A (fun (_ : Unit) i (_ : Unit) => Tay.Lop c.g c.g (f i)))
    (hG : Price j j .slab B (fun (_ : Unit) i (_ : Unit) => Tay.Lop c.g c.g (g i)))
    (h : Meet j a A b B) :
    Pass c.g (∑ i, Tay.Qop c.g (f i) (g i)) := by
  obtain ⟨hj, hj', ha, hb, h⟩ := h
  replace hg := hg.swap trivial
  replace hG := hG.swap trivial
  let l := if j < 1 then (1 : ℝ) else 0
  have hl : Lower l 1 1 j j := by
    unfold l
    split
    · exact .inr (.inr ⟨by assumption, le_rfl⟩)
    · exact .inl le_rfl
  have raw := Price.Qop hc .slice (.const _) (.const _) hJ zero_le_one hj.le hl hf hg
  refine Pass.of_dyPass (raw.packet () () ()) ?_
  intro k r hr hl' hr' hk
  have hraw := (raw.dyPass (.const _) (.const _) hk).band_mono
    (le_max_right ..) (min_le_right ..)
  have hU : r ≤ Uexp := by price [threshold]
  rcases h r hr hr' (fun hj => by simpa only [l, ite_eq_left hj] using hl') with hd | ⟨hr, hd, he⟩
  · exact Pass.direct c.g hr hraw.toSlab hd
  · have himp := bilinear_gain hc .slab (.const _) (.const _) hJ zero_lt_one hj hr
      (by price [threshold]) hk (hf.up ha) hF (hg.up hb) hG
    exact Pass.of_ray hc hr hU hraw.toSlab himp hd he

lemma normal (hc : Roll.Background c)
    (hx : Cost 1 1 .sup a x) (hy : Cost j j .slice b y)
    (hX : Cost 1 1 .sup A (Tay.Lop c.g c.g x))
    (hY : Cost j j .slab B (Tay.Lop c.g c.g y))
    (h : Meet j a A b B) :
    Pass c.g (Tay.Qop c.g x y) := by
  simpa using normal_contraction hc (.const Unit)
    (f := fun _ => x) (g := fun _ => y) hx hy hX hY h

omit [Run] in
lemma meet_hard (h : a ≤ A - 1 ∧ b ≤ B - 1 ∧
    0.495*(a+b+2) + 0.505*(A+B) < radExp) : Meet 1 a A b B := by
  refine ⟨zero_lt_one, threshold.1.le, h.1, h.2.1, ?_⟩
  intro r hr hr' _
  price [surcharge_zero (by price : r ≤ 1)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh
