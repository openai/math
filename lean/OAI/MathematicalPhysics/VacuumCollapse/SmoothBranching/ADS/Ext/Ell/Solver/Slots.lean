module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Grade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reduced-equation slots

The solver uses an explicit jet identity with an elliptic tweak in
the time direction. We work simultaneously in real and zoom calculus.
The homogeneity of all lower terms (already encoded for pieces in
`Reduced.Grade`) is very important.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Reduced Cal EE.Spot
open EE (half)
open scoped Matrix

abbrev Index4 := Fin 4
abbrev Vec4 := Vec Index4
abbrev Mx4 := Mx Index4

section
variable {F : Type} [Field F] [Algebra ℚ F]

/-- Adjusted inverse, elliptic in our region. -/
def tilt (g : Mx4 F) : Mx4 F :=
  g⁻¹ + Matrix.single 0 0 100

section
variable (μ Λ : F) (b : MS Index4 F) (v : Vec4 F) (dv : Index4 → Vec4 F)

/-- Recover the reduced Einstein density. -/
def denSlot (g : MS Index4 F) : Mx4 F :=
  (2 * μ) • EE.raise g.1⁻¹
    (EE.rev g.1 g.1⁻¹ (redForm g b + sym (gamma g) v dv) + Λ • g.1)

/-- Recover the principal contraction when `denSlot ... = S`. -/
def forceSlot (g : Mx4 F) (dg : Index4 → Mx4 F) (S : Mx4 F) : Mx4 F :=
  (2 : F) •
    (redLower g dg b + sym (EE.christ g⁻¹ dg) v dv -
      EE.rev g g⁻¹ (EE.raise g ((half * μ⁻¹) • S) - Λ • g))

private theorem cancel (hμ : μ ≠ 0) : (half * μ⁻¹) * (2 * μ) = 1 := by
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hμ, mul_one, EE.half_mul_two]

private theorem finish (a b c : Mx4 F) :
    c = (2 : F) • (a + b - (a - (half : F) • c + b)) := by
  rw [add_sub_add_right_eq_sub, sub_sub_cancel, smul_smul, EE.two_mul_half, one_smul]

theorem forceSlot_eq {g : MS Index4 F} (hg : EE.IsMetric g.1) (hμ : μ ≠ 0) :
    tr g.1⁻¹ g.2.2 = forceSlot μ Λ b v dv g.1 g.2.1 (denSlot μ Λ b v dv g) := by
  rw [forceSlot, denSlot, smul_smul, cancel _ hμ, one_smul, hg.lower_raise, add_sub_cancel_right,
    hg.rev_rev (by simp)]
  exact finish ..

end

omit [Algebra ℚ F] in
theorem tr_tilt (g : Mx4 F) {H : Index4 → Index4 → Mx4 F} (zero : H 0 0 = 0) :
    tr (tilt g) H = tr g⁻¹ H := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tilt, Matrix.add_apply, Matrix.single, Matrix.of_apply]
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rw [zero, smul_zero, smul_zero]
  · rw [add_zero]

variable [Streets F] [Spots F F] [LinearOrder F] [IsStrictOrderedRing F]
  [City F] [Laws F F] [GaugeTheory]
  {g b : Vec4 F → Mx4 F} {x : Vec4 F} {H : Vec4 F → Vec4 F} {Λ : F}

theorem denSlot_field (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hh : niceV H x) :
    DeT.redDen Λ (vol g) g b H x =
      denSlot (vol g x) Λ (ms b x) (H x) (dv H x) (ms g x) := by
  rw [hg.reduced.redDen_eq, hg.reduced.red_eq hb hh]; rfl

theorem forceSlot_field (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hh : niceV H x)
    (zero : ddm g x 0 0 = 0)
    {S} (sol : DeT.redDen Λ (vol g) g b H x = S) :
    tr (tilt (g x)) (ddm g x) =
      forceSlot (vol g x) Λ (ms b x) (H x) (dv H x) (g x) (dm g x) S := by
  rw [tr_tilt _ zero, ← sol, denSlot_field hg hb hh]
  exact forceSlot_eq _ _ _ _ _ (g := ms g x) hg.isMetric hg.vol_ne

end

/-! ## Homogeneous tests -/

variable {A F : Type} [Field F] [Algebra ℚ F]
  (P : Grade (fun _ : A => F))

private theorem gradeRev {g u h : A → Mx4 F} (hg : P.mx 0 g) (hu : P.mx 0 u)
    (hh : P.mx 2 h) : P.mx 2 (fun a => EE.rev (g a) (u a) (h a)) := by
  have hp : P.ok 2 (fun a => EE.pair (u a) (h a)) :=
    P.sum fun i => P.sum fun j => P.mul (hu i j) (hh i j)
  exact fun i j => P.sub (hh i j) (P.mul (P.mul P.half hp) (hg i j))

variable {μ Λ : A → F} {b : A → MS Index4 F} {v : A → Vec4 F} {d : A → Index4 → Vec4 F}

theorem gradeDen (hμ : P.ok 0 μ) (hl : P.ok 2 Λ)
    (hb : P.OnMetric 1 b) (hv : P.vec 1 v) (hd : P.dv 2 d)
    {g : A → MS Index4 F} (hg : P.OnMetric 1 g) :
    P.mx 2 (fun a => denSlot (μ a) (Λ a) (b a) (v a) (d a) (g a)) := by
  have h := P.redForm hg hb
  have hs := P.sym (P.gamma hg) hv hd
  intro i j
  unfold denSlot EE.raise
  refine P.mul (P.mul P.two hμ) (P.mm (P.mm (q:=2) hg.inv ?_) hg.inv i j)
  exact fun k l => P.add (gradeRev P hg.val hg.inv (fun i j => P.add (h i j) (hs i j)) k l)
    (P.mul hl (hg.val k l))

theorem gradeForce (hμ : P.ok 0 (fun a => (μ a)⁻¹)) (hl : P.ok 2 Λ)
    (hb : P.OnMetric 1 b) (hv : P.vec 1 v) (hd : P.dv 2 d)
    {g S} {D} (hg : P.mx (ι := Index4) 0 g) (hu : P.mx 0 (fun a => (g a)⁻¹)) (hdg : P.dm 1 D)
    (hs : P.mx 2 S) :
    P.mx 2 (fun a => forceSlot (μ a) (Λ a) (b a) (v a) (d a) (g a) (D a) (S a)) := by
  intro i j
  refine P.mul P.two (P.sub (P.add (P.redLower hg hu hdg hb i j)
    (P.sym (P.christ hu hdg) hv hd i j)) (gradeRev P hg hu ?_ i j))
  exact fun k l => P.sub (P.mm (P.mm hg (fun i j => P.mul (P.mul P.half hμ) (hs i j))) hg k l)
    (P.mul hl (hg k l))

/-! ## Ellipticity around the Schwarzschild solution -/

open Matrix

omit [Algebra ℚ F] in
theorem tilt_lower [LinearOrder F] [IsStrictOrderedRing F]
    {g : Mx4 F} {r : F} (hr : 2.1 ≤ r)
    {t n : Vec4 F} (ht : ∀ i, t i = if i = 0 then 1 else 0) (hn : n ⬝ᵥ n = 1)
    (inv : g⁻¹ = diagonal (fun i => if i.val = 0 then -1 else 1)
      - (2 / r) • vecMulVec n n - (2 / (r - 2)) • vecMulVec t t)
    (v : Vec4 F) : 1/100 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (tilt g *ᵥ v) := by
  have decomp : tilt g = 1 - (2 / r) • vecMulVec n n
      + (98 - 2 / (r-2)) • vecMulVec t t := by
    rw [tilt, inv]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_apply, Matrix.smul_apply,
      smul_eq_mul, vecMulVec_apply, single, of_apply, one_apply, ht]
    by_cases h : i = j
    · subst j
      by_cases h : i = 0
      · simp [h]; ring
      · simp [h, Ne.symm h]
    · by_cases hi : i = 0
      · subst i
        simp [h, Ne.symm h]
      · simp [h, hi, Ne.symm hi]
  have form (u) : v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v)^2 := by
    rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm v, pow_two]; rfl
  simp only [decomp, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, form, smul_eq_mul]
  have hsq : (n ⬝ᵥ v)^2 ≤ v ⬝ᵥ v := by
    have hs : (n ⬝ᵥ v)^2 ≤ (n ⬝ᵥ n) * (v ⬝ᵥ v) := by
      simpa only [pow_two, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ n v
    rwa [hn, one_mul] at hs
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ (by linarith only [hr])).mpr (by linarith only [hr]))) (sq_nonneg _))
  rw [le_sub_comm, ← one_sub_mul]
  exact mul_le_mul ((div_le_iff₀ (by linarith only [hr])).mpr (by linarith only [hr]))
    hsq (sq_nonneg _) (by norm_num)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Solver
