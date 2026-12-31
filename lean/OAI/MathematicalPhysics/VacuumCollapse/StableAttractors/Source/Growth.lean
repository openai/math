module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import Mathlib.Analysis.Calculus.MeanValue

-- internal

/-!
# Bounds on the frame propagator

Triangular estimates for action coordinates (`prop_action` gives the conjugacy).
`growth`: both time directions; also `growth_low` for the quotient propagator.
`growth_high`: exponential decay forward on the kernel (included to show
what happens to the extra high-degree rows).

Common argument (`bound`): parameterize the time segment by `0 ≤ u ≤ 1`.
With target exponent `R` separated from all diagonals of interest by at least
`|t-s| G` (diagonals scaled to the segment), bound rows of height `< n` by

    (1+C/G)^n exp(Ru) · initial norm

with `C` bounding the original matrix. This pays for the off-diagonal
couplings (`defect`) to lower rows by scalar comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open Cyl Set

-- begin internal

open Real (exp)

-- Scalar barrier with an arbitrary sign on the diagonal.

private theorem compare {y y' : ℝ → ℝ} {a r B : ℝ}
    (hd : ∀ u ∈ Icc 0 1, HasDerivAt y (y' u) u)
    (hz : |y 0| ≤ B)
    (hf : ∀ u ∈ Icc 0 1, |y' u - a*y u| ≤ (r-a)*B*exp (r*u)) :
    ∀ u ∈ Icc 0 1, |y u| ≤ B*exp (r*u) := by
  have he (r u) : HasDerivAt (fun t => exp (r*t)) (r*exp (r*u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id' u).const_mul r).exp
  have hy (u) (hu : u ∈ Icc 0 1) :
      HasDerivAt (fun t => y t * exp (-a*t)) ((y' u - a*y u)*exp (-a*u)) u :=
    ((hd u hu).mul (he _ _)).congr_deriv (by ring)
  intro u hu
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun u hu => (hy u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hy u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (by simpa using hz) (fun u => (he (r-a) u).const_mul B) ?_ hu
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, sub_eq_add_neg, add_mul, Real.exp_add,
      ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (Real.exp_pos _)
  · intro u hu
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    apply (mul_le_mul_of_nonneg_right (hf u (Ico_subset_Icc_self hu)) (Real.exp_pos _).le).trans
    exact le_of_eq (by rw [sub_eq_add_neg, add_mul r (-a) u, Real.exp_add]; ring)

-- Operator norm controls the off-diagonal remainder by earlier rows.

private theorem defect {c : Config} {v : Rates} {A : Frame c →L[ℝ] Frame c} {P : Mat 2}
    (hm : FrameMatrix v P A) (r : Row c) {x : Frame c} {B : ℝ} (hb : 0 ≤ B)
    (hx : ∀ s : Row c, s.height < r.height → |s.get x| ≤ B) :
    |r.get (A x) - r.rate v * r.get x| ≤ ‖A‖ * B := by
  let w := Row.pack (fun s : Row c => if s.height < r.height then s.get x else 0)
  have hw : ‖w‖ ≤ B := by
    apply Row.norm_le
    intro s
    unfold w; rw [Row.get_pack]
    split
    · exact hx _ ‹_›
    · rwa [norm_zero]
  have ha := hm.triangular r (x - w) (fun s hs => by simp [w, hs])
  rw [map_sub, Row.sub, Row.sub, show r.get w = 0 by simp [w], sub_zero] at ha
  rw [← ha, sub_sub_cancel]
  exact (r.get_norm _).trans ((A.le_opNorm w).trans (by gcongr))

-- end internal

/-- Prefactor for the propagator bound given coefficient bound C and
lower bound δ on κ. -/
def growthCost (c : Config) (C δ : ℝ) : ℝ := /-impl-/
  (1+C/(0.1*c.α*δ))^(2*c.N+5)

variable {c : Config} {v : Rates} {s t : ℝ}

namespace FrameMatrix
open scoped Price
variable {A : ℝ → Frame c →L[ℝ] Frame c}
variable (hA : COn 0 A (uIcc s t)) (hm : ∀ u ∈ uIcc s t, ∃ P, FrameMatrix v P (A u))
include hA hm

theorem prop_project (x : Frame c) :
    project (Ode.prop A s t x) =
      Ode.prop (fun u => projectL.comp ((A u).comp injectLowL)) s t (project x) := /-impl-/ by
  let L (u : ℝ) := projectL.comp ((A u).comp injectLowL)
  have hl : Ode.Coeff L s t := fun u hu =>
    contDiffAt_const.clm_comp ((hA u hu).clm_comp contDiffAt_const)
  have he : Ode.Coeff A s t := hA
  have hd (u) (hu : u ∈ uIcc s t) : HasDerivAt (fun r => project (Ode.prop A s r x))
      (L u (project (Ode.prop A s u x))) u := by
    have hy := (he.mono left_mem_uIcc hu).hasDerivAt_apply x
    obtain ⟨_, hm⟩ := hm u hu
    have hc (y : Frame c) : L u (project y) = projectL (A u y) := (hm.low_factor y).symm
    rw [hc]
    exact projectL.hasFDerivAt.comp_hasDerivAt _ hy
  simpa using hl.eq_prop_apply (fun u hu => (hd u hu).hasDerivWithinAt)

variable (hv : Good c v) {C δ : ℝ}
variable (hb : ∀ u ∈ uIcc s t, ‖A u‖ ≤ C)
variable (hδ : 0 < δ) (hk : δ ≤ v.κ)
include hv hb hδ hk

-- begin internal

omit hv hk in
private theorem bound (x : Frame c) (R : ℝ)
    (hgap : ∀ r : Row c,
      (∀ u ∈ uIcc s t, r.get (Ode.prop A s u x) = 0) ∨
      |t-s| * (0.1*c.α*δ) ≤ R - (t-s)*r.rate v) :
    ‖Ode.prop A s t x‖ ≤ growthCost c C δ * exp R * ‖x‖ := by
  let d := t-s
  let G := 0.1*c.α*δ
  let K := 1+C/G
  have hg : 0 < G := mul_pos (mul_pos (by norm_num) c.α_pos) hδ
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb s left_mem_uIcc)
  have hk : 1 ≤ K := le_add_of_nonneg_right (div_nonneg hc hg.le)
  have hk' : 0 ≤ K := zero_le_one.trans hk
  have hcost : C ≤ G * K := (div_le_iff₀' hg).mp (le_add_of_nonneg_left zero_le_one)
  let p (u : ℝ) := AffineMap.lineMap s t u
  let y (u : ℝ) := Ode.prop A s (p u) x
  have hp (u) (hu : u ∈ Icc (0 : ℝ) 1) : p u ∈ uIcc s t := by
    rw [← segment_eq_uIcc, segment_eq_image_lineMap]
    exact ⟨_, hu, rfl⟩
  have nonneg (n : ℕ) := mul_nonneg (pow_nonneg hk' n) (norm_nonneg x)
  have hi (n : ℕ) (r : Row c) (hr : r.height < n) :
      ∀ u ∈ Icc 0 1, |r.get (y u)| ≤ K^n * ‖x‖ * exp (R*u) := by
    induction n generalizing r with
    | zero => omega
    | succ n ih =>
      rcases hgap r with hz | hgap
      · intro u hu
        unfold y; rw [hz _ (hp u hu), abs_zero]
        exact mul_nonneg (nonneg _) (Real.exp_pos _).le
      have hd (u) (hu : u ∈ Icc 0 1) :
          HasDerivAt (fun u => r.get (y u)) (d * r.get (A (p u) (y u))) u := by
        have he : Ode.Coeff A s t := hA
        have hy := r.get_deriv ((he.mono left_mem_uIcc (hp u hu)).hasDerivAt_apply x)
        rw [mul_comm]; exact hy.comp u AffineMap.hasDerivAt_lineMap
      apply compare (a := d * r.rate v) hd
      · have he : y 0 = x := by simp [y, p]
        rw [he]
        exact (r.get_norm x).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hk))
      intro u hu
      have hpu := hp u hu
      obtain ⟨_, hm⟩ := hm _ hpu
      have hx (s : Row c) (hs : s.height < r.height) := ih s (by omega) u hu
      rw [mul_assoc, ← mul_sub, abs_mul]
      calc
        _ ≤ |d| * ((G*K) * (K^n * ‖x‖ * exp (R*u))) := by
          have h := mul_nonneg (nonneg n) (Real.exp_pos (R*u)).le
          have hf := (defect hm r h hx).trans
            (mul_le_mul_of_nonneg_right ((hb _ hpu).trans hcost) h)
          exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
        _ = |d| * G * (K^(n+1)*‖x‖) * exp (R*u) := by rw [pow_succ']; simp only [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hgap (nonneg _)) (Real.exp_pos _).le
  apply Row.norm_le
  intro r
  have hy : y 1 = Ode.prop A s t x := by simp [y, p]
  rw [← hy, mul_right_comm]
  simpa only [mul_one] using! hi (2*c.N+5) r (Nat.lt_succ_of_le r.height_le)
    1 ⟨zero_le_one, le_rfl⟩

-- end internal

/-- Both time directions. -/
theorem growth :
    ‖Ode.prop A s t‖ ≤ growthCost c C δ * Real.exp (2 * v.κ * |t-s|) := /-impl-/ by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb s left_mem_uIcc)
  have hp : 0 ≤ growthCost c C δ := by have := c.α_pos; unfold growthCost; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun x => bound hA hm hb hδ x _ (fun r => .inr ?_))
  price! only [c.α_pos, hv.α_small, hδ, hk, hv.rate_bound r, le_abs_self (t-s), neg_le_abs (t-s)]

theorem growth_low :
    ‖Ode.prop (fun u => projectL.comp ((A u).comp injectLowL)) s t‖ ≤
      growthCost c C δ * Real.exp (2 * v.κ * |t-s|) := /-impl-/ by
  have h := growth hA hm hv hb hδ hk
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h)
  intro x
  have hi : ‖injectLow x‖ ≤ ‖x‖ := by
    apply Row.norm_le
    intro r
    match r with
    | none => exact le_max_right _ _
    | some k =>
      simp only [Row.get, injectLow]; split
      · exact (norm_le_pi_norm x.1 _).trans (le_max_left _ _)
      · rw [norm_zero]; exact norm_nonneg _
  have hp (z : Frame c) : ‖project z‖ ≤ ‖z‖ :=
    max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => Row.get_norm (some i.1) z)) (le_max_right _ _)
  conv_lhs => rw [← project_inject x, ← prop_project hA hm]
  exact (hp _).trans (((Ode.prop A s t).le_opNorm _).trans
    (mul_le_mul h hi (norm_nonneg _) ((norm_nonneg _).trans h)))

theorem growth_high (hle : s ≤ t) (x : Frame c) (hx : project x = 0) :
    ‖Ode.prop A s t x‖ ≤
      growthCost c C δ * Real.exp (-0.2 * c.α * v.κ * (t-s)) * ‖x‖ := /-impl-/ by
  apply bound hA hm hb hδ
  intro r
  by_cases hl : r.low
  · left; intro u hu
    have hsub := uIcc_subset_uIcc left_mem_uIcc hu
    have p := prop_project (s := s) (t := u)
      (fun _ hy => hA _ (hsub hy)) (fun _ hy => hm _ (hsub hy)) x
    rw [hx, map_zero] at p
    exact Row.zero_low p r hl
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    generalize he : (t-s) = d
    have hd : 0 ≤ d := he ▸ sub_nonneg.mpr hle
    price only [hv.rate_deep r hl, c.α_pos, hk, hδ, hd]
end FrameMatrix

section
open scoped EO
variable {z : ℝ → Frame c} {g : GField}
variable (hz : ∀ u ∈ uIcc s t, (z u).Valid) (hc : COn 0 z (uIcc s t))
variable (hg : ∀ u ∈ uIcc s t, TemporalAt ((c.N : ℕ∞) + 2) g ((z u).1.event u))
include hz hc hg

theorem cont_coeff (v : Rates) :
    COn 0 (fun u => (z u).coeff g v u) (uIcc s t) := /-impl-/ by
  intro u hu
  have hb := hz u hu
  have hr := hc u hu
  have ht := hg u hu
  have hi := FJ.event hr.fst hb contDiffAt_id
  have hm := hi.thenPost (ht.smooth.tape (c.N+2) (by simp))
  have hs := CAt.thenPost (hm.prodMk ((contDiffAt_const (c := v)).prodMk hr))
    ((smooth_coeffTape hb (b := tape _ g _) ht.temporal v).lower le_top)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hr.fst.continuousAt.eventually hb.eventually,
      hi.continuousAt.eventually (ht.eventually (by simp))] with r hv hh
  exact Frame.coeff_eq hv v hh

/-- Frame propagator conjugacy. -/
theorem prop_action (hn : 2 ≤ c.N)
    (hd : ∀ u ∈ uIcc s t, HasDerivAt z (frameVel g v u (z u)) u) (x : Frame c) :
    (z t).action (Ode.prop (fun u => fderiv ℝ (frameVel g v u) (z u)) s t x) =
      Ode.prop (fun u => (z u).coeff g v u) s t ((z s).action x) := /-impl-/ by
  let A u := (z u).coeff g v u
  let B u := fderiv ℝ (frameVel g v u) (z u)
  have ha : Ode.Coeff A s t := cont_coeff hz hc hg v
  have hb : Ode.Coeff B s t := by
    intro u hu
    have he : CAt 1 (Function.uncurry (frameVel g v)) (u, z u) :=
      CAt.thenPost ((contDiffAt_const (c := v)).prodMk contDiffAt_id)
        (frameVel_reg (k := 1) (hz u hu) _ ((hg u hu).of_le (by enat_omega)))
    exact he.fderiv (hc u hu) (by simp)
  let y u := Ode.prop B s u x
  have hy (u) (hu : u ∈ uIcc s t) :
      HasDerivAt (fun u => (z u).action (y u)) (A u ((z u).action (y u))) u := by
    have he := hasDerivAt_action (dz := y) (dv := 0) (hz u hu) hn (hg u hu) (hd u hu)
    rw [linFrameVel_zero (hz u hu) v (hg u hu), ← targetL_apply, map_zero, sub_zero] at he
    exact he ((hb.mono left_mem_uIcc hu).hasDerivAt_apply x)
  simpa [y] using! ha.eq_prop_apply (fun u hu => (hy u hu).hasDerivWithinAt)
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
