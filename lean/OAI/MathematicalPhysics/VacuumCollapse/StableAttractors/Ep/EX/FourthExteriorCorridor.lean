module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX.FourthExteriorGround
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlur
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewAccess
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Corridor construction

Proof of the geometry used in both solves, passing down the corridors
from inlet to outlet. Results for clients via Markers and Match.

* Exterior markers (saturation and central smoothing): basic properties,
  especially `Reference.error` comparing post marker to the target 0.25 − certificate.
* Regularity estimates on both sides.
* Exterior speeds, slopes, relation to horizon. Use station certificate
  estimates through the horizon. Repair tangent vectors when changing metric.
* Put together with the annulus.
* Zones have cones; conclude `illumination` (`MarkersX` at a good Epoch).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price VPrice

open Set Filter Cyl
open Wave (JetsBd JetsCv)
open scoped Real Topology

/-! ## Exterior markers
The saturated torus radius (`base`) gives a smooth periodic
inlet and an initial choice of end marker (`finish`). Correct the latter
to track the station certificate (`adjust` localized in space at the
low-radius end), with a blur for smoothness.
-/

/-! ### Fixed torus radius -/

section Base
open Real.smoothTransition

variable {x : X 4}

theorem base_const (x : X 4) (hx : ‖X.tail x‖ ∈ Icc (π-0.1) (π+0.1)) :
    baseRadius x = 1.5 := by
  have : 1.5 ≤ rad x := le_trans (by price only [Real.two_le_pi])
    (hx.1.trans (norm_le_len _))
  unfold baseRadius; dsimp only
  rw [one_of_one_le, one_of_one_le] <;> price only [this]

theorem base_eq (hx : ‖X.tail x‖ ≤ π) : base x = baseRadius x :=
  comp_foldX_eq base_const (hx.trans (by price only))

theorem base_rad (hx : rad x ∈ Icc 0.49 1.2) : base x = rad x := by
  have hb := hx.2.trans (by price only [Real.two_le_pi] : 1.2 ≤ π)
  rw [base_eq ((norm_le_len _).trans hb)]
  unfold baseRadius; dsimp only
  rw [one_of_one_le, zero_of_nonpos] <;> price only [hx.1, hx.2]

theorem base_low (hx : rad x ≤ 0.5) : base x ≤ 0.5 := by
  have hb := hx.trans (by price only [Real.two_le_pi] : 0.5 ≤ π)
  rw [base_eq ((norm_le_len _).trans hb)]
  unfold baseRadius; dsimp only
  rw [zero_of_nonpos (by price only [hx] : 4*rad x - 5 ≤ 0), zero_mul, add_zero]
  exact (mul_le_of_le_one_left (rad_nonneg _) (le_one _)).trans hx

theorem base_high (hb : ‖X.tail x‖ ≤ π) (hx : 1 ≤ rad x) : 1 ≤ base x := by
  rw [base_eq hb]
  unfold baseRadius; dsimp only
  rw [one_of_one_le (by price only [hx]), one_mul]
  rcases le_total (rad x) 1.5 with h|h
  · exact hx.trans (le_add_of_nonneg_right (mul_nonneg (nonneg _) (sub_nonneg.mpr h)))
  · rw [one_of_one_le (by price only [h])]
    price only

theorem base_per (T : ℝ) : PerX T base :=
  perX_fold fun x => by unfold baseRadius; rw [rad_time]

theorem radius_reg (x : X 4) : CAt ⊤ baseRadius x := by
  by_cases hx : 0 < rad x
  · have hr := rad_cAt (k := ⊤) hx
    have hs (c : ℝ) := Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const (c := (4:ℝ))).mul hr |>.sub (contDiffAt_const (c := c)))
    exact ((hs _).mul hr).add ((hs _).mul (contDiffAt_const.sub hr))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_rad.continuousAt.eventually_lt_const
      (lt_of_le_of_lt (le_of_not_gt hx) (by norm_num : (0:ℝ)<0.1))] with y hy
    unfold baseRadius; dsimp only
    rw [zero_of_nonpos, zero_of_nonpos] <;> price only [hy]

theorem base_reg : COn ⊤ base univ :=
  fun _ _ => cat_comp_foldX base_const (radius_reg _)

end Base

def entry (x : X 4) := 200 * (1 - base x)
def finish (x : X 4) := 0.25 - base x

theorem entry_reg : COn ⊤ entry univ :=
  fun x hx => contDiffAt_const.mul (contDiffAt_const.sub (base_reg x hx))

theorem entry_per (T : ℝ) : PerX T entry :=
  (base_per T).map fun r => 200 * (1-r)

theorem finish_reg : COn ⊤ finish univ :=
  fun x hx => contDiffAt_const.sub (base_reg x hx)

theorem finish_per (T : ℝ) : PerX T finish :=
  (base_per T).map _

/-! ### Correction on the central region -/

variable [Epoch]

section Adjust
variable [Cur]

theorem adjust_const (x : X 4) (hx : ‖X.tail x‖ ∈ Icc (π-0.1) (π+0.1)) :
    localAdjust x = 0 :=
  ite_eq_right (not_lt_of_ge (le_trans (by price only [Real.two_le_pi])
    (hx.1.trans (norm_le_len _))))

theorem adjust_eq {x : X 4} (hx : ‖X.tail x‖ ≤ π+0.1) :
    adjust x = localAdjust x :=
  comp_foldX_eq adjust_const hx

theorem adjust_per (hp : Periodic (cert .outer) Δ) : PerX Δ adjust :=
  perX_fold fun x => by
    rw [localAdjust, rad_time, hp x, (base_per Δ).time x]
    rfl

def Agrees : Prop :=
  ∀ x : X 4, rad x ∈ Icc 0.49 1 → cert .outer x = rad x

variable (ag : Agrees)
include ag

theorem adjust_on {x : X 4} (hx : rad x ≤ 1) :
    localAdjust x = cert .outer x - base x := by
  by_cases h : rad x < 0.5
  · exact ite_eq_left h
  · have hl := (by norm_num : (0.49:ℝ) ≤ 0.5).trans (le_of_not_gt h)
    rw [localAdjust, ite_eq_right h, ag x ⟨hl, hx⟩,
      base_rad ⟨hl, hx.trans (by norm_num)⟩, sub_self]

theorem adjust_off {x : X 4} (hx : 0.49 ≤ rad x) :
    localAdjust x = 0 := by
  by_cases h : rad x < 0.5
  · have hu := h.le.trans (by norm_num : (0.5:ℝ) ≤ 1)
    rw [adjust_on ag hu, ag x ⟨hx, hu⟩, base_rad ⟨hx, hu.trans (by norm_num)⟩, sub_self]
  · exact ite_eq_right h

theorem adjust_original {x : X 4} (hx : x ∈ tube 1) :
    finish x - adjust x = 0.25 - cert .outer x := by
  rw [adjust_eq ((tail_mem hx).trans (by price only [Real.two_le_pi])),
    adjust_on ag hx, finish]
  ring

theorem adjust_jets {k : ℕ∞} {A B : ℝ}
    (ha : JetsBd k (cert .outer) (tube 1) A) (hb : JetsBd k base univ B) :
    JetsBd k adjust univ (max (A+B) 0) := by
  have split (x : X 4) : CAt k localAdjust x ∧
      ∀ w : List (Fin 4), (w.length:ℕ∞) ≤ k → ‖pds w localAdjust x‖ ≤ max (A+B) 0 := by
    rcases lt_or_ge (rad x) 1 with h|h
    · have hjet := jets_sub ha (jets_restrict hb (subset_univ _))
      have he : localAdjust =ᶠ[𝓝 x] fun y => cert .outer y - base y :=
        (continuous_rad.continuousAt.eventually_lt_const h).mono fun y hy => adjust_on ag hy.le
      refine ⟨(hjet.smooth x h.le).congr_of_eventuallyEq he, fun w hw => ?_⟩
      rw [pds_congr w he]
      exact (hjet.bound w hw x h.le).trans (le_max_left ..)
    · have he : localAdjust =ᶠ[𝓝 x] fun _ => 0 :=
        (continuous_rad.continuousAt.eventually (le_mem_nhds
          (lt_of_lt_of_le (by norm_num : (0.49:ℝ)<1) h))).mono fun _ => adjust_off ag
      refine ⟨contDiffAt_const.congr_of_eventuallyEq he, fun w hw => ?_⟩
      rw [pds_congr w he]
      exact ((jets_const _).bound w hw x (mem_univ _)).trans (by simp)
  refine ⟨fun x _ => cat_comp_foldX adjust_const (split _).1, fun w hw x _ => ?_⟩
  rw [adjust, pds_comp_foldX adjust_const]
  exact (split _).2 w hw

end Adjust

omit [Epoch] in
theorem rad_dist (x y : X 4) : |rad x - rad y| ≤ 2 * dist x y := by
  rw [dist_eq_norm]
  refine (abs_len_sub_len_le _ _).trans ((len_le _).trans ?_)
  have hh : √(Fintype.card (Fin 3)) ≤ 2 :=
    (Real.sqrt_le_iff ..).mpr (by norm_num)
  exact mul_le_mul hh (X.norm_tail_le (x-y)) (norm_nonneg _) (by norm_num)

def size [Cur] := widthX^10

def bl [Cur] := H.blur .omni size adjust

theorem post_formula [Cur] : postX .outer = finish - bl := by
  funext x
  exact (sub_add_eq_sub_sub 0.25 (base x) (bl x))

theorem size_pos [Cur] : 0 < size := pow_pos width_pos _

theorem finish_off [Cur] (ag : Agrees) (h : size ≤ 0.001)
    {x : X 4} (hc : ‖X.tail x‖ ≤ π) (hx : 0.5 ≤ rad x) :
    postX .outer x = finish x := by
  rw [post_formula, Pi.sub_apply, bl,
    H.blur_congr (g := 0) BlurWindow.omni_valid, H.blur_zero, Pi.zero_apply, sub_zero]
  rw [BlurWindow.omni_reads size_pos.le]
  intro y hy
  have hd := (Metric.mem_closedBall.mp hy).trans h
  have hb := (norm_sub_norm_le (X.tail y) (X.tail x)).trans
    ((X.norm_tail_le (y-x)).trans ((dist_eq_norm y x).symm.trans_le hd))
  rw [adjust_eq (by price only [hb, hc])]
  exact adjust_off ag (by price only [hx, hd, (abs_le.mp (rad_dist y x)).1])

/-! ### Blur estimates -/

abbrev mid := preM / 2
abbrev top := preM - 10

theorem size_mag : H.Mag (-(10*υX)) size := by
  rw [mul_comm, ← neg_mul]
  exact_mod_cast width_mag.pow 10

section
variable {A : ℝ} (had : Ev (JetsBd top adjust univ A)) (hm : 100 ≤ preM)

include had in
theorem adjust_low : (View.all H _).Low top 0 adjust :=
  low_of_global (H.const_bd A) had

include had hm

-- Save a power of width compared to required accuracy for `Reference.error`.

theorem error_small : Ev (JetsBd mid (adjust - bl) univ size) := by
  have he := (adjust_low had).blur_error H.blurry_omni (Ev.all size_pos)
    (by price only [υ_pos]) size_mag.1 View.all_access
    (show mid ≤ top by unfold mid top; omega)
  have he' : (View.all H (X 4)).Low mid
      (0 - ((top:ℝ)-mid)*(10*υX)) (adjust-bl) :=
    he.neg.congr (Ev.all (by intro; funext x; exact neg_sub ..))
  obtain ⟨B, hB, hBp, h⟩ := global_of_low he'
  have hm' : (1:ℝ) < (top:ℝ)-mid := by
    rw [lt_sub_iff_add_lt]
    exact_mod_cast (by unfold top mid; omega : 1+mid < top)
  have hl := hB.ev_lt size_mag.2 (by
    price only [mul_lt_mul_of_pos_right hm' υ_pos])
  evt [h, hBp, hl]
  rw [Real.norm_of_nonneg hBp, Real.norm_of_nonneg size_pos.le] at hl
  exact jets_mono h le_rfl hl.le

theorem post_band :
    (View.all H _).Band mid (11*υX) 0 (postX .outer) := by
  have hf := band_per H finish_reg zero_lt_one (finish_per 1) mid
  have hb := (adjust_low had).blur_band H.blurry_omni (Ev.all size_pos)
    size_mag.2 View.all_access
  have := (hf.widen (by price only [υ_pos] : 0 ≤ 11*υX)).sub
    (hb.mono (by unfold top mid; omega) (by price only [υ_pos]) le_rfl)
  exact this.congr (Ev.all post_formula.symm)

end

omit [Epoch] in
theorem jets_transfer {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {D : Set (X 4)} {A : ℝ} {f g : X 4 → F}
    (hd : D ⊆ closure (interior D)) (he : EqOn f g D)
    (hf : JetsBd k f D A) (hg : COn k g D) :
    JetsBd k g D A := by
  refine ⟨hg, fun w hw x hx => ?_⟩
  have eq := JEq.of_closure (hf.smooth x hx) (hg x hx)
    (closure_mono (interior_mono (show D ⊆ {y| f y = g y} from he)) (hd hx))
  exact (eq.jets w hw) ▸ hf.bound w hw x hx

/-! ### Summary -/

/-- Fixed-regularity and matching properties of the exterior markers. -/
structure Corridor [Cur] (B : ℝ) : Prop where
  entry_per : PerX Δ (startX .outer)
  post_per : PerX Δ (postX .outer)
  entry_reg : COn ⊤ (startX .outer) univ
  post_reg : COn ⊤ (postX .outer) univ
  entry_jets : JetsBd (preM/2:ℕ) (startX .outer) univ B
  post_jets : JetsBd (preM/2:ℕ) (postX .outer) univ B
  error : JetsBd (preM/2:ℕ) (fun x => postX .outer x - (0.25 - cert .outer x)) (tube 1)
    (widthX^10)
  low (x : X 4) : rad x ≤ 0.5 → 90 ≤ startX .outer x
  high (x : X 4) : ‖X.tail x‖ ≤ π → 1 ≤ rad x → startX .outer x ≤ 0
  over (x : X 4) : x ∈ Cyl.over →
    startX .outer x = 200 * (1 - rad x) ∧ postX .outer x = 0.25 - rad x
  parallel (x : X 4) : startX .outer x < 61 →
    startX .outer x = 150 + 200 * postX .outer x

theorem entry_low [Cur] (x : X 4) (hx : rad x ≤ 0.5) :
    90 ≤ startX .outer x := by
  change 90 ≤ 200 * (1-base x)
  price only [base_low hx]

theorem mk_corridor [Cur] (hm : 100 ≤ preM)
    (ag : Agrees) (cp : Periodic (cert .outer) Δ)
    (cr : COn top (cert .outer) (tube 1))
    {A B C : ℝ}
    (adj : JetsBd top adjust univ A)
    (ent : JetsBd mid entry univ B)
    (fin : JetsBd mid finish univ C)
    (err : JetsBd mid (adjust-bl) univ size)
    (hs : size ≤ 0.001) : Corridor (max B ((C+A)+1)) := by
  have sp : PerX Δ (startX .outer) := entry_per _
  have pp : PerX Δ (postX .outer) := by
    rw [post_formula]
    exact (finish_per _).sub (perX_blur (adjust_per cp) H _ _)
  have pr : COn ⊤ (postX .outer) univ := by
    rw [post_formula]
    intro x hx
    exact (finish_reg x hx).sub (H.blur_cAt BlurWindow.omni_valid size_pos
      (adj.smooth.continuousOn.mono (subset_univ _)))
  have le : (mid:ℕ∞) ≤ top := by exact_mod_cast (by unfold mid top; omega : mid ≤ top)
  refine ⟨sp, pp, entry_reg, pr, jets_mono ent le_rfl (le_max_left ..),
    ?_, ?_, entry_low, ?_, ?_, ?_⟩
  · rw [post_formula, ← sub_add_sub_cancel finish adjust bl]
    exact jets_mono (jets_add (jets_sub fin (jets_mono adj le le_rfl)) err)
      le_rfl ((add_le_add le_rfl (by price only [hs])).trans (le_max_right ..))
  · refine jets_transfer (tube_thick zero_lt_one) ?_
      (jets_restrict err (subset_univ _)) (fun x hx =>
        ((pr x trivial).lower le_top).sub
          (contDiffAt_const.sub ((cr x hx).lower le)))
    intro x hx
    dsimp only
    rw [← adjust_original ag hx, post_formula, Pi.sub_apply, Pi.sub_apply]
    ring
  · intro x hc hx
    change 200*(1-base x) ≤ 0
    price only [base_high hc hx]
  · intro x hx
    rw [finish_off ag hs ((tail_mem hx.2).trans pi_gt.le) hx.1]
    change 200*(1-base x) = _ ∧ 0.25-base x = _
    rw [base_rad ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩]
    exact ⟨rfl, rfl⟩
  · intro x hx
    rw [← sp.fold x] at hx ⊢
    have h : 0.5 ≤ rad (foldX x) := by
      by_contra! hn
      price only [entry_low _ hn.le, hx]
    rw [← pp.fold x, finish_off ag hs (foldX_norm x) h]
    change 200*(1-base (foldX x)) = 150 + 200*(0.25 - base (foldX x))
    ring

theorem Reference.cert_jets (w : Reference) (s : Side) :
    JetsCv (preM-10:ℕ) (tube 1) (cert s) (refCert s) :=
  jets_of_cmp (w.cmp s)

theorem outer_entry_band :
    (View.all H _).Band 0 0 0 (startX .outer) :=
  band_per H entry_reg zero_lt_one (entry_per 1) 0

theorem Reference.corridor (w : Reference) :
    (∃ B : ℝ, Ev (Corridor B)) ∧
      (View.all H _).Band (preM/2) (11*υX) 0 (postX .outer) := by
  obtain ⟨c, _, hc⟩ := w.spec .outer
  rw [Ev.and_iff] at hc
  have ag : Ev Agrees := by
    evt [hc.1] with h
    exact fun x hx => h.rim x trivial hx.2 hx.1
  obtain ⟨A, hA⟩ := jetsCv_bd w.pos (w.cert_jets .outer) hc.2
  obtain ⟨B, hB⟩ := jets_per (k := top) (base_reg.lower le_top) zero_lt_one (base_per 1)
  obtain ⟨C, hC⟩ := jets_per (k := mid) (entry_reg.lower le_top) zero_lt_one (entry_per 1)
  obtain ⟨D, hD⟩ := jets_per (k := mid) (finish_reg.lower le_top) zero_lt_one (finish_per 1)
  have had : Ev (JetsBd top adjust univ (max (A+B) 0)) := by
    evt [ag, hA]
    exact adjust_jets ag hA hB
  have hs : Cv size 0 := by simpa [Cv, size] using width_cv.pow 10
  have he := error_small had w.level
  refine ⟨⟨max C ((D+max (A+B) 0)+1), ?_⟩, post_band had w.level⟩
  have hs' : Ev (size ≤ 0.001) := hs.eventually (ge_mem_nhds (by norm_num))
  evt [ag, hc.2, hA, had, he, hs'] with ag p hA a e s
  exact mk_corridor w.level ag p hA.smooth a hC hD e s

/-- Comparison to the certificate. -/
public theorem Reference.error (w : Reference) :
    (View.of H (tube 1)).Low 1 (-9 * υX)
      (fun x => postX .outer x - (0.25 - cert .outer x)) := by
  obtain ⟨B, h⟩ := w.corridor.1
  have hm : 1 ≤ preM/2 := by have := w.level; omega
  refine (low_of_jets size_mag.1 ?_).mono hm (by price only [υ_pos])
  evt [h]
  exact h.error

/-! ## Derivative bounds on both sides -/

theorem delta_mag (r : Rims) : H.Mag 0 rimDelta := by
  rw [H_mag, mul_zero]
  exact r.deltaMag

theorem radial_band (r : Rims) (n : ℕ) :
    (View.all H _).Band n 0 0 Ep.radial := by
  obtain ⟨A, h⟩ := r.point
  refine View.Band.intro (fun x _ j _ => ?_) fun w => View.bd_all.mpr fun x => ?_
  · evt [h]
    exact (h.reg x trivial).lower le_top
  · rw [max_self, mul_zero, add_zero, H_bd, mul_zero]
    exact r.derivatives w x

theorem marker_bands (w : Reference) (r : Rims) (s : Side) :
    (View.all H _).Band 0 0 0 (startX s) ∧
      (View.all H _).Band (preM/2) (11*υX) 0 (postX s) := by
  cases s
  · constructor
    · have := (radial_band r 0).const_mul (delta_mag r).2.inv
      rw [neg_zero, add_zero] at this
      exact this.congr (Ev.all (by intro; funext; dsimp only [startX]; ring))
    · exact ((radial_band r _).sub
        (View.Band.const (H.const_bd 0.7))).widen (by price only [υ_pos])
  · exact ⟨outer_entry_band, w.corridor.2⟩

def endStart (x : X 4) := base x - 0.95

theorem post_end [Cur] {A : ℝ} (r : RimAt A)
    {x : X 4} (hx : rad x ∈ Icc 0.9 0.99) :
    endStart =ᶠ[𝓝 x] postX .inner := by
  obtain ⟨h₁, h₂⟩ := hx
  have e : ∀ᶠ y in 𝓝 x, rad y ∈ Icc 0.499 1.01 :=
    continuous_rad.continuousAt.eventually
      (Icc_mem_nhds (by price only [h₁]) (by price only [h₂]))
  filter_upwards [e] with y hy
  change base y - 0.95 = Ep.radial y - 0.7
  rw [base_rad ⟨le_trans (by norm_num) hy.1, hy.2.trans (by norm_num)⟩, r.overlap y hy]
  ring

/-- Auxiliary ordinary bounds. For inner, on overlap near the end. -/
public theorem post_ord (w : Reference) (r : Rims)
    (s : Side) (x : ℋ (X 4)) (hc : s = .inner → Ev (rad x ∈ Icc 0.9 0.99)) :
    ordinary.Sym ((preM/2:ℕ):ℕ∞) (postX s) x (fun _ => 1) 1 := by
  cases s
  · obtain ⟨A, hA⟩ := r.point
    have hr : COn ⊤ endStart univ := fun y hy => (base_reg y hy).sub contDiffAt_const
    obtain ⟨B, hB⟩ := jets_per (k := mid) (hr.lower le_top)
      zero_lt_one ((base_per 1).map (· - 0.95))
    have he : Ev (postX .inner =ᶠ[𝓝 x] endStart) := by
      evt [hc rfl, hA] with hx h
      exact (post_end h hx).symm
    exact (jets_ord (Ev.all hB) (Ev.all (mem_univ x))).congr he
  · obtain ⟨B, h⟩ := w.corridor.1
    exact jets_ord (A := B) (by evt [h]; exact h.post_jets) (Ev.all (mem_univ _))

omit [Epoch] in
theorem radial_norm (x : X 4) : ‖Cyl.radial x‖ ≤ 1 := by
  rw [Cyl.radial, X.norm_cons]
  refine max_le (by simp) ?_
  obtain h|h := eq_or_ne (X.tail x) 0
  · rw [h, ang_zero]; simp
  · exact (norm_le_len _).trans (len_ang h).le

omit [Epoch] in
theorem slope_norm (f : X 4 → ℝ) (x : X 4) :
    |fderiv ℝ f x (Cyl.radial x)| ≤ ‖fderiv ℝ f x‖ :=
  ((fderiv ℝ f x).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (radial_norm _))

/-! ## Exterior geometry

### Station certificate -/

namespace Reference

variable (w : Reference)
include w

theorem cert_slope (s : Side) :
    ∃ a : ℝ, 0 < a ∧ Ev (∀ x ∈ tube 1, a ≤ |0.25 - cert s x| + ‖fderiv ℝ (cert s) x‖) := by
  obtain ⟨c, hc, _⟩ := w.ref_spec s
  have hk : (1:ℕ∞) ≤ ↑(preM-10) := le_trans (by decide) w.cert_order
  have pos : ∀ x ∈ tube 1,
      0 < |0.25 - refCert s x| + ‖fderiv ℝ (refCert s) x‖ := by
    intro x hx
    by_cases he : refCert s x = 0.25
    · have he' := (hc.eq x trivial hx).mp he
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (hc.pos.trans_le
        ((hc.slope x trivial hx he'.ge).trans
          ((le_abs_self _).trans (slope_norm _ _))))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm he))) (norm_nonneg _)
  obtain ⟨d, hd, h⟩ := (slab_compact (I := Icc 0 Δ) isCompact_Icc).exists_forall_le'
    (f := fun x => |0.25 - refCert s x| + ‖fderiv ℝ (refCert s) x‖) (by
      intro x hx
      have hr := (hc.reg x trivial hx.1).lower hk
      exact (((continuousAt_const.sub hr.continuousAt).abs).add
        (hr.continuousAt_fderiv (by simp)).norm).continuousWithinAt) (fun x hx => pos x hx.1)
  refine ⟨d/2, by positivity, Ev.forall_imp.mpr fun x hx => ?_⟩
  obtain ⟨_, _, cp⟩ := w.spec s
  obtain ⟨y, hy, hj⟩ := wrap_jet w.pos (w.cert_jets s) (Ev.and_iff.mp cp).2 hx
  exact ((hj.val.const_sub 0.25).abs.add (hj.fderiv_cv hk).norm).eventually
    (le_mem_nhds ((half_lt_self hd).trans_le (h y hy)))

end Reference

/-! ### Repair a future tangent for a nearby metric, adding a normal and renormalizing. -/

section

open Mat

omit [Epoch] in
theorem repair (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : Mat 4, Temporal a → temporalSize a ≤ M →
      Temporal b → temporalSize b ≤ M → ∀ v : X 4, v 0 = 1 → Future b dtCov v →
        ∃ w : X 4, w 0 = 1 ∧ Future a dtCov w ∧ ‖w‖ ≤ C ∧ ‖v - w‖ ≤ C * dist b a := by
  -- Both metrics have temporal size ≤ M. K controls unit-time future tangents.
  obtain ⟨K, hK, norm_le⟩ := temporal_norm_le 3 M
  let D := 16*K^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max K (2*K*M*D), lt_of_lt_of_le hK (le_max_left ..), ?_⟩
  intro a b ha ha' hb hb' v hv hv'
  have hvnorm : ‖v‖ ≤ K := by simpa only [hv, mul_one] using norm_le b hb hb' v hv'
  -- Positive part of a(v,v) small for close metrics.
  let t := D * dist b a
  have ht : 0 ≤ t := mul_nonneg hD.le dist_nonneg
  have bound : a.bil v v ≤ t := by
    have h : (a-b).bil v v ≤ 4*4*(‖a-b‖*‖v‖*‖v‖) := by
      exact le_trans (le_abs_self _) (by simpa using Mat.norm_bil_le (a-b) v v)
    rw [sub_bil, ← dist_eq_norm_sub, dist_comm] at h
    refine (sub_le_iff_le_add'.mp h).trans (add_le_of_nonpos_of_le hv'.1 ?_)
    unfold t D
    price only [hvnorm, norm_nonneg v, dist_nonneg (x := b) (y := a)]
  let n := -a.inv.mv dtCov
  have perp (u : X 4) : a.bil n u = -u 0 := by
    dsimp only [n]
    rw [bil_neg_left, ha.isMetric.bil_inv_mv_left, dtCov_dot]
  have n0 : n 0 = -a.inv 0 0 := by
    exact congrArg Neg.neg (mv_axis_apply a.inv 0 0)
  have hn : 0 < n 0 := n0 ▸ neg_pos.mpr ha.inv_zero_neg
  have hn' : n 0 ≤ M := by
    rw [n0]
    change ‖a‖ + ‖a.inv‖ + a.lapse ≤ M at ha'
    apply (neg_le_abs _).trans
    exact (a.inv.norm_entry_le 0 0).trans (by price only [ha', norm_nonneg a, ha.lapse_pos])
  -- Move in the future normal direction; u is the result before
  -- time normalization (factor r).
  let r := 1+t*n 0
  let u := v + t • n
  have hr : 0 < r := by unfold r; positivity
  have hu : a.bil u u ≤ 0 := by
    dsimp only [u]
    rw [bil_add_left, bil_add_right, bil_smul_left, perp, bil_smul_right,
      ha.isMetric.symm.bil v n, perp, Pi.add_apply, Pi.smul_apply, hv]
    simp only [smul_eq_mul]
    price only [bound, ht, hn]
  let w := r⁻¹ • u
  have hw : w 0 = 1 := by
    change r⁻¹ * (v 0 + t*n 0) = 1
    rw [hv, inv_mul_cancel₀ hr.ne']
  have hw' : Future a dtCov w := by
    refine ⟨?_, by rw [dtCov_dot, hw]; exact zero_le_one⟩
    dsimp only [w]
    rw [bil_smul_left, bil_smul_right]
    simp only [smul_eq_mul]
    price only [hu, hr]
  have nw : ‖w‖ ≤ K := by simpa only [hw, mul_one] using norm_le a ha ha' w hw'
  -- Estimate change by time shift.
  have nn : ‖n‖ ≤ K*n 0 := by
    refine norm_le a ha ha' n ⟨?_, ?_⟩
    · rw [perp]; exact neg_nonpos.mpr hn.le
    · rw [dtCov_dot]; exact hn.le
  refine ⟨w, hw, hw', nw.trans (le_max_left ..), ?_⟩
  have e : v - w = t • ((n 0) • w - n) := by
    have h : r • w = u := smul_inv_smul₀ hr.ne' _
    rw [show r = 1+t*n 0 from rfl, add_smul, mul_smul, one_smul, show u=v+t•n from rfl] at h
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, ← h, add_comm]
  rw [e, norm_smul, Real.norm_of_nonneg ht]
  calc
    _ ≤ t * (2*K*M) := by
      refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) ht
      rw [norm_smul, Real.norm_of_nonneg hn.le]
      price only [nn, nw, hn, hn', hK]
    _ = (2*K*M*D) * dist b a := by unfold t; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

end

theorem Reference.station_size (r : Reference) (s : Side) :
    ∃ M : ℝ, Ev (∀ x ∈ tube 1, Temporal (station.G s x) ∧ temporalSize (station.G s x) ≤ M) := by
  have := r.ready
  have cv : JetsCv (Station.farLevel cfg) (tube 1) (station.G s) (flatStation.G s) := r.met s
  obtain ⟨M, hM⟩ := (slab_compact (I := Icc 0 Δ) isCompact_Icc).exists_bound_of_continuousOn
    (f := fun x => temporalSize (flatStation.G s x)) fun x hx => by
      have h := (r.side s).good x hx.1
      exact (h.temporal.temporalSize_cont.comp h.smooth.continuousAt).continuousWithinAt
  refine ⟨M+1, Ev.forall_imp.mpr fun x hx => Ev.and_iff.mpr ⟨?_, ?_⟩⟩
  · evt [r.mobile, hx] with h hx
    exact (h.good.good s x hx).temporal
  · have hp := r.mobile.mono (fun h => h.periodic s)
    obtain ⟨y, hy, h⟩ := wrap_jet r.pos cv hp hx
    exact (h.val.post ((r.side s).good y hy.1).temporal.temporalSize_cont).eventually
      (ge_mem_nhds (((le_abs_self _).trans (hM y hy)).trans_lt (lt_add_one _)))

def Match [Cur] (C : ℝ) : Prop :=
  ∀ x ∈ tube 1, ∀ b : Mat 4, dist b (station.G .outer x) ≤ widthX^12 →
    Temporal b → ∀ v : X 4, v 0 = 1 → Future b dtCov v →
    ∃ w : X 4, w 0 = 1 ∧ Future (station.G .outer x) dtCov w ∧ ‖w‖ ≤ C ∧ ‖v-w‖ ≤ C*widthX^12

theorem match_ev (r : Reference) : ∃ C : ℝ, 0 < C ∧ Ev (Match C) := by
  obtain ⟨M, hM⟩ := r.station_size .outer
  obtain ⟨ε, hε, hs⟩ := temporal_stable 3 M
  obtain ⟨C, hC, h⟩ := repair (M+1)
  refine ⟨C, hC, ?_⟩
  have tiny : Ev (widthX^12 < ε) := (width_cv.pow 12).eventually (gt_mem_nhds (by simpa using hε))
  evt [tiny, hM]
  intro x hx b hd hb v hv hv'
  have ha := hM x hx
  obtain ⟨w, hw, hw', n, d⟩ := h _ _ ha.1 (ha.2.trans (lt_add_one _).le) hb
    (hs _ _ ha.1 ha.2 hb.isMetric.symm (hd.trans_lt tiny)).2 v hv hv'
  exact ⟨w, hw, hw', n, d.trans (mul_le_mul_of_nonneg_left hd hC.le)⟩

/-! ### Exterior comparison through the zero level.

`q` operates at an individual frequency; `c` is the station
certificate margin, `C` a post-region comparison constant, `a`
a slope margin, `B` a marker jet bound, `K` a cone matching cost,
`D` a joint allowance for the final estimates. -/

section

variable [Cur] {a c C B K D : ℝ} {x : X 4}

local notation "p" => (postX Side.outer)
local notation "f" => (cert Side.outer)
local notation "g" => (gap (station.H Side.outer))
local notation "ι" => (widthX)

/-- Exterior data in a form suitable for checking the final geometry estimates.
Includes an explicit width budget: all the smallness assumptions on `ι` that
we'll use. See above on parameters. -/
structure Check (a c C B K D : ℝ) : Prop where
  co : Corridor B
  level : 100 ≤ preM
  certif : Cert (preM-10:ℕ) .outer (station.G .outer) univ (station.H .outer) f c
  HC : 0 < C
  HD : C ≤ D
  dc : D⁻¹ ≤ c
  da : D⁻¹ ≤ a/4
  repair : Match K
  slope (x : X 4) : x ∈ tube 1 → a ≤ |0.25 - f x| + ‖fderiv ℝ f x‖
  comparisons : ∀ x ∈ tube 1,
    |g x| ≤ C * |f x - 0.25| ∧ |f x - 0.25| ≤ C * |g x| ∧
    (g x ≤ 0 → ∀ w : X 4, w 0 = 1 → Future (station.G .outer x) dtCov w →
      C * (f x - 0.25) ≤ -1 * fderiv ℝ f x w)
  small : ι ≤ 0.1
  tiny : ι^10 ≤ ι/2
  gap : ι^10 ≤ ι^8
  post : C * ι^10 ≤ ι^8/2
  a_cost : 10*ι^10 ≤ a
  jet_cost : 4*ι^10*K ≤ ι^8/4
  cone_cost : 4*B*K*ι^12 ≤ ι^8/4
  pre : ι^8 ≤ c*ι/4
  pre_sq : ι^2 ≤ c*ι/4

namespace Check

variable (q : Check a c C B K D) (hx : x ∈ tube 1)
include q

theorem order : (1:ℕ∞) ≤ ↑(preM/2) := by
  exact_mod_cast (by have := q.level; omega : 1 ≤ preM/2)

include hx

theorem value : |p x - (0.25 - f x)| ≤ ι^10 :=
  jets_val q.co.error hx

theorem deriv : ‖fderiv ℝ p x + fderiv ℝ f x‖ ≤ 4*ι^10 := by
  have h := jets_deriv q.co.error q.order hx
  have ho : (1:ℕ∞) ≤ ↑(preM-10) :=
    by exact_mod_cast (by have := q.level; omega : 1 ≤ preM-10)
  have hf := ((q.certif.reg _ trivial hx).lower ho).diff (by simp)
  have hp := (q.co.post_reg x trivial).diff (by simp)
  rw [(hp.hasFDerivAt.fun_sub (hf.hasFDerivAt.const_sub (0.25:ℝ))).fderiv, sub_neg_eq_add] at h
  exact h

theorem slope_bound (hp : |p x| ≤ D⁻¹) :
    D⁻¹ ≤ ‖fderiv ℝ p x‖ := by
  have hv : |0.25 - f x| ≤ D⁻¹ + ι^10 := by
    apply abs_le.mpr
    obtain ⟨hl, hu⟩ := abs_le.mp hp
    obtain ⟨h₁, h₂⟩ := abs_le.mp (q.value hx)
    constructor <;> price only [hl, hu, h₁, h₂]
  have hd : ‖fderiv ℝ f x‖ ≤ 4*ι^10 + ‖fderiv ℝ p x‖ := by
    vprice only [q.deriv hx]
  price only [q.slope x hx, q.da, q.a_cost, hd, hv]

theorem positive : f x < 0.25 ↔ g x < 0 :=
  q.certif.lt x trivial hx

theorem post_upper : C * (0.25 - f x) ≤ D * max (p x) 0 + ι^8/2 := by
  price only [(abs_le.mp (q.value hx)).1, q.post, q.HC, q.HD,
    le_max_left (p x) 0, le_max_right (p x) 0]

theorem gap_bounds :
    p x ≤ ι^8 + D * max (-g x) 0 ∧ -g x ≤ ι^8 + D * max (p x) 0 := by
  have hv := (abs_le.mp (q.value hx)).2
  rcases lt_or_ge (f x) 0.25 with hf|hf
  · have hg := (q.positive hx).mp hf
    obtain ⟨h₁, h₂, _⟩ := q.comparisons x hx
    rw [abs_of_neg hg, abs_of_neg (sub_neg.mpr hf)] at h₁ h₂
    constructor
    · rw [max_eq_left (neg_nonneg.mpr hg.le)]
      price only [hv, h₂, q.gap, q.HD, hg]
    · price only [h₁, q.post_upper hx, width_pos]
  · have hg := (q.positive hx).not.mp (not_lt.mpr hf)
    rw [max_eq_right (neg_nonpos.mpr (not_lt.mp hg))]
    constructor
    · price only [hv, hf, q.gap]
    · price only [not_lt.mp hg, q.HD, q.HC, width_pos, le_max_right (p x) 0]

theorem change_cone {v w : X 4} (hn : ‖w‖ ≤ K) (hd : ‖v-w‖ ≤ K*ι^12) :
    -fderiv ℝ f x w - ι^8/2 ≤ fderiv ℝ p x v := by
  have j : |fderiv ℝ p x w + fderiv ℝ f x w| ≤ ι^8/4 := by
    change |(fderiv ℝ p x + fderiv ℝ f x) w| ≤ _
    vprice only [hn, q.deriv hx, q.jet_cost]
  have hp := jets_deriv q.co.post_jets q.order (mem_univ x)
  have d : |fderiv ℝ p x (v-w)| ≤ ι^8/4 := by
    refine ((fderiv ℝ p x).le_opNorm _).trans ?_
    have hb := (norm_nonneg _).trans hp
    exact (mul_le_mul hp hd (norm_nonneg _) hb).trans (by price only [q.cone_cost])
  rw [map_sub] at d
  price only [(abs_le.mp j).1, (abs_le.mp d).1]

theorem speeds {m : Mat 4} {v : X 4}
    (hd : dist m (station.G .outer x) ≤ ι^12)
    (hm : Temporal m) (hv : v 0 = 1) (hf : Future m dtCov v) :
    SpeedX D .outer x v := by
  obtain ⟨w, hw, hf', hn, hvw⟩ := q.repair x hx m hd hm v hv hf
  have he := q.change_cone hx hn hvw
  have hpre (h : 0.25 ≤ f x) :
      c * (f x - 0.25) - ι^8/2 ≤ fderiv ℝ p x v := by
    have s := q.certif.speed x trivial hx
      (not_lt.mp ((q.positive hx).not.mp (not_lt.mpr h))) w hw hf'
    change _ ≤ -1 * _ at s
    price only [s, he]
  have hstart (h : startX .outer x ≤ 60) :
      D⁻¹ ≤ fderiv ℝ (startX .outer) x v := by
    have hl : startX .outer x < 61 := by price only [h]
    have e : startX .outer =ᶠ[𝓝 x] fun y => 150 + 200 * p y :=
      ((q.co.entry_reg _ trivial).continuousAt.eventually (gt_mem_nhds hl)).mono q.co.parallel
    have hp : 0.5 ≤ f x := by
      price only [h, q.co.parallel x hl, (abs_le.mp (q.value hx)).1, q.small, q.tiny]
    have hderiv := ((q.co.post_reg x trivial).diff (by simp)).hasFDerivAt
    rw [e.fderiv_eq, ((hderiv.const_mul 200).const_add 150).fderiv]
    change D⁻¹ ≤ 200 * fderiv ℝ p x v
    price only [hp, hpre (by price only [hp]), q.dc, q.pre, q.small, q.certif.pos]
  refine ⟨fun h => hstart h.2, fun _ => ?_, fun _ h => ?_,
    fun heq => (nomatch heq), fun _ => hstart⟩
  · rcases lt_or_ge (f x) 0.25 with h|h
    · have s := (q.comparisons x hx).2.2 ((q.positive hx).mp h).le w hw hf'
      price only [he, s, q.post_upper hx]
    · price only [h, hpre h, q.certif.pos, width_pos, q.HD, q.HC, le_max_right (p x) 0]
  · have hp : 0.25 + ι/2 ≤ f x := by
      price only [h, (abs_le.mp (q.value hx)).1, q.tiny]
    price only [hp, hpre (by price only [hp, width_pos]), q.pre, q.pre_sq, q.certif.pos]

end Check
end

theorem width_powers (A : ℝ) {a : ℝ} (ha : 0 < a)
    (j k : ℕ) (h : k < j) :
    Ev (A * widthX^j ≤ a * widthX^k) := by
  have he : Ev (A * widthX^(j-k) ≤ a) :=
    ((width_cv.pow (j-k)).const_mul A).eventually
      (ge_mem_nhds (by rwa [zero_pow (by omega), mul_zero]))
  evt [he]
  rw [← Nat.sub_add_cancel h.le, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (pow_nonneg width_pos.le _)

theorem Reference.outer (w : Reference) (minD : ℝ) :
    ∃ D a c C B K, 1 ≤ D ∧ minD ≤ D ∧ 4*B ≤ D ∧ Ev (Check a c C B K D) := by
  obtain ⟨c, hc, h⟩ := w.spec .outer
  obtain ⟨ha, freeze⟩ := w.position .outer
  obtain ⟨C, hC, hcmp⟩ := post_speed ha freeze
  obtain ⟨a, ha, hslope⟩ := w.cert_slope .outer
  obtain ⟨K, _, hmatch⟩ := match_ev w
  obtain ⟨B, hco⟩ := w.corridor.1
  have large (x : ℝ) (hx : 0 < x) : ∀ᶠ D : ℝ in atTop, D⁻¹ ≤ x :=
    tendsto_inv_atTop_zero.eventually (ge_mem_nhds hx)
  refine (show ∀ᶠ D : ℝ in atTop, _ from ?_).exists
  filter_upwards [eventually_ge_atTop C, large c hc, large (a/4) (by positivity),
    eventually_ge_atTop 1, eventually_ge_atTop minD, eventually_ge_atTop (4*B)]
    with D hd dc da hD hmin hB
  refine ⟨a, c, C, B, K, hD, hmin, hB, ?_⟩
  have he : Ev (widthX ≤ 0.1) := width_cv.eventually (ge_mem_nhds (by norm_num))
  have hc4 : 0 < c/4 := by positivity
  have h2 : 0 < (1:ℝ)/2 := by norm_num
  have h4 : 0 < (1:ℝ)/4 := by norm_num
  evt [h, hcmp, hslope, hmatch, hco, he,
    width_powers 1 h2 10 1 (by decide),
    width_powers 1 zero_lt_one 10 8 (by decide),
    width_powers C h2 10 8 (by decide),
    width_powers 10 ha 10 0 (by decide),
    width_powers (4*K) h4 10 8 (by decide),
    width_powers (4*B*K) h4 12 8 (by decide),
    width_powers 1 hc4 8 1 (by decide),
    width_powers 1 hc4 2 1 (by decide)]
    with h hcmp hslope hmatch hco he tiny gap post a_cost jet cone pre sq
  exact {
    co := hco
    level := w.level
    certif := h.1
    HC := hC
    HD := hd
    dc := dc
    da := da
    repair := hmatch
    slope := hslope
    comparisons := hcmp
    small := he
    tiny := by price only [tiny]
    gap := by price only [gap]
    post := by price only [post]
    a_cost := by price only [a_cost]
    jet_cost := by price only [jet]
    cone_cost := by price only [cone]
    pre := by price only [pre]
    pre_sq := by price only [sq]
  }

omit [Epoch] in
theorem entry_slope {x : X 4} (hx : rad x ∈ Icc 0.5 1) :
    1 ≤ ‖fderiv ℝ entry x‖ := by
  obtain ⟨hl, hu⟩ := hx
  have hp : 0 < rad x := (by norm_num : (0:ℝ)<0.5).trans_le hl
  have he : base =ᶠ[𝓝 x] rad := by
    have h : ∀ᶠ y in 𝓝 x, rad y ∈ Icc 0.49 1.2 :=
      continuous_rad.continuousAt.eventually
        (Icc_mem_nhds (by price only [hl]) (by price only [hu]))
    exact h.mono fun _ hy => base_rad hy
  refine le_trans ?_ (slope_norm entry x)
  have h : fderiv ℝ entry x = (200:ℝ) • (-fderiv ℝ base x) :=
    ((((base_reg x trivial).diff (by simp)).hasFDerivAt.const_sub 1).const_smul (200:ℝ)).fderiv
  rw [h, he.fderiv_eq]
  change 1 ≤ |200 * -(fderiv ℝ rad x (Cyl.radial x))|
  rw [fderiv_rad hp, Cyl.radial, X.tail_cons, ← len_sq_dot,
    len_ang (rad_pos.mp hp)]
  norm_num

/-! ## Completing the marker estimates -/

section Point
variable [Cur]

/-! Annular speeds are particularly simple: both markers measure the same
radial quantity. -/

variable {A B C : ℝ} (r : RimAt A) {x : X 4}

theorem inner_post_deriv :
    fderiv ℝ (postX .inner) x = fderiv ℝ Ep.radial x :=
  fderiv_sub_const (0.7:ℝ)

include r

theorem start_post_deriv :
    fderiv ℝ (startX .inner) x = rimDelta⁻¹ • fderiv ℝ Ep.radial x := by
  have he : startX .inner = rimDelta⁻¹ • Ep.radial := by
    funext y
    exact div_eq_inv_mul ..
  rw [he]
  exact (((r.reg x trivial).diff (by simp)).hasFDerivAt.const_smul _).fderiv

theorem inner_speed (hC : 10*A ≤ C)
    (hw : widthX^2 ≤ rimDelta / (10*A)) (h1 : widthX ≤ 1)
    {g : Mat 4} {v : X 4} (hx : x ∈ tube 1)
    (hd : dist g (station.G .inner x) ≤ widthX^12)
    (ht : Temporal g) (hv : v 0 = 1) (hf : Future g dtCov v) :
    SpeedX C .inner x v := by
  have hw0 := width_pos
  have hA := r.one_le
  have hp := r.delta
  have lower (hs : 0.15 ≤ startX .inner x) :
      A⁻¹ * startX .inner x ≤ fderiv ℝ (startX .inner) x v ∧
      widthX^2 ≤ fderiv ℝ (postX .inner) x v := by
    rw [inner_post_deriv, start_post_deriv r]
    change 0.15 ≤ Ep.radial x / rimDelta at hs
    have hl : 0.1*rimDelta ≤ Ep.radial x := by price only [hs, hp]
    have hle := r.speed x hx hl g (hd.trans (by
      refine (pow_le_pow_of_le_one hw0.le h1 (by decide : 2 ≤ 12)).trans (hw.trans ?_)
      price only [hA, hp])) ht v hv hf
    constructor
    · change _ * (Ep.radial x / rimDelta) ≤ rimDelta⁻¹ * _
      exact le_trans (by ring_nf; exact le_rfl)
        (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp.le))
    · exact hw.trans (le_trans (by price only [hl, hA]) hle)
  have hi : C⁻¹ ≤ A⁻¹ * 0.15 := by price only [hC, hA]
  have hA0 : 0 ≤ A⁻¹ := by price only [hA]
  constructor
  · intro hs
    exact hi.trans ((mul_le_mul_of_nonneg_left hs.1 hA0).trans (lower hs.1).1)
  · intro hs
    refine le_trans ?_ (lower hs).2
    price only [hC, hA]
  · exact fun hs _ => (lower hs).2
  · intro _ hs
    refine le_trans ?_ (lower hs).1
    exact mul_le_mul_of_nonneg_right (by price only [hi, hA0]) (by price only [hs])
  · simp

theorem inner_slope (hC : 10*A ≤ C) (hd : rimDelta ≤ 1)
    (hx : x ∈ tube 1) (hp : |postX .inner x| ≤ C⁻¹) :
    C⁻¹ ≤ ‖fderiv ℝ (postX .inner) x‖ := by
  have hA := r.one_le
  have hi : C⁻¹ ≤ min A⁻¹ 0.1 := by price only [hA, hC]
  rw [le_min_iff] at hi
  rw [inner_post_deriv]
  refine hi.1.trans (le_trans ((r.slope x hx ?_).trans (le_abs_self _)) (slope_norm _ _))
  change |Ep.radial x - 0.7| ≤ _ at hp
  price only [hi.2, (abs_le.mp hp).1, hd]

theorem inner_overlap (hx : x ∈ over) :
    postX .inner x = rad x - 0.95 := by
  change Ep.radial x - 0.7 = _
  rw [r.overlap x ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩]; ring

theorem both_fit (q : Corridor B) (s : Side) (hx : ‖X.tail x‖ ≤ π)
    (hs : 0.15 ≤ startX s x) (hp : postX s x ≤ 0.01) :
    rad x ≤ 0.9999 := by
  by_contra! h
  rcases le_total 1 (rad x) with hu|hu
  · cases s
    · change Ep.radial x - 0.7 ≤ _ at hp
      price only [hp, r.outer x hx hu]
    · price only [hs, q.high x hx hu]
  have ho : x ∈ over := ⟨le_trans (by norm_num) h.le, hu⟩
  cases s
  · price only [h, hp, inner_overlap r ho]
  · price only [h, hs, (q.over x ho).1]

omit r in
structure Wide (C : ℝ) : Prop extends MarkerPointX C where
  apartWide (s : Side) (x : X 4) :
    startX s x ≤ 60.5 → postX s x ≤ -0.3
  entrySlope (s : Side) (x : X 4) : x ∈ tube 1 → startX s x ∈ Icc 0.15 60.5 →
    C⁻¹ ≤ ‖fderiv ℝ (startX s) x‖

theorem apart_wide (hd : rimDelta ≤ 0.001)
    (q : Corridor B) (s : Side) (x : X 4) (hs : startX s x ≤ 60.5) :
    postX s x ≤ -0.3 := by
  cases s with
  | inner =>
    change Ep.radial x / rimDelta ≤ _ at hs
    change Ep.radial x - 0.7 ≤ _
    price only [hs, r.delta, hd]
  | outer =>
    price only [hs, q.parallel x (hs.trans_lt (by norm_num))]

theorem entry_slope_wide (hC : 10*A ≤ C) (hd : rimDelta ≤ 0.001)
    (q : Corridor B) (s : Side) (x : X 4) (hx : x ∈ tube 1)
    (hs : startX s x ∈ Icc 0.15 60.5) :
    C⁻¹ ≤ ‖fderiv ℝ (startX s) x‖ := by
  cases s with
  | inner =>
    have hl : 0.15*rimDelta ≤ Ep.radial x := (le_div_iff₀ r.delta).mp hs.1
    have h := r.slope x hx (by price only [hl, r.delta])
    have h' := (h.trans (le_abs_self _)).trans (slope_norm _ _)
    rw [start_post_deriv r, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr r.delta.le)]
    exact ((le_trans (by price only [hC, r.one_le]) h').trans
      (le_mul_of_one_le_left (norm_nonneg _) (by price only [hd, r.delta])))
  | outer =>
    have hr : 0.5 ≤ rad x := by
      by_contra! e
      price only [hs.2, q.low x e.le]
    exact le_trans (by price only [hC, r.one_le]) (entry_slope ⟨hr, hx⟩)

theorem make_point {a c cost K : ℝ} (o : Check a c cost B K C)
    (hC : 10*A ≤ C) (hB : 4*B ≤ C)
    (hd : rimDelta ≤ 0.001)
    (hw : widthX^2 ≤ rimDelta / (10*A)) (h1 : widthX ≤ 1) :
    Wide C := by
  have q := o.co
  have hm := o.order
  have apart := apart_wide r hd q
  refine ⟨?_, apart, entry_slope_wide r hC hd q⟩
  have rp : PerX Δ Ep.radial := ⟨r.space, r.periodic⟩
  have hAC : A ≤ C := by price only [r.one_le, hC]
  have dp := r.delta
  have done : rimDelta ≤ 1 := hd.trans (by norm_num)
  constructor
  case start => exact fun | .inner => rp.map (· / rimDelta) | .outer => q.entry_per
  case post => exact fun | .inner => rp.map (· - 0.7) | .outer => q.post_per
  case start_reg =>
    exact fun | .inner => fun x hx => (r.reg x hx).div_const _ | .outer => q.entry_reg
  case post_reg =>
    exact fun | .inner => fun x hx => (r.reg x hx).sub contDiffAt_const | .outer => q.post_reg
  case delta_pos => exact dp
  case start_dist =>
    intro s x y
    cases s
    · change dist (Ep.radial x / _) (Ep.radial y / _) ≤ _
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos dp, div_mul_eq_mul_div, ← Real.dist_eq]
      exact div_le_div_of_nonneg_right ((r.lip x y).trans (by gcongr)) dp.le
    · refine (jets_lip q.entry_jets hm x y).trans ?_
      have hc : 0 ≤ C := zero_le_one.trans (r.one_le.trans hAC)
      exact mul_le_mul_of_nonneg_right (hB.trans (le_div_self hc dp done)) dist_nonneg
  case post_dist =>
    intro s x y
    cases s
    · change dist (Ep.radial x - _) (Ep.radial y - _) ≤ _
      rw [dist_sub_right]
      exact (r.lip x y).trans (by gcongr)
    · exact (jets_lip q.post_jets hm x y).trans (by gcongr)
  case start_annulus => exact fun _ => rfl
  case post_annulus => exact fun _ => rfl
  case start_overlap => exact fun x hx => (q.over x hx).1
  case post_overlap => exact fun x hx => ⟨inner_overlap r hx, (q.over x hx).2⟩
  case short =>
    intro x hx
    refine ⟨?_, q.low x hx⟩
    change Ep.radial x - 0.7 ≤ _
    price only [r.inner x hx]
  case outside =>
    intro x hx hs
    refine ⟨?_, q.high x hx hs⟩
    change _ ≤ Ep.radial x - 0.7
    price only [r.outer x hx hs]
  case apart => exact fun s x hs => apart s x (hs.trans (by norm_num))
  case fits => exact fun s _ => both_fit r q s
  case speed =>
    intro s x g v hx
    cases s
    · exact inner_speed r hC hw h1 hx
    · exact o.speeds hx
  case slope =>
    intro s x hx
    cases s
    · exact inner_slope r hC done hx
    · exact o.slope_bound hx
  case pre_gap => exact fun _ hx => (o.gap_bounds hx).1
  case post_gap => exact fun _ hx => (o.gap_bounds hx).2

end Point

theorem marker_point (w : Reference) (r : Rims) :
    ∃ C : ℝ, 1 ≤ C ∧ Ev (Wide C) := by
  obtain ⟨A, ha⟩ := r.point
  obtain ⟨C, a, c, cost, B, K, hone, hC, hB, o⟩ := w.outer (10*A)
  have hw := ((H.const_bd (10*A)).mul (width_mag.1.pow 2)).ev_lt
    (delta_mag r).2 (by push_cast; price only [υ_pos])
  have hd' : Ev (rimDelta ≤ 0.001) := r.deltaCv.eventually (ge_mem_nhds (by norm_num))
  have h1 : Ev (widthX ≤ 1) := width_cv.eventually (ge_mem_nhds zero_lt_one)
  refine ⟨C, hone, ?_⟩
  evt [ha, o, hw, hd', h1]
  refine make_point ha o hC hB hd' ?_ h1
  rw [Real.norm_of_nonneg ha.delta.le] at hw
  price only [(le_abs_self _).trans hw.le, ha.one_le]

/-! ## Inward cones

At any point of a zone one of the two inequalities has a margin.
For the other, if close to equality we have a lower bound on marker
slope. Thus a ball of directions preserving both inequalities for
very small steps (Lipschitz and Taylor estimates from jet bounds).
-/

section Taylor
omit [Epoch]

variable {B : ℝ}

theorem slope_direction (L : X 4 →L[ℝ] ℝ) (hp : 0 < ‖L‖) :
    ∃ v : X 4, ‖v‖ ≤ 1 ∧ ∀ u, dist u v ≤ 0.1 → ‖L‖/4 ≤ L u := by
  obtain ⟨x, hx, h⟩ := L.exists_lt_apply_of_lt_opNorm (half_lt_self hp)
  obtain ⟨v, hv, hl⟩ : ∃ v : X 4, ‖v‖ ≤ 1 ∧ ‖L‖/2 < L v := by
    rcases lt_abs.mp h with h|h
    · exact ⟨x, hx.le, h⟩
    · exact ⟨-x, by simpa using hx.le, by simpa using h⟩
  refine ⟨v, hv, fun u hu => ?_⟩
  vprice only [hu, hl, L.le_opNorm (u-v)]

section

variable {g : X 4 → ℝ} {x u : X 4} {t c : ℝ}

theorem jets_move (hf : JetsBd 2 g univ B)
    (hc : 0 < c) (h : c ≤ ‖fderiv ℝ g x‖) :
    ∃ v : X 4, ‖v‖ ≤ 1 ∧ ∀ u, dist u v ≤ 0.1 →
      ∀ t : ℝ, 0 ≤ t → B*t ≤ c/1000 → g x ≤ g (x+t • u) := by
  have hb := (norm_nonneg _).trans (jets_val hf (mem_univ x))
  obtain ⟨v, hv, hl⟩ := slope_direction _ (hc.trans_le h)
  refine ⟨v, hv, ?_⟩
  intro u hu t ht hd
  have htu : ‖t • u‖ ≤ 2*t := by vprice only [hv, hu, ht]
  have htaylor := jets_taylor hf x (x+t • u)
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at htaylor
  have herr : 16*B*‖t • u‖*‖t • u‖ ≤ t*c/4 := by
    price only [htu, norm_nonneg (t • u), hb, hd, ht, hc]
  have hm : c/4 ≤ fderiv ℝ g x u :=
    (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤4)).trans (hl u hu)
  have hneg : -(t*c/4) ≤ g (x+t•u) - g x - t*fderiv ℝ g x u :=
    (abs_le.mp (htaylor.trans herr)).1
  price only [hneg, mul_le_mul_of_nonneg_left hm ht]

theorem jets_buffer (hf : JetsBd 2 g univ B)
    (hu : ‖u‖ ≤ 2) (ht : 0 ≤ t) (hd : B*t ≤ c/1000) :
    g x - c ≤ g (x+t • u) := by
  have hb := (norm_nonneg _).trans (jets_val hf (mem_univ x))
  have h := jets_lip hf (by decide) x (x+t • u)
  vprice only [h, hu, ht, hd, hb]

end

theorem jets_pair_move {f g : X 4 → ℝ} {x : X 4} {c a b A : ℝ}
    (hf : JetsBd 2 f univ A) (hg : JetsBd 2 g univ B) (hc : 0 < c)
    (hf0 : a ≤ f x) (hg0 : b ≤ g x)
    (hm : f x < a+c → c ≤ ‖fderiv ℝ f x‖ ∧ b+c ≤ g x)
    (hn : g x < b+c → c ≤ ‖fderiv ℝ g x‖) :
    ∃ v : X 4, ‖v‖ ≤ 1 ∧ ∀ u, dist u v ≤ 0.1 →
      ∀ t : ℝ, 0 ≤ t → A*t ≤ c/1000 → B*t ≤ c/1000 →
        a ≤ f (x+t • u) ∧ b ≤ g (x+t • u) := by
  rcases lt_or_ge (f x) (a+c) with h|h
  · obtain ⟨v, hv, hl⟩ := jets_move hf hc (hm h).1
    exact ⟨v, hv, fun u hu t ht ha hb => ⟨hf0.trans (hl u hu t ht ha),
      (le_sub_iff_add_le.mpr (hm h).2).trans (jets_buffer hg (by vprice only [hu, hv]) ht hb)⟩⟩
  rcases lt_or_ge (g x) (b+c) with k|k
  · obtain ⟨v, hv, hl⟩ := jets_move hg hc (hn k)
    exact ⟨v, hv, fun u hu t ht ha hb => ⟨
      (le_sub_iff_add_le.mpr h).trans (jets_buffer hf (by vprice only [hu, hv]) ht ha),
      hg0.trans (hl u hu t ht hb)⟩⟩
  · refine ⟨0, by simp, fun u hu t ht ha hb => ?_⟩
    have hu' : ‖u‖ ≤ 2 := by vprice only [hu]
    exact ⟨(le_sub_iff_add_le.mpr h).trans (jets_buffer hf hu' ht ha),
      (le_sub_iff_add_le.mpr k).trans (jets_buffer hg hu' ht hb)⟩
end Taylor

theorem zone_cone [Cur] {A B C a b c : ℝ} {x : X 4} {s : Side}
    (hc : 0 < c) (hc1 : c ≤ 0.01) (hc2 : 2*c ≤ C⁻¹)
    (mk : Wide C)
    (ha : a ∈ Icc 0.25 60) (hb : |b| ≤ c)
    (he : JetsBd 2 (startX s) univ A)
    (hp : JetsBd 2 (postX s) univ B)
    (hx : x ∈ zoneX s a b) :
    ∃ v : X 4, ‖v‖ ≤ 1 ∧ ∀ u, dist u v ≤ 0.1 →
      ∀ t : ℝ, 0 ≤ t → A*t ≤ c/1000 → B*t ≤ c/1000 → t ≤ 0.00001 →
        x+t • u ∈ zoneX s a b := by
  obtain ⟨hx, hs, hp0⟩ := hx
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  have hl : 0.15 ≤ startX s x := by price only [ha.1, hs]
  have hf := mk.fits s x ((tail_mem hx).trans pi_gt.le) hl ((hp0.trans hbu).trans hc1)
  have step1 (he0 : startX s x < a+c) :
      c ≤ ‖fderiv ℝ (startX s) x‖ ∧ -b+c ≤ -postX s x := by
    have h : startX s x ≤ 60.5 := by price only [he0, ha.2, hc1]
    have hn := mk.entrySlope s x hx ⟨hl, h⟩
    exact ⟨le_trans (by price only [hc2, hc]) hn,
      by price only [mk.apartWide s x h, hbl, hc1]⟩
  have step2 (h0 : -postX s x < -b+c) :
      c ≤ ‖fderiv ℝ (fun y => -postX s y) x‖ := by
    rw [fderiv_fun_neg, norm_neg]
    refine (le_trans (by price only [hc, hc2]) (mk.slope s x hx ?_))
    exact abs_le.mpr ⟨by price only [hc2, h0, hbl], by price only [hc2, hp0, hbu, hc]⟩
  obtain ⟨v, hv, Hv⟩ := jets_pair_move he (jets_neg hp) hc hs (neg_le_neg hp0) step1 step2
  refine ⟨v, hv, fun u hu t ht hA hB ht' => ?_⟩
  obtain ⟨he', hp'⟩ := Hv u hu t ht hA hB
  refine ⟨?_, he', neg_le_neg_iff.mp hp'⟩
  have hd : dist (x+t•u) x ≤ 0.00002 := by vprice only [hv, hu, ht, ht']
  change rad _ ≤ 1
  price only [hf, hd, (abs_le.mp (rad_dist (x+t•u) x)).2]

/-- Geometry package. For API see Markers. -/
public theorem illumination (w : Reference) (r : Rims) : MarkersX := by
  obtain ⟨C, hC, mk⟩ := marker_point w r
  refine ⟨⟨C, hC, mk.mono fun h => h.toMarkerPointX⟩, delta_mag r, r.deltaCv,
    fun s => (marker_bands w r s).1, fun s => (marker_bands w r s).2, ?_⟩
  intro s a b ha hb x hx
  change Ev (x ∈ zoneX s a b) at hx
  obtain ⟨c, hc, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 0.01 ∧ 2*c ≤ C⁻¹ :=
    ⟨C⁻¹/100, by price only [hC], by price only [hC], by price only [hC]⟩
  have hb' : Ev (|b| ≤ c) := hb.abs.eventually (ge_mem_nhds (by simpa))
  obtain ⟨he, hp⟩ := marker_bands w r s
  have hm : 2 - preM/2 = 0 := by have := w.level; omega
  obtain ⟨A, hA, _, e⟩ := global_of_low
    (show (View.all H _).Low 2 0 (startX s) by simpa using he 2)
  obtain ⟨B, hB, _, p⟩ := global_of_low
    (show (View.all H _).Low 2 0 (postX s) by simpa [hm] using hp 2)
  have step : Ev (∃ v : X 4, ‖v‖ ≤ 1 ∧ ∀ u, dist u v ≤ 0.1 →
      ∀ t : ℝ, 0 ≤ t → A*t ≤ c/1000 → B*t ≤ c/1000 → t ≤ 0.00001 →
        x+t • u ∈ zoneX s a b) := by
    evt [mk, ha, hb', e, p, hx]
    exact zone_cone hc hc1 hc2 mk ha hb' e p hx
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp step
  refine ⟨v, 0.1, .of_le ?_, Ev.all (by norm_num), (H.const_mag (by norm_num)).2, ?_⟩
  · evt [hv]
    simpa using hv.1
  intro u hu r hr t ht ht'
  refine ⟨?_, .refl⟩
  change Ev (x+t•u ∈ zoneX s a b)
  have h : 0 < r := by simpa using hr
  have htA : Ev (A*t ≤ c/1000) := ((hA.mul ht).cv_of_neg (by price only [h])).eventually
    (ge_mem_nhds (by positivity))
  have htB : Ev (B*t ≤ c/1000) := ((hB.mul ht).cv_of_neg (by price only [h])).eventually
    (ge_mem_nhds (by positivity))
  have hts : Ev (t ≤ 0.00001) := (ht.cv_of_neg (by price only [h])).eventually
    (ge_mem_nhds (by norm_num))
  evt [hv, hu, ht', htA, htB, hts]
  exact hv.2 u hu t ht' htA htB hts

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EX
