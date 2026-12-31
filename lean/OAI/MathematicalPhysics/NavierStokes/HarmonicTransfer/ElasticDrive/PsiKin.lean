module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.BoreAndFaceEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.NormalizedBoreMismatch
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CurrentPump
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DomainExtensionAndAgreement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert

/-!
# Kinematic condition

After direct solve, mean compact continuity gives the inner kinematic
condition up to feed size (through the active region; at high labels
globally).
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ElasticDrive
open Analysis.AsymptoticField Set Packet
open scoped FastPack
open ContinuousLinearMap renaming map_add → ladd, map_zero → lzero

variable [Scale] {μ : Bool} {w : Width} {s : State}

open BoreBounds

namespace BoreBounds

lemma kin_split (s : State) :
    red s.iF - cv s.diY =
      (red s.feed.iF - cv s.feed.iY) + mean (dt s.N + dz s.flux) := by
  have eq : s.iF = s.feed.iF + ContinuationToEmission.current s.N s.flux := add_sub_assoc ..
  rw [eq, ladd, State.diY, cv_sub, ← ContinuationToEmission.red_current]
  unfold cv
  abel

lemma norm_low {f : Skt} {c} (h : WOver f tWeight univ c)
    (l : Label) (hl : l.low) : ‖f l‖ ≤ c.lo :=
  TrigonometricField.norm_le fun x hx => (h.plain x hx trivial).low hl

end BoreBounds

namespace State.Core

variable [Elastic] [DirectMap]

variable (h : s.Core μ w)
include h

lemma raw : Raw μ w s := ⟨h.trial.direct, h.trial.input, h.trial.rows⟩

lemma y_low (l : Label) (hl : l.low) :
    ‖(s.iY - (ExteriorPotential.half : Skt)) l‖ ≤ Real.exp (-0.56) := by
  rw [iY_sub]
  exact (norm_low h.raw.diY.bound l hl).trans (by tfast)

lemma f_low (l : Label) (hl : l.low) :
    ‖s.iF l‖ ≤ Real.exp (-0.56) :=
  (norm_low h.raw.iF.bound l hl).trans (by tfast)

lemma kin_feed : WOver (red s.feed.iF - cv s.feed.iY) tWeight univ
    (.const (Real.exp (-20))) := by
  have hf := h.raw.inp.feed
  have hy := cv_rough hf.good.iY.macro hf.bounds.iY (Real.exp_pos _).le
  exact ((hf.bounds.iF.red hf.good.iF.macro.z).le (by tfast)).sub_same (hy.le (by tfast))

variable [CoreLaw]

lemma compact_cont : Agree (Column (active μ)) (mean (dt s.N + dz s.flux)) 0 := by
  have ha b := (CoreLaw.cont h b).intY .core
  have hv := vert_intY (a := slab) .core
  simp only [hv.mean, ladd, hv.dt, hv.dz, lzero] at ha
  simp only [State.N, State.flux, ladd]
  rw [add_add_add_comm]
  exact ((ha .core).add (ha .spin)).trans (.of_eq (zero_add _))

lemma kin_diY : WOver (red s.iF - cv s.diY) tWeight (Column (active μ))
    (.const (Real.exp (-20))) := by
  rw [kin_split]
  have ha := (Agree.refl _ (red s.feed.iF - cv s.feed.iY)).add h.compact_cont
  rw [add_zero] at ha
  intro x hx hz l
  rw [ha l x hx hz]
  exact h.kin_feed x hx trivial l

lemma kin : WOver (red s.iF - cv s.iY) tWeight (Column (active μ))
    (.const (Real.exp (-20))) := by rw [cv_iY]; exact h.kin_diY

lemma kin_high_pt (l : Label) (hl : ¬l.low) {x} (hx : x ∈ slab.dom) :
    ‖(red s.iF - cv s.diY) l x‖ ≤ (tWeight x).eval l * Real.exp (-20) := by
  by_cases ha : x.2 ∈ front
  · have ht := h.kin_diY x hx (front_active μ ha) l
    rwa [Cost.eval_const] at ht
  · have hz : Wake x.2 := not_not.mp ha
    have hz' : ‖B‖ < ‖Frame.z x‖ := (show ‖B‖ < ‖Bs‖ by tfast).trans hz.1
    have hm := (h.raw.iF.good.macro.red.sub h.raw.diY.convect.good.macro).core
    have he : (red s.iF - cv s.diY) l x = 0 := by
      by_contra hn
      exact hl (hm.low_far hx hz' hn)
    rw [he, norm_zero]
    exact mul_nonneg ((tWeight x).nonneg_eval l) (Real.exp_pos _).le

lemma kin_high (l : Label) (hl : ¬l.low) :
    ‖(red s.iF - cv s.iY) l‖ ≤ Real.exp (-20) := by
  rw [cv_iY]
  exact TrigonometricField.norm_le fun _ hx => (h.kin_high_pt l hl hx).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le ((tWeight _).eval_le _))

end State.Core

/-!
## Low flux gain

Kinematic condition and narrow rates immediately give low flux
control, but *reduced*. On angular mean modes we recover flux by
integrating from upstream.
-/

namespace BoreBounds
open IsUltrametricDist

lemma axial_mvt (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom) {a b R}
    (h : ∀ z ∈ uIcc a b, ‖TrigonometricField.dz f (t, z)‖ ≤ R) :
    ‖f (t, b) - f (t, a)‖ ≤ ‖b - a‖ * R := by
  have hn : NearlyInternalOn (fun z => f (t, z)) (uIcc a b) :=
    f.reg.ni.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id) (fun _ _ => slab_mem.mpr ht)
  exact hn.norm_sub_le' (fun z _ => (f.along ((hasDerivAt_const z t).prodMk (hasDerivAt_id' z))
    (slab_mem.mpr ht)).hasDerivWithinAt) h

lemma active_lower {y z} (hz : z ∈ active μ) (hy : y ≤ z) : y ∈ active μ := by
  cases μ
  · trivial
  · exact fun h => hz (ZRight.of_le h hy)

abbrev upstream : 𝓡 := -cpowN 0.2

lemma upstream_left : ZLeft ‖B‖ upstream :=
  ⟨by unfold upstream; rw [norm_neg]; tfast, neg_neg_of_pos (cpowN_pos _)⟩

lemma active_from {y z} (hz : z ∈ active μ) (hy : y ∈ uIcc upstream z) :
    y ∈ active μ := by
  rcases le_max_iff.mp hy.2 with h | h
  · refine front_active _ ?_
    exact fun hw => hw.2.not_ge (h.trans upstream_left.2.le)
  · exact active_lower hz h

def reachSpan (z : 𝓡) := max (Real.exp 0.2) (zSpan z)

lemma reach_one (z) : 1 ≤ reachSpan z :=
  le_max_of_le_left (by tfast)

lemma reach_rate (z) : reachSpan z * zRate .narrow z ≤ Real.exp 0.2 := by
  apply (mul_le_mul_of_nonneg_left (zRate_narrow_le_zGain z)
    (zero_le_one.trans (reach_one z))).trans
  rw [reachSpan, mul_comm, mul_max_of_nonneg _ _ (zGain_pos z).le]
  exact max_le (mul_le_of_le_one_left (Real.exp_pos _).le (zGain_le z))
    ((zGain_mul_le z).trans (by tfast))

lemma upstream_dist {z} (hz : ‖z‖ ≤ ‖emissionTimescale‖) : ‖z - upstream‖ ≤ reachSpan z := by
  exact um_sub (le_max_of_le_right (le_min hz (le_max_right ..)))
    (by rw [upstream, norm_neg, norm_cpowN]; exact le_max_left ..)

abbrev rateLow := Real.exp (-1.4)

end BoreBounds

namespace State.Core
open IsUltrametricDist

variable [Elastic] [DirectMap] [CoreLaw]
variable (h : s.Core μ .narrow) {l : Label}
include h

lemma red_low (hl : l.low) {x} (hx : x ∈ slab.dom) (ha : x.2 ∈ active μ) :
    ‖red s.iF l x‖ ≤ rateLow := by
  have hc := cv_bound h.raw.diY.good.macro h.raw.diY.bound
  have hf := h.kin_diY.add (hc.restrict (subset_univ _))
  rw [sub_add_cancel] at hf
  exact ((hf.plain x hx ha).low hl).trans (by tfast)

lemma flux_growth (hl : l.low) {t} (ht : t ∈ timeTile.dom) {z} (ha : z ∈ active μ) :
    ‖s.iF l (t, z)‖ ≤ reachSpan z * rateLow := by
  by_cases hfar : ‖emissionTimescale‖ ≤ ‖z‖
  · have hr : ‖emissionTimescale‖ ≤ reachSpan z :=
      le_max_of_le_right (le_min le_rfl (le_max_of_le_right hfar))
    exact ((TrigonometricField.norm_apply_le ..).trans (h.f_low l hl)).trans
      ((show _ ≤ ‖emissionTimescale‖ * rateLow by tfast).trans
        (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le))
  have hf y := h.red_low hl (x := (t, y)) (slab_mem.mpr ht)
  simp only [red_apply, hl.cr_eq, inv_one, one_smul] at hf
  have hr : rateLow ≤ reachSpan z * rateLow :=
    le_mul_of_one_le_left (Real.exp_pos _).le (reach_one z)
  by_cases hm : Label.m l = 0
  · simp only [ite_eq_left hm] at hf
    refine um_pass (y := s.iF l (t, upstream)) ?_ ?_
    · exact (axial_mvt _ ht (fun y hy => hf y (active_from ha hy))).trans
        (mul_le_mul_of_nonneg_right (upstream_dist (le_of_not_ge hfar)) (Real.exp_pos _).le)
    · have hp : (t, upstream) ∈ ZPatch upstream := ZNear.refl ..
      have hu := (h.raw.iF.up upstream_left).plain _ (slab_mem.mpr ht) hp l
      rw [u1, Cost.eval_const] at hu
      exact ((hu.trans (mul_le_of_le_one_right (Real.exp_pos _).le (zGain_le _))).trans
        (by tfast)).trans hr
  · simp only [ite_eq_right hm] at hf
    exact (hf z ha).trans hr

lemma low : Low μ s where
  f_near l hl x hx ha hz := by
    have hr : reachSpan x.2 ≤ Real.exp 0.2 :=
      max_le le_rfl (min_le_of_right_le (max_le (by tfast) hz))
    exact (h.flux_growth hl (slab_mem.mp hx) ha).trans
      ((mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans (by tfast))
  f_far l hl x hx ha := by
    apply (h.flux_growth hl (slab_mem.mp hx) ha).trans
    rw [le_div_iff₀ (zRate_pos ..), mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (reach_rate _) (Real.exp_pos _).le).trans (by tfast)

end State.Core

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
