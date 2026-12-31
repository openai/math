module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Crossing a sheet

Null rays through a sheet, if not generators, are strictly transverse to the
radial gap. Facing-positive sheets have positive gap after and negative before.
Also, on a periodic sheet, observing near-zero radial gap on a short arc suffices
to control distance to the lifted graph.

With `makeRay`, implementation of the minor ray-flow axioms used by `Basic`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

section
namespace Geometry.Sheet

open Bichar Ultra Filter Set
open scoped Topology FastInstances

theorem makeRay : RayAPI where
  local_lives := Lives.eventually
  end_ne hl := hl.finish.2
  self hl he := ⟨(pRay_self ..).trans (normed_eq he), mult_self _ _ hl.start.2⟩
  comp hu ht := ⟨hu.p_comp ht, (hu.mult_p_comp ht).symm⟩
  cd hl := ⟨hl.p_cd1, hl.mult_cd1.continuousAt⟩
  translation hl := ⟨(lives_shift _).2 hl, pRay_shift .., mult_shift ..⟩
  base_pc {g s t e c} _ hf := by
    obtain ⟨r, hr, he⟩ := exists_rescale (c.dress s e)
    rw [he]
    have he' : c.undress s (rescale r (c.dress s e)) = rescale r e := by
      refine Prod.ext rfl ?_
      change c.bwd (tx s e.1) (r • c.fwd (tx s e.1) e.2) = r • e.2
      rw [← hf.smul hr.le, hf.left]
    rw [pcRay, cRay, he', ray_rescale hr]
    rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.wav_tang_zero_iff {G : Mat 4 4} {p q : V 3}
    (h : Sliced G) (hp : p ≠ 0) (hq : q ≠ 0) :
    wav G p ⬝ᵥ tang G q = 0 ↔ dir p = dir q := by
  rw [← vel_eq_iff h hp hq]
  constructor
  · rw [wav_dot h hp, mul_eq_zero, or_iff_right (aff_neg h hp).ne]
    intro he
    have ht : tang G p ≠ 0 :=
      fun e => one_ne_zero (congr_fun e 0)
    obtain ⟨r, _, hq'⟩ := h.good.eq_smul (tang_causal h hp) ht (tang_causal h hq) he
    have hr : r = 1 := by simpa [tang] using (congr_fun hq' 0).symm
    rw [hr, one_smul] at hq'
    simpa only [tang, sp_tx] using congrArg sp hq'.symm
  · intro he
    have ht : tang G q = tang G p := congrArg (tx 1) he.symm
    rw [ht, wav_tang h hp]

variable {g : Met} {h : Sheet} {s t u : ℝ} {e : Phase}

/-- Gap is the first component of defect. -/
lemma defect_fst (h : Sheet) (s : ℝ) (e : Phase) :
    (h.defect s e).1 = h.gap (tx s e.1) :=
  (RadGraph.gap_tx h.radGraph s e.1).symm

lemma pt_of_gap {z : V 3} (hgap : h.gap (tx s z) = 0) :
    h.pt s (angle z) = tx s z := by
  rw [pt_eq _ _ (rad_angle _)]
  have he := RadGraph.proj_eq hgap
  simpa [RadGraph.proj, RadGraph.base] using he

lemma defect_zero_of_gap {e : Phase} (hgap : h.gap (tx s e.1) = 0) :
    h.defect s e = 0 ↔ e.2 = h.p s (angle e.1) := by
  rw [Prod.ext_iff, defect_fst, hgap]
  change (0 = (0:ℝ) ∧ e.2 - _ = 0) ↔ _
  rw [sub_eq_zero, and_iff_right rfl]
  rfl

namespace Valid

variable (hv : h.Valid g)
include hv

lemma gap_deriv (hl : Lives g s e t) (hgap : h.gap (event g s e t) = 0) :
    let d := h.facing t (angle (ray g s e t).1) * deriv (fun u => h.gap (event g s e u)) t
    0 ≤ d ∧ (d = 0 ↔ h.defect t (pRay g s e t) = 0) := by
  let x := angle (ray g s e t).1
  let G := g (event g s e t)
  let q := (ray g s e t).2
  let v := tang G q
  have hg : Sliced G := hl.finish.1.sliced
  have hq : q ≠ 0 := hl.finish.2
  have hc : HasDerivAt (event g s e) v t := hl.base_deriv
  have hd := (hv.radGraph_reg.cd_gap_zero (mem_univ _) hgap).differentiableAt (by decide)
  dsimp only
  have hc' : deriv (fun u => h.gap (event g s e u)) t =
      fderiv ℝ h.gap (event g s e t) v :=
    (hd.hasFDerivAt.comp_hasDerivAt _ hc).deriv
  have hw : wav G (h.p t x) ⬝ᵥ v =
      h.facing t x * fderiv ℝ h.gap (event g s e t) v := by
    have hh : h.pt t x = event g s e t := pt_of_gap hgap
    change wav (g (event g s e t)) _ ⬝ᵥ _ = _
    rw [← hh]
    exact hv.conormal ..
  rw [hc', ← hw]
  have hp := hv.p_ne t x
  refine ⟨(wav_spec hg hp).mono hg _ (tang_causal hg hq), ?_⟩
  change (wav G (h.p t x) ⬝ᵥ tang G q = 0) ↔ _
  have hz : h.gap (tx t (pRay g s e t).1) = 0 := hgap
  rw [wav_tang_zero_iff hg hp hq, dir_eq (hv.unit ..), defect_zero_of_gap hz]
  exact eq_comm

lemma gap_deriv_pos (hl : Lives g s e t) (hgap : h.gap (event g s e t) = 0)
    (hf : 0 < h.facing t (angle (ray g s e t).1))
    (hne : h.defect t (pRay g s e t) ≠ 0) :
    0 < deriv (fun u => h.gap (event g s e u)) t :=
  (mul_pos_iff_of_pos_left hf).mp ((hv.gap_deriv hl hgap).1.lt_of_ne
    (Ne.symm ((hv.gap_deriv hl hgap).2.not.mpr hne)))

lemma defect_pRay_of (ht : Lives g s e t) (hu : Lives g s e u)
    (hz : h.defect t (pRay g s e t) = 0) : h.defect u (pRay g s e u) = 0 := by
  rw [← ht.p_comp hu, (hv.defect_eq_zero _ _).mp hz, hv.invariant, hv.defect_phase]

lemma defect_pRay (ht : Lives g s e t) (hu : Lives g s e u) :
    h.defect t (pRay g s e t) = 0 ↔ h.defect u (pRay g s e u) = 0 :=
  ⟨hv.defect_pRay_of ht hu, hv.defect_pRay_of hu ht⟩

end Valid

lemma gap_zero_of_defect (hz : h.defect t (pRay g s e t) = 0) :
    h.gap (event g s e t) = 0 := by
  change h.gap (tx t (pRay g s e t).1) = _
  rw [← defect_fst, hz]
  rfl

/-- Propagation across positive simple zeros; allowing jumps away from zero. -/
lemma propagate_simple {f : ℝ → ℝ} (htu : t < u)
    (hn : ∀ v ∈ Icc t u, f v < 0 → ∀ᶠ w in 𝓝 v, f w < 0)
    (hp : ∀ v ∈ Icc t u, 0 < f v → ∀ᶠ w in 𝓝 v, 0 < f w)
    (hz : ∀ v ∈ Icc t u, f v = 0 → 0 < deriv f v)
    (ht : 0 ≤ f t) : 0 < f u := by
  have hsl (v) (hv : v ∈ Icc t u) (he : f v = 0) :
      ∀ᶠ w in 𝓝[≠] v, 0 < f w / (w-v) := by
    have hd := hz v hv he
    have ha := (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
    filter_upwards [ha.tendsto_slope.eventually (lt_mem_nhds hd)] with w hw
    change 0 < slope f v w at hw
    rwa [slope_def_field, he, sub_zero] at hw
  have hc : IsClosed ({v | 0 ≤ f v} ∩ Icc t u) := by
    rw [isClosed_iff_frequently]
    intro v hf
    have hv := isClosed_iff_frequently.mp isClosed_Icc v (hf.mono (fun w hw => hw.2))
    refine ⟨show 0 ≤ f v from le_of_not_gt fun h => ?_, hv⟩
    obtain ⟨w, ⟨hw, _⟩, hw'⟩ := (hf.and_eventually (hn v hv h)).exists
    exact hw'.not_ge hw
  have hh : Icc t u ⊆ {v | 0 ≤ f v} := by
    apply hc.Icc_subset_of_forall_mem_nhdsWithin ht
    rintro v ⟨hv, hv'⟩
    have hi := Ico_subset_Icc_self hv'
    change 0 ≤ f v at hv
    change ∀ᶠ w in 𝓝[>] v, 0 ≤ f w
    rcases hv.eq_or_lt with he | he
    · filter_upwards [(hsl _ hi he.symm).filter_mono (nhdsGT_le_nhdsNE v),
        self_mem_nhdsWithin] with w hw hw'
      exact ((div_pos_iff_of_pos_right (sub_pos.mpr hw')).mp hw).le
    · exact (hp v hi he).filter_mono nhdsWithin_le_nhds |>.mono (fun _ => le_of_lt)
  have hu := right_mem_Icc.mpr htu.le
  refine lt_of_le_of_ne (hh hu) fun he => ?_
  obtain ⟨w, ⟨hw, hi⟩, hw'⟩ := ((((hsl u hu he.symm).filter_mono (nhdsLT_le_nhdsNE u)).and
    (eventually_mem_set.mpr (Icc_mem_nhdsLT htu))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact hw.not_ge (div_nonpos_of_nonneg_of_nonpos (hh hi) (sub_neg.mpr hw').le)

namespace Valid

variable (hv : h.Valid g) (hf : ∀ t x, 0 < h.facing t x)
include hv hf

lemma gap_after (ht : Lives g s e t) (hu : Lives g s e u) (htu : t < u)
    (hgap : 0 ≤ h.gap (event g s e t)) (hne : h.defect t (pRay g s e t) ≠ 0) :
    0 < h.gap (event g s e u) := by
  have hl (v) (hi : v ∈ Icc t u) : Lives g s e v := by
    rcases uIcc_subset_uIcc_union_uIcc (b := s) (mem_uIcc_of_le hi.1 hi.2) with h|h
    · exact ht.sub (uIcc_comm t s ▸ h)
    · exact hu.sub h
  have hc (v) (hi : v ∈ Icc t u) : ContinuousAt (event g s e) v :=
    (hl v hi).base_deriv.continuousAt
  refine propagate_simple (f := fun v => h.gap (event g s e v)) htu
    (fun v hi h => (hc v hi).eventually
      (hv.radGraph_reg.eventually_neg (mem_univ _) h))
    (fun v hi h => (hc v hi).eventually
      (hv.radGraph_reg.eventually_pos (mem_univ _) h))
    (fun v hi h => hv.gap_deriv_pos (hl v hi) h (hf ..)
      ((hv.defect_pRay ht (hl v hi)).not.mp hne)) hgap

lemma trapped (ht : Lives g s e t) (hu : Lives g s e u) (htu : t < u)
    (hgt : 0 ≤ h.gap (event g s e t)) (hgu : h.gap (event g s e u) ≤ 0)
    {v : ℝ} (hl : Lives g s e v) :
    h.defect v (pRay g s e v) = 0 :=
  hv.defect_pRay_of ht hl (by_contra fun hn => hgu.not_gt
    (hv.gap_after hf ht hu htu hgt hn))

lemma gap_before (ht : Lives g s e t) (hu : Lives g s e u) (hut : u < t)
    (hgap : h.gap (event g s e t) ≤ 0) (hne : h.defect t (pRay g s e t) ≠ 0) :
    h.gap (event g s e u) < 0 :=
  lt_of_not_ge fun hn => hne (hv.trapped hf hu ht hut hn hgap ht)

lemma pos_after (ht : Lives g s e t) (hu : Lives g s e u) (htu : t ≤ u)
    (hgap : 0 < h.gap (event g s e t)) :
    0 < h.gap (event g s e u) := by
  rcases htu.eq_or_lt with rfl|hlt
  · exact hgap
  exact hv.gap_after hf ht hu hlt hgap.le (fun h => hgap.ne' (gap_zero_of_defect h))

lemma neg_before (ht : Lives g s e t) (hu : Lives g s e u) (hut : u ≤ t)
    (hgap : h.gap (event g s e t) < 0) :
    h.gap (event g s e u) < 0 := by
  rcases hut.eq_or_lt with rfl|hlt
  · exact hgap
  exact hv.gap_before hf ht hu hlt hgap.le (fun h => hgap.ne (gap_zero_of_defect h))

lemma nonneg_after (ht : Lives g s e t) (hu : Lives g s e u) (htu : t ≤ u)
    (hgap : 0 ≤ h.gap (event g s e t)) :
    0 ≤ h.gap (event g s e u) :=
  le_of_not_gt fun hn => hgap.not_gt (hv.neg_before hf hu ht htu hn)

lemma nonpos_before (ht : Lives g s e t) (hu : Lives g s e u) (hut : u ≤ t)
    (hgap : h.gap (event g s e t) ≤ 0) :
    h.gap (event g s e u) ≤ 0 :=
  le_of_not_gt fun hn => hgap.not_gt (hv.pos_after hf hu ht hut hn)
end Valid

namespace Valid

variable (hv : h.Valid g)
include hv

lemma defect_of_germ (he : rad e.2 = 1)
    (hz : ∀ᶠ t in 𝓝 s, h.gap (event g s e t) = 0) : h.defect s e = 0 := by
  have hp := pt_of_gap ((event_self g s e) ▸ hz.self_of_nhds)
  have hr : Regular g (tx s e.1) := by
    rw [← hp]
    exact (hv.lives _ _ s).start.1
  have hl : Lives g s e s := lives_refl
    ⟨hr, rad_pos_iff.mp (he.symm ▸ zero_lt_one)⟩
  have hd : deriv (fun t => h.gap (event g s e t)) s = 0 :=
    (EventuallyEq.deriv_eq (f := fun _ => 0) hz).trans (deriv_const ..)
  have hz' := (hv.gap_deriv hl hz.self_of_nhds).2.mp (by rw [hd, mul_zero])
  rwa [pRay_self, normed_eq he] at hz'

/-- Observation about near-standard center. -/
lemma near_obs {s : Hy ℝ} {s₀ L : ℝ} {e : Hy Phase}
    (hs : Near (𝓝 s₀) s) (he : Ev (rad e.2 = 1)) (hL : 0 < L)
    (hz : ∀ t : Hy ℝ, Ev (|t-s| < L) →
      Near (𝓝 0) (h.gap (event g s e t))) :
    Near (𝓝 0) (h.defect s e) := by
  obtain ⟨p, hp, hn⟩ := near_angle he
  obtain ⟨x, hx, ha⟩ := near_angle (x := angle e.1) (Eventually.of_forall fun _ => rad_angle _)
  have hc : Near (𝓝 (h.state (s₀,x))) (h.state (s,angle e.1)) :=
    (hv.reg s₀ hx).continuousAt.tendsto.comp (hs.tendsto.prodMk_nhds ha)
  have hr : Near (𝓝 (h.r s₀ x)) (rad e.1) := by
    have hg : Near (𝓝 0) (h.gap (event g s e s)) := hz _ (by simp [hL, ev_const])
    have ha := hg.tendsto.add hc.tendsto.fst_nhds
    rw [zero_add] at ha
    apply ha.congr'
    refine Eventually.of_forall fun i => ?_
    change h.gap (event g s e s) + _ = _
    rw [event_self, gap, RadGraph.gap_tx]
    exact sub_add_cancel ..
  let e₀ : Phase := ((h.phase s₀ x).1, p)
  have he₀ : Near (𝓝 e₀) e := by
    have hb := (hr.tendsto.smul ha.tendsto).prodMk_nhds hn
    unfold e₀
    rw [phase_fst, angle_eq hx]
    apply hb.congr'
    exact Eventually.of_forall fun _ => Prod.ext (rad_smul_angle _) rfl
  have hl : Lives g s₀ e₀ s₀ := lives_refl
    ⟨(hv.lives s₀ x s₀).start.1, rad_pos_iff.mp (hp.symm ▸ zero_lt_one)⟩
  have hz₀ : h.defect s₀ e₀ = 0 := by
    apply hv.defect_of_germ hp
    have hn₀ : sp (event g s₀ e₀ s₀) ≠ 0 := by
      rw [event_self, sp_tx]
      exact hv.phase_ne s₀ x
    have hn : ContinuousAt (fun t => sp (event g s₀ e₀ t)) s₀ := by
      simpa [event] using hl.deriv.continuousAt.fst
    filter_upwards [hl.eventually_end, hn.eventually_ne hn₀, Metric.ball_mem_nhds _ hL]
      with t ht htn htL
    have hz' := hz t (hs.tendsto.const_sub t |>.abs.eventually (gt_mem_nhds htL))
    have hev : Near (𝓝 (event g s₀ e₀ t)) (event g s e t) :=
      ht.cd1_event.continuousAt.tendsto.comp (hs.tendsto.prodMk_nhds
        (he₀.tendsto.prodMk_nhds tendsto_const_nhds))
    exact tendsto_nhds_unique
      ((hv.radGraph_reg.cd_gap (mem_univ _) htn).continuousAt.tendsto.comp hev) hz'
  have he' : h.defect s₀ e₀ = (h.r s₀ x, p) - h.state (s₀,x) := by
    dsimp only [defect, toState, e₀]
    rw [hv.rad_phase, hv.angle_phase, angle_eq hx]
  rw [← hz₀, he']
  exact (hr.tendsto.prodMk_nhds hn).sub hc

lemma observe_compact {I : Set ℝ} (hI : IsCompact I) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ I, ∀ e : Phase, rad e.2 = 1 →
      (∀ t, |t-s| < L → |h.gap (event g s e t)| ≤ δ) →
      ‖h.defect s e‖ < ε := by
  apply Exists.imp (fun δ => And.imp_right ev_const.mp)
  apply underspill (l := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin
  intro δ hδ
  refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun e =>
    ev_imp.mpr fun he => ev_imp.mpr fun hz => ?_
  obtain ⟨s₀, _, hn⟩ := near_of_isCompact hI hs
  have hd := hv.near_obs hn he hL fun t ht =>
    squeeze_zero_norm' ((hz.and ht).mono (fun h => h.1 _ h.2))
      (hδ.tendsto.mono_right nhdsWithin_le_nhds)
  exact hd.tendsto.norm.eventually (gt_mem_nhds (by rwa [norm_zero]))

/-- On a periodic sheet the lifted defect can be controlled by observing the gap
in a bounded time window alone. -/
lemma observe {P L ε : ℝ} (hp : h.Periodic g P) (hL : 0 < L) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s (e : Phase), rad e.2 = 1 →
      (∀ t, |t-s| < L → |h.gap (event g s e t)| ≤ δ) →
      ‖h.defect s e‖ < ε := by
  obtain ⟨δ, hδ, hd⟩ := hv.observe_compact
    (isCompact_Icc (a := 0) (b := 0+P)) hL hε
  refine ⟨δ, hδ, fun s e he hz => ?_⟩
  obtain ⟨n, hn, -⟩ := existsUnique_sub_zsmul_mem_Ico hp.pos s 0
  let a := n • P
  have hm : Bichar.shift a g = g := regionShift_zsmul hp.metric n
  have hh : h.shift a = h := shift_zsmul hp.sheet n
  have heq : h.defect s e = (h.shift a).defect (s-a) e :=
    (congrArg (fun t => h.defect t e) (sub_add_cancel s a)).symm
  rw [heq, hh]
  apply hd (s-a) (Ico_subset_Icc_self hn) e he
  intro t ht
  rw [← hm, ← hh, shift_gap, event, ray_shift, sub_add_cancel]
  dsimp only
  rw [tx_shift]
  apply hz (t+a)
  rwa [show t+a-s = t-(s-a) by abel]

end Valid

end Geometry.Sheet
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.makeRay

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
