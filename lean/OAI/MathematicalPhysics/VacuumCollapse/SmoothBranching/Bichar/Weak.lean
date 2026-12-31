module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Corr
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Weak ray comparison

Locality for corrected comparison. Criteria by phase derivative.
Vertical estimate even for short segments. Generator criterion
by small primitives for the error in variational coefficients.
For simpler operations (restrict to smaller open set, change on an
initial set of indices), see also `Shift`; for corrected flows, C⁰
convergence and the basic generator criterion see `Corr`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar

set_option autoImplicit false

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Normed

variable {ι : Type*} {l : Filter ι} {gi : ι → Met} {ci : ι → Corr} {g : Met} {U : Set (V 4)}
variable {s t u : ℝ} {e : Phase}

/-! ## Local to global -/

/-- Projective comparison on one segment (used with Lite and correction
convergence). -/
def ProjAt (l : Filter ι) (gi : ι → Met) (ci : ι → Corr) (g : Met)
    (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  TendsCAt 1 l (fun i => inputs (pcRay (gi i) (ci i))) (inputs (pRay g)) (s, e, t)

/-- Full comparison on one segment. -/
def FullAt (l : Filter ι) (gi : ι → Met) (ci : ι → Corr) (g : Met)
    (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  TendsCAt 1 l (fun i => inputs (cRay (gi i) (ci i))) (inputs (ray g)) (s, e, t)

lemma Weak.projAt (h : Weak l gi ci g U) (ht : Through g U s e t) :
    ProjAt l gi ci g s e t :=
  h.proj _ ht

lemma Plus.fullAt (h : Plus l gi ci g U) (ht : Through g U s e t) :
    FullAt l gi ci g s e t :=
  h.full _ ht

private lemma tends_pair
    (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (ht : Through g U s e t) (hv : Through g U t (ray g s e t) u)
    (R : Phase →L[ℝ] Phase)
    (F : Met → Corr → ℝ → Phase → ℝ → Phase)
    (hr : R (F g Corr.unit s e t) = ray g s e t)
    (law : ∀ {g c s e u}, CLives g c s e t → CLives g c s e u →
      F g c t (R (F g c s e t)) u = F g c s e u) :
    let P := TendsCAt 1 l (fun i => inputs (F (gi i) (ci i))) (inputs (F g Corr.unit))
    P (s, e, t) → P (t, ray g s e t, u) → P (s, e, u) := by
  dsimp only
  intro h₁ h₂
  rw [← hr] at h₂
  have hfix : TendsCAt 1 l (fun _ _ => t) (fun _ => t) (s, e, u) :=
    contDiffAt_const.tendsCAt
  have hin := tendsCAt_fst.prodMk (tendsCAt_snd.fst.prodMk hfix)
  have hf := (hin.andThen h₁).andThen R.contDiff.contDiffAt.tendsCAt
  have hm := (hfix.prodMk (hf.prodMk tendsCAt_snd.snd)).andThen h₂
  have hu := ht.trans hv
  apply hm.congr
  · have he := (tendsto_fst.prodMk hin.tendsto).eventually (hl.eventually_clives hc ht)
    exact (he.and (hl.eventually_clives hc hu)).mono fun _ hy => law hy.1 hy.2
  · have he := hin.contDiffAt.continuousAt.eventually ht.lives.eventually
    exact (he.and hu.lives.eventually).mono fun _ hy => law (clives_unit.mpr hy.1)
      (clives_unit.mpr hy.2)

lemma ProjAt.trans (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (ht : Through g U s e t) (hv : Through g U t (ray g s e t) u)
    (h₁ : ProjAt l gi ci g s e t) (h₂ : ProjAt l gi ci g t (ray g s e t) u) :
    ProjAt l gi ci g s e u := by
  have hr := ht.lives.rad_pos
  refine tends_pair hl hc ht hv (rescaleL (rad (ray g s e t).2)) pcRay
    (rescale_normed (ray g s e t)) ?_ h₁ h₂
  intro _ _ _ _ _ h h'
  rw [rescaleL_apply, (h.pc_iff.mpr h').pc_rescale hr, h.pc_comp h']

lemma FullAt.trans (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (ht : Through g U s e t) (hv : Through g U t (ray g s e t) u)
    (h₁ : FullAt l gi ci g s e t) (h₂ : FullAt l gi ci g t (ray g s e t) u) :
    FullAt l gi ci g s e u :=
  tends_pair hl hc ht hv (.id ℝ Phase) cRay rfl (fun h => h.comp) h₁ h₂

lemma weak_of_short (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hs : ∀ s e, Through g U s e s →
      ∀ᶠ a in 𝓝 (s, e, s), ProjAt l gi ci g a.1 a.2.1 a.2.2) :
    Weak l gi ci g U :=
  ⟨hl, hc, fun _ ht =>
    Through.induction (ProjAt l gi ci g) hs (fun _ _ _ _ => ProjAt.trans hl hc) ht⟩

lemma plus_of_short (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hs : ∀ s e, Through g U s e s →
      ∀ᶠ a in 𝓝 (s, e, s), FullAt l gi ci g a.1 a.2.1 a.2.2) :
    Plus l gi ci g U :=
  plus_of_full hl hc fun _ ht =>
    Through.induction (FullAt l gi ci g) hs (fun _ _ _ _ => FullAt.trans hl hc) ht

lemma Weak.of_local (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ W, z ∈ W ∧ Weak l gi ci g W) :
    Weak l gi ci g U := by
  refine weak_of_short (Lite.of_local ho ?_) (TendsCorr.of_local ?_) ?_
  · intro z hz
    obtain ⟨W, hw, h⟩ := hl z hz
    exact ⟨W, hw, h.toLite⟩
  · intro z hz
    obtain ⟨W, hw, h⟩ := hl z hz
    exact ⟨W, hw, h.corr⟩
  · intro s e ht
    obtain ⟨_, hw, h⟩ := hl _ ht.start
    exact ((through_refl ht.lives.start hw).eventually h.op).mono
      fun _ ha => h.projAt ha

lemma Plus.of_local (ho : IsOpen U)
    (hl : ∀ z ∈ U, ∃ W, z ∈ W ∧ Plus l gi ci g W) :
    Plus l gi ci g U := by
  have hwk : Weak l gi ci g U := Weak.of_local ho (by
    intro z hz
    obtain ⟨W, hw, h⟩ := hl z hz
    exact ⟨W, hw, h.toWeak⟩)
  refine plus_of_short hwk.toLite hwk.corr ?_
  intro s e ht
  obtain ⟨_, hw, h⟩ := hl _ ht.start
  exact ((through_refl ht.lives.start hw).eventually h.op).mono
    fun _ ha => h.fullAt ha

/-! ## Replacing by locally agreeing (or conformal) metrics -/

variable {gi' : ι → Met} {di : ι → Corr} {g' : Met}

lemma BaseLimit.congr_local (h : BaseLimit l gi g U)
    (he : EqOn g g' U)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, gi y.1 y.2 = gi' y.1 y.2) :
    BaseLimit l gi' g' U := by
  have he' (z) (hz : z ∈ U) : g =ᶠ[𝓝 z] g' := (h.op.eventually_mem hz).mono fun _ hy => he hy
  refine ⟨h.op, fun z hz => (h.regular z hz).congr (he' z hz).symm, ?_,
    h.metric.congr hi he'⟩
  intro z hz
  exact ((h.eventually_regular z hz).and (hi z hz).eventually_snd).mono
    fun _ hy => hy.1.congr (EventuallyEq.symm hy.2)

/-- Replacement data for the metrics. -/
structure ConformalReplacement (l : Filter ι) (gi gi' : ι → Met) (g g' : Met)
    (U : Set (V 4)) : Prop where
  target : BaseLimit l gi' g' U
  limit : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ g' z = r • g z
  varying : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z,
    ∃ r : ℝ, 0 < r ∧ gi' y.1 y.2 = r • gi y.1 y.2

def CorrAgreement (l : Filter ι) (ci di : ι → Corr) (U : Set (V 4)) : Prop :=
  ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Agree (di y.1) y.2

lemma corrAgreement_self : CorrAgreement l ci ci U :=
  fun _ _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩

lemma Lite.eventually_corrected_sets (h : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (ht : Through g U s e t) {W : ι → Set (V 4)}
    (hw : Along g s e t fun z => ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∈ W y.1) :
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t), Through (gi y.1) (W y.1) y.2.1
      ((ci y.1).undress y.2.1 y.2.2.1) y.2.2.2 := by
  have hi := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  have hu := (hc.reindex tendsto_fst).tendsto_undress ht.start ht.lives.start.2
    hi.fst_nhds hi.snd_nhds.fst_nhds
  exact (tendsto_fst.prodMk (hi.fst_nhds.prodMk_nhds
    (hu.prodMk_nhds hi.snd_nhds.snd_nhds))).eventually (h.eventually_through_sets ht hw)

namespace ConformalReplacement

lemma of_eq (h : BaseLimit l gi g U)
    (he : EqOn g g' U)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, gi y.1 y.2 = gi' y.1 y.2) :
    ConformalReplacement l gi gi' g g' U where
  target := h.congr_local he hi
  limit _ hz := ⟨1, one_pos, by rw [one_smul, he hz]⟩
  varying z hz := (hi z hz).mono fun _ hy => ⟨1, one_pos, by rw [one_smul, hy]⟩

variable (h : ConformalReplacement l gi gi' g g' U)
include h

lemma source (hb : BaseLimit l gi g U) (ht : Through g' U s e t) :
    Through g U s e t :=
  (ht.conformal hb.op hb.regular (fun z hz => by
    obtain ⟨r, hr, he⟩ := h.limit z hz
    exact ⟨r⁻¹, inv_pos.mpr hr, by rw [he, inv_smul_smul₀ hr.ne']⟩)).1

lemma ray_eventually (ht : Through g U s e t) :
    inputs (ray g) =ᶠ[𝓝 (s, e, t)] inputs (ray g') :=
  (ht.eventually h.target.op).mono fun _ hy =>
    (hy.conformal h.target.op h.target.regular h.limit).2.symm

private def region (g g' : Met) : Set (V 4) :=
  interior {z | Regular g' z ∧ ∃ r : ℝ, 0 < r ∧ g' z = r • g z}

private lemma region_eventually (z : V 4) (hz : z ∈ U) :
    ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∈ region (gi y.1) (gi' y.1) :=
  ((h.target.eventually_regular z hz).and (h.varying z hz)).eventually_snd.mono
    fun _ hy => mem_interior_iff_mem_nhds.mpr hy

omit h in
private lemma replace (ht : Through g (region g g') s e t) :
    Lives g' s e t ∧ ray g s e t = ray g' s e t := by
  have hm := ht.conformal isOpen_interior (g' := g') (fun _ hz => (interior_subset hz).1)
    (fun _ hz => (interior_subset hz).2)
  exact ⟨hm.1.lives, hm.2.symm⟩

lemma lite (hl : Lite l gi g U) : Lite l gi' g' U := by
  apply lite_of_at h.target
  intro s e t ht'
  have ht := h.source hl.toBaseLimit ht'
  have hw := hl.eventually_through_sets ht (W := fun i => region (gi i) (gi' i))
    (fun _ hu => h.region_eventually _ (ht.mem _ hu))
  refine ⟨hw.mono (fun _ hy => (replace hy).1), ?_⟩
  have he : ray g s e t = ray g' s e t := (h.ray_eventually ht).eq_of_nhds
  rw [← he]
  exact (hl.at_segment ht).ray_tendsto.congr' (hw.mono fun _ hy => (replace hy).2)

omit h in
private lemma c_replace {c d : Corr}
    (ht : Through g (region g g' ∩ {z | c.Agree d z}) s (c.undress s e) t) :
    cRay g c s e t = cRay g' d s e t := by
  have hs : c.Agree d (tx s e.1) := ht.start.2
  have hf : c.Agree d (tx t (ray g s (c.undress s e) t).1) := ht.finish.2
  rw [cRay, cRay, hf.dress, ← hs.undress, (replace (ht.mono inter_subset_left)).2]

lemma c_eventually (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (ha : CorrAgreement l ci di U) (ht : Through g U s e t) :
    ∀ᶠ y in l ×ˢ 𝓝 (s, e, t), inputs (cRay (gi y.1) (ci y.1)) y.2 =
      inputs (cRay (gi' y.1) (di y.1)) y.2 := by
  let W i := region (gi i) (gi' i) ∩ {z | (ci i).Agree (di i) z}
  have hw := hl.eventually_corrected_sets hc ht (W := W)
    (fun _ hu => (h.region_eventually _ (ht.mem _ hu)).and (ha _ (ht.mem _ hu)))
  exact hw.mono fun _ hy => c_replace hy

lemma weak (hw : Weak l gi ci g U) (ha : CorrAgreement l ci di U) :
    Weak l gi' di g' U where
  toLite := h.lite hw.toLite
  corr := hw.corr.congr_local (fun _ _ => Eventually.of_forall fun _ => ⟨rfl, rfl⟩) ha
  proj := by
    rintro ⟨s, e, t⟩ ht'
    have ht : Through g U s e t := h.source hw.toBaseLimit ht'
    exact (hw.proj (s, e, t) ht).congr
      ((h.c_eventually hw.toLite hw.corr ha ht).mono fun _ hy => congrArg normed hy)
      ((h.ray_eventually ht).mono fun _ hy => congrArg normed hy)

lemma plus (hp : Plus l gi ci g U) (ha : CorrAgreement l ci di U) :
    Plus l gi' di g' U where
  toWeak := h.weak hp.toWeak ha
  full := by
    rintro ⟨s, e, t⟩ ht'
    have ht : Through g U s e t := h.source hp.toBaseLimit ht'
    exact (hp.full (s, e, t) ht).congr (h.c_eventually hp.toLite hp.corr ha ht)
      (h.ray_eventually ht)

end ConformalReplacement

lemma Lite.congr_local (h : Lite l gi g U)
    (he : EqOn g g' U)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, gi y.1 y.2 = gi' y.1 y.2) :
    Lite l gi' g' U :=
  (ConformalReplacement.of_eq h.toBaseLimit he hi).lite h

lemma Weak.congr_local (h : Weak l gi ci g U)
    (he : EqOn g g' U)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, gi y.1 y.2 = gi' y.1 y.2)
    (ha : CorrAgreement l ci di U) :
    Weak l gi' di g' U :=
  (ConformalReplacement.of_eq h.toBaseLimit he hi).weak h ha

lemma Weak.congr_corr (h : Weak l gi ci g U)
    (ha : CorrAgreement l ci di U) :
    Weak l gi di g U :=
  h.congr_local (fun _ _ => rfl) (fun _ _ => Eventually.of_forall fun _ => rfl) ha

lemma Plus.congr_local (h : Plus l gi ci g U)
    (he : EqOn g g' U)
    (hi : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, gi y.1 y.2 = gi' y.1 y.2)
    (ha : CorrAgreement l ci di U) :
    Plus l gi' di g' U :=
  (ConformalReplacement.of_eq h.toBaseLimit he hi).plus h ha

lemma Plus.congr_corr (h : Plus l gi ci g U)
    (ha : CorrAgreement l ci di U) :
    Plus l gi di g U :=
  h.congr_local (fun _ _ => rfl) (fun _ _ => Eventually.of_forall fun _ => rfl) ha

/-! ## Postcomposing corrections -/

lemma cRay_trans (g : Met) (c d : Corr) (s : ℝ) (e : Phase) (t : ℝ) :
    cRay g (c.trans d) s e t = d.dress t (cRay g c s (d.undress s e) t) := rfl

lemma pcRay_trans {c d : Corr}
    (hd : d.Fiber (tx t (pcRay g c s (d.undress s e) t).1)) :
    pcRay g (c.trans d) s e t = normed (d.dress t (pcRay g c s (d.undress s e) t)) :=
  (Corr.Fiber.dress_normed (e := cRay g c s (d.undress s e) t) hd).symm

lemma TendsCorrOne.inputsUndress (hd : TendsCorrOne l di Corr.unit U)
    (hq : (s, e) ∈ phaseOver U) (t : ℝ) :
    TendsCAt 1 l (fun i y => (y.1, (di i).undress y.1 y.2.1, y.2.2)) id (s, e, t) := by
  have hu := (tendsCAt_fst.prodMk tendsCAt_snd.fst).andThen (x := (s, e, t))
    (hd.undress hq.1 hq.2)
  have hh := tendsCAt_fst.prodMk (hu.prodMk tendsCAt_snd.snd)
  exact hh

lemma FullAt.post (h : FullAt l gi ci g s e t) (ht : Through g U s e t)
    (hd : TendsCorrOne l di Corr.unit U) :
    FullAt l gi (fun i => (ci i).trans (di i)) g s e t := by
  have hr := (hd.inputsUndress ht.phase_start t).andThen h
  have hh := (tendsCAt_snd.snd.prodMk hr).andThen (hd.dress ht.finish ht.lives.finish.2)
  exact hh

lemma ProjAt.post (h : ProjAt l gi ci g s e t) (ht : Through g U s e t)
    (hd : TendsCorrOne l di Corr.unit U) :
    ProjAt l gi (fun i => (ci i).trans (di i)) g s e t := by
  have hr := (hd.inputsUndress ht.phase_start t).andThen h
  have hq := tendsCAt_snd.snd.prodMk hr
  have hz : tx t (pRay g s e t).1 ∈ U := ht.finish
  have hn := ht.lives.p_finish.2
  have hh := (hq.andThen (hd.dress hz hn)).andThen (cd_normed hn).tendsCAt
  have hj := hq.tendsto
  have hg := (tendsto_fst.prodMk (tendsto_tx₄ hj.fst_nhds hj.snd_nhds.fst_nhds)).eventually
    (hd.corr.eventually_regular _ hz)
  apply hh.congr
  · exact hg.mono fun _ hy => (pcRay_trans hy.fiber).symm
  · exact Eventually.of_forall fun _ => normed_normed _

lemma Weak.post (h : Weak l gi ci g U) (hd : TendsCorrOne l di Corr.unit U) :
    Weak l gi (fun i => (ci i).trans (di i)) g U where
  toLite := h.toLite
  corr := h.corr.trans hd.corr
  proj _ ht := (h.projAt ht).post ht hd

lemma Plus.post (h : Plus l gi ci g U) (hd : TendsCorrOne l di Corr.unit U) :
    Plus l gi (fun i => (ci i).trans (di i)) g U where
  toWeak := h.toWeak.post hd
  full _ ht := (h.fullAt ht).post ht hd

lemma Corr.Fiber.cancel_rel {c : Corr} {z : V 4} (hc : c.Fiber z) (d : Corr) :
    (c.trans (c.symm.trans d)).Agree d z :=
  ⟨funext fun p => congrArg (d.fwd z) (hc.left p),
   funext fun p => hc.left (d.bwd z p)⟩

lemma Corr.Fiber.cancel_post {d : Corr} {z : V 4} (hd : d.Fiber z) (c : Corr) :
    ((c.trans d).trans d.symm).Agree c z :=
  ⟨funext fun p => hd.left (c.fwd z p),
   funext fun p => congrArg (c.bwd z) (hd.left p)⟩

lemma TendsCorr.cancel_rel (hc : TendsCorr l ci Corr.unit U) (di : ι → Corr) :
    CorrAgreement l (fun i => (ci i).trans ((ci i).symm.trans (di i))) di U :=
  fun z hz => (hc.eventually_regular z hz).mono fun _ hr => hr.fiber.cancel_rel _

lemma TendsCorr.cancel_post (hd : TendsCorr l di Corr.unit U) (ci : ι → Corr) :
    CorrAgreement l (fun i => ((ci i).trans (di i)).trans (di i).symm) ci U :=
  fun z hz => (hd.eventually_regular z hz).mono fun _ hr => hr.fiber.cancel_post _

lemma Weak.recorrect (h : Weak l gi ci g U)
    (hd : TendsCorrOne l (fun i => (ci i).symm.trans (di i)) Corr.unit U) :
    Weak l gi di g U :=
  (h.post hd).congr_corr (h.corr.cancel_rel di)

lemma weak_post_iff (hd : TendsCorrOne l di Corr.unit U) :
    Weak l gi (fun i => (ci i).trans (di i)) g U ↔ Weak l gi ci g U :=
  ⟨fun h => (h.post hd.symm).congr_corr (hd.corr.cancel_post ci), fun h => h.post hd⟩

lemma weak_iff_unit (hc : TendsCorrOne l ci Corr.unit U) :
    Weak l gi ci g U ↔ Weak l gi (fun _ => Corr.unit) g U :=
  weak_post_iff (ci := fun _ => Corr.unit) hc

lemma Plus.recorrect (h : Plus l gi ci g U)
    (hd : TendsCorrOne l (fun i => (ci i).symm.trans (di i)) Corr.unit U) :
    Plus l gi di g U :=
  (h.post hd).congr_corr (h.corr.cancel_rel di)

lemma plus_post_iff (hd : TendsCorrOne l di Corr.unit U) :
    Plus l gi (fun i => (ci i).trans (di i)) g U ↔ Plus l gi ci g U :=
  ⟨fun h => (h.post hd.symm).congr_corr (hd.corr.cancel_post ci), fun h => h.post hd⟩

lemma plus_iff_unit (hc : TendsCorrOne l ci Corr.unit U) :
    Plus l gi ci g U ↔ Plus l gi (fun _ => Corr.unit) g U :=
  plus_post_iff (ci := fun _ => Corr.unit) hc

/-! ## Criteria by phase derivative -/

open ContinuousLinearMap

/-- Extend a phase derivative to all inputs, given generators at the
two endpoints. -/
def extendD (v : Phase) (M : Phase →L[ℝ] Phase) (w : Phase) :
    (ℝ × Phase × ℝ) →L[ℝ] Phase :=
  let x := (fst ℝ _ _).comp (snd ℝ ℝ (Phase × ℝ))
  let s := fst ℝ ℝ (Phase × ℝ)
  let t := (snd ℝ _ _).comp (snd ℝ ℝ (Phase × ℝ))
  M.comp (x - s.smulRight v) + t.smulRight w

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma clm_fixed (A : E →L[ℝ] F) {v : E} {vi : ι → E} (hv : Tendsto vi l (𝓝 v)) :
    Tendsto (fun i => A (vi i)) l (𝓝 (A v)) :=
  (A.continuous.tendsto v).comp hv

lemma clm_comp {A : F →L[ℝ] G} {B : E →L[ℝ] F} {Ai : ι → F →L[ℝ] G} {Bi : ι → E →L[ℝ] F}
    (ha : Tendsto Ai l (𝓝 A)) (hb : Tendsto Bi l (𝓝 B)) :
    Tendsto (fun i => (Ai i).comp (Bi i)) l (𝓝 (A.comp B)) := by
  have hh := clm_ap (clm_fixed (compL ℝ E F G) ha) hb
  exact hh

lemma clm_smulRight (A : E →L[ℝ] ℝ) {v : F} {vi : ι → F} (hv : Tendsto vi l (𝓝 v)) :
    Tendsto (fun i => A.smulRight (vi i)) l (𝓝 (A.smulRight v)) :=
  clm_fixed (smulRightL ℝ E F A) hv

end

lemma tendsto_extendD {v w : Phase} {M : Phase →L[ℝ] Phase}
    {vi wi : ι → Phase} {Mi : ι → Phase →L[ℝ] Phase}
    (hv : Tendsto vi l (𝓝 v)) (hM : Tendsto Mi l (𝓝 M)) (hw : Tendsto wi l (𝓝 w)) :
    Tendsto (fun i => extendD (vi i) (Mi i) (wi i)) l (𝓝 (extendD v M w)) := by
  unfold extendD
  exact (clm_comp hM (tendsto_const_nhds.sub (clm_smulRight _ hv))).add (clm_smulRight _ hw)

lemma CLives.fderiv_eq {c : Corr} (h : CLives g c s e t) :
    fderiv ℝ (inputs (cRay g c)) (s, e, t) = extendD (cField g c (s, e))
      (phaseD (cRay g c) s e t) (cField g c (t, cRay g c s e t)) :=
  DFunLike.ext _ _ fun _ => h.fderiv_cRay _ _ _

lemma CLives.pc_fderiv_eq {c : Corr} (h : CLives g c s e t) :
    fderiv ℝ (inputs (pcRay g c)) (s, e, t) =
      extendD (rescale (rad e.2) (pcField g c (s, e))) (phaseD (pcRay g c) s e t)
        (pcField g c (t, pcRay g c s e t)) := by
  have hl := clives_refl h.start
  have hd := hl.norm_deriv
  rw [hl.self_eq] at hd
  have hv := (rescaleL (rad e.2)).hasFDerivAt.comp_hasDerivAt s hd
  have he : rescale (rad e.2) (pcRay g c s e s) = e := by rw [h.pc_self, rescale_normed]
  refine DFunLike.ext _ _ fun w => fderiv_inputs h.pc_cd1
    (q := fun u => rescale (rad e.2) (pcRay g c s e u)) he hv h.pc_deriv ?_ w.1 w.2.1 w.2.2
  exact hl.eventually_end.mono fun _ hu =>
    ((hu.pc_iff.mpr h).pc_rescale h.start_pos).trans (hu.pc_comp h)

/-- Phase derivative convergence (local at a segment). -/
def PhaseLimit (l : Filter ι) (Fi : ι → ℝ → Phase → ℝ → Phase)
    (F : ℝ → Phase → ℝ → Phase) (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  Tendsto (fun y => inputs (phaseD (Fi y.1)) y.2) (l ×ˢ 𝓝 (s, e, t))
    (𝓝 (phaseD F s e t))

lemma phaseLimit_of_full {Fi : ι → ℝ → Phase → ℝ → Phase} {F : ℝ → Phase → ℝ → Phase}
    (h : TendsCAt 1 l (fun i => inputs (Fi i)) (inputs F) (s, e, t)) :
    PhaseLimit l Fi F s e t :=
  (tends_phaseD (k := 0) h).tendsto

lemma fullAt_of_phase (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : GeneratorLimit l gi ci g U)
    (ht : Through g U s e t)
    (hd : PhaseLimit l (fun i => cRay (gi i) (ci i)) (ray g) s e t) :
    FullAt l gi ci g s e t := by
  have he := hl.eventually_clives hc ht
  have hr := (hl.c_full hc (s, e, t) ht).tendsto
  refine tends_one ht.lives.cd1 (he.mono fun _ hy => hy.cd1) hr ?_
  have hi := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  have hg := hf.reindex (tendsto_fst (g := 𝓝 (s, e, t)))
  have hv := hg.eval ht.phase_start (hi.fst_nhds.prodMk_nhds hi.snd_nhds.fst_nhds)
  have hw := hg.eval ht.phase_finish (hi.snd_nhds.snd_nhds.prodMk_nhds hr)
  rw [← cRay_unit, (clives_unit.mpr ht.lives).fderiv_eq, cField_unit, cRay_unit]
  exact (tendsto_extendD hv hd hw).congr' (he.mono fun _ hy => hy.fderiv_eq.symm)

def ProjGeneratorLimit (l : Filter ι) (gi : ι → Met) (ci : ι → Corr)
    (g : Met) (U : Set (V 4)) : Prop :=
  ∀ q ∈ phaseOver U, Tendsto (fun y => pcField (gi y.1) (ci y.1) y.2)
    (l ×ˢ 𝓝 q) (𝓝 (pField g q))

lemma Weak.projGenerator (h : Weak l gi ci g U) :
    ProjGeneratorLimit l gi ci g U :=
  h.pc_generator

lemma GeneratorLimit.proj (hf : GeneratorLimit l gi ci g U) :
    ProjGeneratorLimit l gi ci g U := by
  intro q hq
  have hd : ContinuousAt (fderiv ℝ normed) q.2 :=
    ((cd_normed hq.2).fderiv_right (m := 0) le_rfl).continuousAt
  have hm := hd.tendsto.comp (tendsto_snd (f := l) (g := 𝓝 q)).snd_nhds
  have hh := clm_ap hm (hf q hq)
  exact hh

lemma ProjGeneratorLimit.eval (hf : ProjGeneratorLimit l gi ci g U)
    {α : Type*} {m : Filter α} {a : α → ι} (ha : Tendsto a m l)
    {q : ℝ × Phase} (hq : q ∈ phaseOver U) {qi : α → ℝ × Phase} (hi : Tendsto qi m (𝓝 q)) :
    Tendsto (fun i => pcField (gi (a i)) (ci (a i)) (qi i)) m (𝓝 (pField g q)) :=
  evaluate (f := fun i => pcField (gi i) (ci i)) (hf q hq) ha hi

lemma tendsto_rescale {ei : ι → Phase} {r : ℝ} {ri : ι → ℝ}
    (hr : Tendsto ri l (𝓝 r)) (he : Tendsto ei l (𝓝 e)) :
    Tendsto (fun i => rescale (ri i) (ei i)) l (𝓝 (rescale r e)) :=
  he.fst_nhds.prodMk_nhds (hr.smul he.snd_nhds)

lemma projAt_of_phase (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : ProjGeneratorLimit l gi ci g U)
    (ht : Through g U s e t)
    (hd : PhaseLimit l (fun i => pcRay (gi i) (ci i)) (pRay g) s e t) :
    ProjAt l gi ci g s e t := by
  have he := hl.eventually_clives hc ht
  have hr := (hl.c_proj hc (s, e, t) ht).tendsto
  refine tends_one ht.lives.p_cd1 (he.mono fun _ hy => hy.pc_cd1) hr ?_
  have hi := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  have hq : (t, pRay g s e t) ∈ phaseOver U := ⟨ht.finish, ht.lives.p_finish.2⟩
  have hv := tendsto_rescale (tendsto_rad_mom hi.snd_nhds.fst_nhds)
    (hf.eval tendsto_fst ht.phase_start (hi.fst_nhds.prodMk_nhds hi.snd_nhds.fst_nhds))
  have hw := hf.eval tendsto_fst hq (hi.snd_nhds.snd_nhds.prodMk_nhds hr)
  rw [← pcRay_unit, (clives_unit.mpr ht.lives).pc_fderiv_eq, pcField_unit, pcRay_unit]
  exact (tendsto_extendD hv hd hw).congr' (he.mono fun _ hy => hy.pc_fderiv_eq.symm)

lemma weak_of_phase (hl : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : ProjGeneratorLimit l gi ci g U)
    (hd : ∀ s e t, Through g U s e t →
      PhaseLimit l (fun i => pcRay (gi i) (ci i)) (pRay g) s e t) :
    Weak l gi ci g U :=
  ⟨hl, hc, fun _ ht => projAt_of_phase hl hc hf ht (hd _ _ _ ht)⟩

lemma plus_of_phase (hb : BaseLimit l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : GeneratorLimit l gi ci g U)
    (hd : ∀ s e t, Through g U s e t →
      PhaseLimit l (fun i => cRay (gi i) (ci i)) (ray g) s e t) :
    Plus l gi ci g U := by
  have hl := lite_of_cField hb hc hf
  exact plus_of_full hl hc fun _ ht => fullAt_of_phase hl hc hf ht (hd _ _ _ ht)

/-! ## Short-segment estimate

Under Weak convergence we have vertical C¹ convergence even for secant
velocities, including at zero elapsed time. Cf. visible-paper B3.6.
The key is a cancellation for a ratio of derivative blocks.
-/

namespace Blocks

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma deriv_ratio {A B : ℝ → E →L[ℝ] E} {a b : E →L[ℝ] E}
    (hi : (A t).IsInvertible) (ha : HasDerivAt A a t) (hb : HasDerivAt B b t) :
    let R u := (A u).inverse.comp (B u)
    HasDerivAt R ((A t).inverse.comp (b - a.comp (R t))) t := by
  -- The ratio is differentiable; get its derivative from A R = B.
  intro R
  have hd := (hi.contDiffAt_map_inverse (n := 1)).differentiableAt_one.hasFDerivAt
    |>.comp_hasDerivAt t ha
  obtain ⟨r, h⟩ : ∃ r, HasDerivAt R r t := ⟨_, hd.clm_comp hb⟩
  have he : ∀ᶠ u in 𝓝 t, (A u).IsInvertible :=
    ha.continuousAt.eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  have heq := (ha.clm_comp h).unique (hb.congr_of_eventuallyEq (he.mono fun u hu =>
    DFunLike.ext _ _ fun x => hu.self_apply_inverse (B u x)))
  apply h.congr_deriv
  rw [← heq, add_sub_cancel_left]
  exact DFunLike.ext _ _ fun _ => (hi.inverse_apply_self _).symm

end

abbrev Row := Phase →L[ℝ] V 3
abbrev MatD := Phase →L[ℝ] Phase
abbrev Block := V 3 →L[ℝ] V 3

def X (M : MatD) : Row := (fst ℝ _ _).comp M
def P (M : MatD) : Row := (snd ℝ _ _).comp M
def a (F : Row) : Block := F.comp (inl ℝ _ _)
def b (F : Row) : Block := F.comp (inr ℝ _ _)

/-- Ratio A⁻¹B of position-row blocks. -/
def K (F : Row) : Block := (a F).inverse.comp (b F)

/-- Its rate of change; D is the vertical derivative of velocity. -/
def rate (M : MatD) (D : Block) : Block :=
  (a (X M)).inverse.comp (D.comp (b (P M) - (a (P M)).comp (K (X M))))

-- Horizontal derivative of velocity cancels. Indeed by definition,
-- A(Kv) = Bv, so (0,v) - (Kv,0) is sent to vertical.

lemma cancel (M : MatD) (hi : (a (X M)).IsInvertible) (J : Row) :
    b (J.comp M) - (a (J.comp M)).comp (K (X M)) =
      (b J).comp (b (P M) - (a (P M)).comp (K (X M))) := by
  refine DFunLike.ext _ _ fun v => ?_
  let x := K (X M) v
  have hx : (M (x, 0)).1 = (M (0, v)).1 := hi.self_apply_inverse _
  change J (M (0, v)) - J (M (x, 0)) = J (0, (M (0, v)).2 - (M (x, 0)).2)
  rw [← map_sub]
  exact congrArg J (Prod.ext (by rw [Prod.fst_sub, hx, sub_self]) rfl)

lemma pre_deriv (L : V 3 →L[ℝ] Phase) {F : ℝ → Row} {D : Row}
    (h : HasDerivAt F D t) :
    HasDerivAt (fun u => (F u).comp L) (D.comp L) t :=
  ((compL ℝ (V 3) Phase (V 3)).flip L).hasFDerivAt.comp_hasDerivAt t h

lemma deriv_K {F : ℝ → Row} {M : MatD} {J : Row}
    (he : F t = X M) (hi : (a (F t)).IsInvertible) (hd : HasDerivAt F (J.comp M) t) :
    HasDerivAt (fun u => K (F u)) (rate M (b J)) t := by
  have ha : HasDerivAt (fun u => a (F u)) (a (J.comp M)) t := pre_deriv _ hd
  have hb : HasDerivAt (fun u => b (F u)) (b (J.comp M)) t := pre_deriv _ hd
  have h : HasDerivAt (fun u => K (F u))
      ((a (F t)).inverse.comp (b (J.comp M) - (a (J.comp M)).comp (K (F t)))) t :=
    deriv_ratio hi ha hb
  rw [he] at hi
  rw [he, cancel M hi] at h
  exact h

lemma a_fst : a (fst ℝ _ _) = .id ℝ _ := rfl

lemma b_fst : b (fst ℝ _ _) = 0 := rfl

lemma K_fst : K (fst ℝ _ _) = 0 := by rw [K, a_fst, b_fst, inverse_id]; rfl

lemma rate_id (D : Block) : rate (.id ℝ _) D = D := by
  unfold rate
  rw [show X (.id ℝ _) = fst ℝ _ _ from rfl, a_fst, inverse_id,
    K_fst, comp_zero, sub_zero]
  rfl

lemma a_K {F : Row} (hi : (a F).IsInvertible) : (a F).comp (K F) = b F :=
  DFunLike.ext _ _ fun v => hi.self_apply_inverse (b F v)

variable {M : MatD} {Mi : ι → MatD} {F : Row} {Fi : ι → Row}

lemma tends_X (h : Tendsto Mi l (𝓝 M)) : Tendsto (fun i => X (Mi i)) l (𝓝 (X M)) :=
  clm_comp tendsto_const_nhds h

lemma tends_P (h : Tendsto Mi l (𝓝 M)) : Tendsto (fun i => P (Mi i)) l (𝓝 (P M)) :=
  clm_comp tendsto_const_nhds h

lemma tends_a (h : Tendsto Fi l (𝓝 F)) : Tendsto (fun i => a (Fi i)) l (𝓝 (a F)) :=
  clm_comp h tendsto_const_nhds

lemma tends_b (h : Tendsto Fi l (𝓝 F)) : Tendsto (fun i => b (Fi i)) l (𝓝 (b F)) :=
  clm_comp h tendsto_const_nhds

lemma tends_rate (h : Tendsto Mi l (𝓝 M)) (hi : (a (X M)).IsInvertible)
    {D : Block} {Di : ι → Block} (hd : Tendsto Di l (𝓝 D)) :
    Tendsto (fun i => rate (Mi i) (Di i)) l (𝓝 (rate M D)) := by
  have hx := tends_X h
  have hp := tends_P h
  have hv : Tendsto (fun i => (a (X (Mi i))).inverse) l (𝓝 (a (X M)).inverse) :=
    (hi.contDiffAt_map_inverse (n := 1)).continuousAt.tendsto.comp (tends_a hx)
  have hk : Tendsto (fun i => K (X (Mi i))) l (𝓝 (K (X M))) :=
    clm_comp hv (tends_b hx)
  exact clm_comp hv (clm_comp hd ((tends_b hp).sub (clm_comp (tends_a hp) hk)))

end Blocks

open Blocks

/-- Secant velocity for the corrected flow. -/
def cSec (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : V 3 :=
  if s = t then cVel g c (s, e)
  else (t - s)⁻¹ • ((cRay g c s e t).1 - e.1)

def cSecVert (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Block :=
  fderiv ℝ (fun p => cSec g c s (e.1, p) t) e.2

def posRow (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Row :=
  X (phaseD (pcRay g c) s e t)

def posRate (g : Met) (c : Corr) (s : ℝ) (e : Phase) (t : ℝ) : Block :=
  rate (phaseD (pcRay g c) s e t) (velVert g c (t, pcRay g c s e t))

lemma invertible_a_fst : (a (fst ℝ _ _)).IsInvertible :=
  ⟨.refl ℝ _, rfl⟩

variable {c : Corr}

lemma velVert_block (hq : (s, e) ∈ cDomain g c) :
    velVert g c (s, e) = b (fderiv ℝ (fun y => cVel g c (s, y)) e) :=
  DFunLike.ext _ _ (velVert_apply hq)

namespace CLives

variable (h : CLives g c s e t)
include h

lemma posRow_eq : posRow g c s e t = X (phaseD (cRay g c) s e t) :=
  DFunLike.ext _ _ h.pc_phaseD_fst

lemma posRow_self : posRow g c s e s = fst ℝ _ _ := by
  rw [(clives_refl h.start).posRow_eq, h.phaseD_self]
  rfl

lemma posRate_deriv (hi : (a (posRow g c s e t)).IsInvertible) :
    HasDerivAt (fun u => K (posRow g c s e u)) (posRate g c s e t) t := by
  rw [posRate, velVert_block h.pc_finish]
  exact deriv_K rfl hi h.deriv_phaseD_pc_fst

-- Same derivative from the unprojectivized flow. Useful on the
-- diagonal where the derivative matrix then is the identity.

lemma posRate_eq (hi : (a (posRow g c s e t)).IsInvertible) :
    posRate g c s e t = rate (phaseD (cRay g c) s e t) (velVert g c (t, cRay g c s e t)) := by
  rw [velVert_block h.finish]
  exact (h.posRate_deriv hi).unique (deriv_K h.posRow_eq hi
    (h.deriv_phaseD_fst.congr_of_eventuallyEq (h.eventually_end.mono fun _ hu => hu.posRow_eq)))

lemma posRate_self : posRate g c s e s = velVert g c (s, e) := by
  rw [(clives_refl h.start).posRate_eq (by rw [h.posRow_self]; exact invertible_a_fst),
    h.phaseD_self, rate_id, h.self_eq]

lemma cSec_cd : ContDiffAt ℝ 1 (fun y => cSec g c s y t) e := by
  by_cases he : s = t
  · simp only [cSec, ite_eq_left he]
    have hd := cdComp (contDiffAt_const.prodMk contDiffAt_id) (cd1_cVel h.start)
    exact hd
  · simp only [cSec, ite_eq_right he]
    exact (contDiffAt_const (c := (t-s)⁻¹)).smul ((cd_phase h.cd1).fst.sub contDiffAt_fst)

lemma cSec_cd_vertical :
    ContDiffAt ℝ 1 (fun p => cSec g c s (e.1, p) t) e.2 :=
  h.cSec_cd.comp e.2 (f := fun p => (e.1, p)) (contDiffAt_const.prodMk contDiffAt_id)

lemma cSecVert_eq (he : s ≠ t) :
    cSecVert g c s e t = (t - s)⁻¹ • b (posRow g c s e t) := by
  have hd : HasFDerivAt (fun p => (cRay g c s (e.1, p) t).1) (b (posRow g c s e t)) e.2 := by
    rw [h.posRow_eq]
    exact (phaseD_deriv h.cd1).fst.comp (f := fun p => (e.1, p)) e.2
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  simp only [cSecVert, cSec, ite_eq_right he]
  exact ((hd.sub_const e.1).const_smul (t-s)⁻¹).fderiv

end CLives

lemma cSecVert_self (g : Met) (c : Corr) (s : ℝ) (e : Phase) :
    cSecVert g c s e s = velVert g c (s, e) := by
  simp only [cSecVert, cSec, ite_true]; rfl

variable {si ti : ι → ℝ}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def divided (f d : ℝ → E) (s t : ℝ) : E :=
  if s = t then d s else (t - s)⁻¹ • (f t - f s)

lemma divided_bound {f d : ℝ → E} {v : E} {ε : ℝ}
    (hd : ∀ u ∈ uIcc s t, HasDerivAt f (d u) u ∧ dist (d u) v ≤ ε) :
    dist (divided f d s t) v ≤ ε := by
  unfold divided
  split
  · exact (hd s left_mem_uIcc).2
  · next h =>
      have hv (u : ℝ) : HasDerivAt (fun u => (u - s) • v) v u := by
        simpa using ((hasDerivAt_id' u).sub_const s).smul_const v
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => ((hd u hu).1.sub (hv u)).hasDerivWithinAt)
        (fun u hu => by simpa only [dist_eq_norm] using (hd u hu).2)
        (C := ε) (convex_Icc ..) left_mem_uIcc right_mem_uIcc
      have hn : t - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
      rw [mul_comm, dist_eq_norm, ← norm_smul, smul_sub, smul_inv_smul₀ hn, sub_right_comm]
      simpa using hm

lemma tendsto_divided {f d : ι → ℝ → E} {v : E}
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 s))
    (hd : ∀ᶠ y in l ×ˢ 𝓝 s, HasDerivAt (f y.1) (d y.1 y.2) y.2)
    (hv : Tendsto (fun y => d y.1 y.2) (l ×ˢ 𝓝 s) (𝓝 v)) :
    Tendsto (fun i => divided (f i) (d i) (si i) (ti i)) l (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_, ha, b, hb, hm⟩ :=
    eventually_prod_iff.mp (hd.and (Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε)))
  filter_upwards [ha, tendsto_smallSets_iff.mp (hs.uIcc ht) {u | b u} hb] with i hi hu
  exact lt_of_le_of_lt (divided_bound (fun _ hx => (hm hi (hu hx)).imp_right le_of_lt))
    (half_lt_self hε)

end

lemma eventually_times_ne (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t))
    (hst : s ≠ t) : ∀ᶠ i in l, si i ≠ ti i :=
  ((hs.sub ht).eventually_ne (sub_ne_zero.mpr hst)).mono fun _ => sub_ne_zero.mp

lemma CLives.cSec_divided (h : CLives g c s e t) :
    cSec g c s e t = divided (fun u => (cRay g c s e u).1)
      (fun u => cVel g c (u, cRay g c s e u)) s t := by
  simp only [cSec, divided, h.self_eq]

lemma CLives.vert_divided (h : CLives g c s e t)
    (hi : (a (posRow g c s e t)).IsInvertible) :
    cSecVert g c s e t = (a (posRow g c s e t)).comp
      (divided (fun u => K (posRow g c s e u)) (posRate g c s e) s t) := by
  unfold divided
  split
  · next he =>
      subst t
      rw [cSecVert_self, h.posRow_self, a_fst, h.posRate_self]
      rfl
  · next he =>
      dsimp only
      rw [h.cSecVert_eq he, h.posRow_self, K_fst, sub_zero, comp_smul, a_K hi]

variable {ei : ι → Phase}

namespace Lite

variable (h : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
include h hc

lemma tendsto_cSec (hl : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t)) :
    Tendsto (fun i => cSec (gi i) (ci i) (si i) (ei i) (ti i)) l
      (𝓝 (cSec g Corr.unit s e t)) := by
  by_cases hst : s = t
  · subst t
    have hr := h.reindex (tendsto_fst (g := 𝓝 s))
    have hd := hc.reindex (tendsto_fst (g := 𝓝 s))
    have hss := hs.comp (tendsto_fst (g := 𝓝 s))
    have hee := he.comp (tendsto_fst (g := 𝓝 s))
    have hev := hr.tends_clives hd hl hss hee tendsto_snd
    have hy := hr.tendsto_cRay hd hl hss hee tendsto_snd
    rw [ray_self] at hy
    have hv := hr.tendsto_cVel hd hl.phase_start tendsto_snd hy
    have hm := tendsto_divided hs ht
      (f := fun i u => (cRay (gi i) (ci i) (si i) (ei i) u).1)
      (d := fun i u => cVel (gi i) (ci i) (u, cRay (gi i) (ci i) (si i) (ei i) u))
      (hev.mono fun _ hy => hy.deriv_fst) hv
    rw [cSec, ite_eq_left rfl]
    exact hm.congr' ((h.tends_clives hc hl hs he ht).mono fun _ hy => hy.cSec_divided.symm)
  · have hr := h.tendsto_cRay hc hl hs he ht
    have hm := ((ht.sub hs).inv₀ (sub_ne_zero.mpr (Ne.symm hst))).smul
      (hr.fst_nhds.sub he.fst_nhds)
    rw [cSec, ite_eq_right hst, cRay_unit]
    apply hm.congr'
    filter_upwards [eventually_times_ne hs ht hst] with i hi
    rw [cSec, ite_eq_right hi]

end Lite

namespace Weak

variable (h : Weak l gi ci g U) (hl : Through g U s e t)
  (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t))
include h hl hs he ht

lemma pos_row :
    Tendsto (fun i => posRow (gi i) (ci i) (si i) (ei i) (ti i)) l
      (𝓝 (posRow g Corr.unit s e t)) :=
  tends_X (h.pc_phaseD hl hs he ht)

lemma pos_good (hi : (a (posRow g Corr.unit s e t)).IsInvertible) :
    ∀ᶠ i in l, (a (posRow (gi i) (ci i) (si i) (ei i) (ti i))).IsInvertible :=
  (tends_a (h.pos_row hl hs he ht)).eventually (ContinuousLinearEquiv.isOpen.mem_nhds hi)

lemma pos_rate (hi : (a (posRow g Corr.unit s e t)).IsInvertible) :
    Tendsto (fun i => posRate (gi i) (ci i) (si i) (ei i) (ti i)) l
      (𝓝 (posRate g Corr.unit s e t)) := by
  have hq : (t, pRay g s e t) ∈ phaseOver U := ⟨hl.finish, hl.lives.p_finish.2⟩
  have hd := h.tendsto_velVert h.corr hq ht (h.tendsto_pcRay h.corr hl hs he ht)
  have hh := tends_rate (h.pc_phaseD hl hs he ht) hi hd
  exact hh

/-- Vertical derivative convergence for secant velocity in corrected
coordinates. At collapsing segments take divided differences of K;
its time derivative converges by the preceding lemma. -/
lemma cSec_vert :
    Tendsto (fun i => cSecVert (gi i) (ci i) (si i) (ei i) (ti i)) l
      (𝓝 (cSecVert g Corr.unit s e t)) := by
  have hev := h.tends_clives h.corr hl hs he ht
  have hr := h.pos_row hl hs he ht
  have hcl := clives_unit.mpr hl.lives
  by_cases hst : s = t
  · subst t
    have hi : (a (posRow g Corr.unit s e s)).IsInvertible := by
      rw [hcl.posRow_self]; exact invertible_a_fst
    have h' := h.reindex (tendsto_fst (g := 𝓝 s))
    have hs' := hs.comp (tendsto_fst (g := 𝓝 s))
    have he' := he.comp (tendsto_fst (g := 𝓝 s))
    have hd := (h'.tends_clives h'.corr hl hs' he' tendsto_snd).and
      (h'.pos_good hl hs' he' tendsto_snd hi)
    have hv := h'.pos_rate hl hs' he' tendsto_snd hi
    have hk := tendsto_divided hs ht
      (f := fun i u => K (posRow (gi i) (ci i) (si i) (ei i) u))
      (d := fun i => posRate (gi i) (ci i) (si i) (ei i))
      (hd.mono fun _ hy => hy.1.posRate_deriv hy.2) hv
    rw [hcl.vert_divided hi, divided, ite_eq_left rfl]
    exact (clm_comp (tends_a hr) hk).congr'
      ((hev.and (h.pos_good hl hs he ht hi)).mono fun _ hy => (hy.1.vert_divided hy.2).symm)
  · rw [hcl.cSecVert_eq hst]
    have hm := ((ht.sub hs).inv₀ (sub_ne_zero.mpr (Ne.symm hst))).smul (tends_b hr)
    exact hm.congr'
      ((hev.and (eventually_times_ne hs ht hst)).mono fun _ hy => (hy.1.cSecVert_eq hy.2).symm)

end Weak

lemma pcRay_dress_fst (hc : c.Fiber (tx s e.1)) :
    (pcRay g c s (c.dress s e) t).1 = (ray g s e t).1 := by
  rw [pcRay_fst, cRay_dress hc, Corr.dress_fst]

lemma cSec_dress (hc : c.Fiber (tx s e.1)) :
    cSec g c s (c.dress s e) t = cSec g Corr.unit s e t := by
  simp only [cSec, cVel, Corr.dress_fst, hc.undress_dress, cRay_dress hc]
  rfl

lemma TendsCorr.fiber_eventually (hc : TendsCorr l ci c U)
    {z : V 4} (hz : z ∈ U) {zi : ι → V 4} (hi : Tendsto zi l (𝓝 z)) :
    ∀ᶠ i in l, (ci i).Fiber (zi i) :=
  ((tendsto_id.prodMk hi).eventually (hc.eventually_regular z hz)).mono fun _ hr => hr.fiber

namespace Weak

variable {xi : ι → V 3}
variable (h : Weak l gi ci g U) (hl : Through g U s e t)
  (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t)) (hx : Tendsto xi l (𝓝 e.1))
include h hl hs ht hx

lemma cSec_vertical :
    TendsCAt 1 l (fun i p => cSec (gi i) (ci i) (si i) (xi i, p) (ti i))
      (fun p => cSec g Corr.unit s (e.1, p) t) e.2 := by
  have hh := h.reindex (tendsto_fst (g := 𝓝 e.2))
  have hsi := hs.comp (tendsto_fst (g := 𝓝 e.2))
  have hti := ht.comp (tendsto_fst (g := 𝓝 e.2))
  have hei := (hx.comp tendsto_fst).prodMk_nhds (tendsto_snd (g := 𝓝 e.2))
  apply tends_one (clives_unit.mpr hl.lives).cSec_cd_vertical
  · exact (hh.tends_clives hh.corr hl hsi hei hti).mono fun _ hy => hy.cSec_cd_vertical
  · have hv := hh.tendsto_cSec hh.corr hl hsi hei hti
    exact hv
  · have hv := hh.cSec_vert hl hsi hei hti
    exact hv

/-- The same vertical convergence even for raw secants: compose with
input correction, which also converges vertically. -/
lemma sec_vertical :
    TendsCAt 1 l (fun i p => cSec (gi i) Corr.unit (si i) (xi i, p) (ti i))
      (fun p => cSec g Corr.unit s (e.1, p) t) e.2 := by
  have hz := tendsto_tx₄ hs hx
  have hm := (h.corr.vertical' hl.start hz hl.lives.start.2).andThen (h.cSec_vertical hl hs ht hx)
  apply hm.congr _ (EventuallyEq.refl ..)
  filter_upwards [tendsto_fst.eventually (h.corr.fiber_eventually hl.start hz)] with y hy
  exact cSec_dress (e := (xi y.1, y.2)) hy

lemma ray_vertical :
    TendsCAt 1 l (fun i p => (ray (gi i) (si i) (xi i, p) (ti i)).1)
      (fun p => (ray g s (e.1, p) t).1) e.2 := by
  have hz := tendsto_tx₄ hs hx
  have he := (tendsCAt_const hx).prodMk (h.corr.vertical' hl.start hz hl.lives.start.2)
  have hi := (tendsCAt_const hs).prodMk (he.prodMk (tendsCAt_const ht))
  have hm := (hi.andThen (h.proj (s, e, t) hl)).fst
  apply hm.congr _ (EventuallyEq.refl ..)
  filter_upwards [tendsto_fst.eventually (h.corr.fiber_eventually hl.start hz)] with y hy
  exact pcRay_dress_fst (e := (xi y.1, y.2)) hy

end Weak

end

/-!
## Variational comparison by primitive smallness

Generator criterion for `Plus`. Assume local convergence of generators.
Their phase derivatives needn't converge; assume the error term has
small primitive along rays (small even times its L¹ norm).
This gives convergence for the linear variational ODEs and thus C¹
convergence of the corrected flow.
-/

open Set Filter MeasureTheory intervalIntegral
open scoped Matrix.Norms.Elementwise
open scoped Topology FastInstances FastInstances.Normed

variable {ι : Type*} {l : Filter ι} {s t u K δ : ℝ}

/-- Error primitive control. -/
def PrimGood {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : ℝ → V) (s t δ : ℝ) : Prop :=
  ∀ u ∈ uIcc s t, ‖∫ v in s..u, E v‖ * (1 + ∫ v in uIoc s t, ‖E v‖) ≤ δ

namespace PrimGood

variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V] [CompleteSpace V]
  {X Y A B E : ℝ → V}

private lemma integral_deriv {f : ℝ → V} (hf : ContinuousOn f (uIcc s t)) (hu : u ∈ uIcc s t) :
    HasDerivWithinAt (fun v => ∫ w in s..v, f w) (f u) (uIcc s t) u := by
  have : Fact (u ∈ uIcc s t) := ⟨hu⟩
  refine integral_hasDerivWithinAt_right (t := uIcc s t)
    (hf.mono (uIcc_subset_uIcc_left hu)).intervalIntegrable ?_ (hf u hu)
  exact ⟨uIcc s t, self_mem_nhdsWithin, hf.aestronglyMeasurable measurableSet_uIcc⟩

omit [CompleteSpace V] in
private lemma norm_integral_le {f : ℝ → V} {g : ℝ → ℝ}
    (hg : IntegrableOn g (uIoc s t))
    (hb : ∀ v ∈ uIcc s t, ‖f v‖ ≤ g v) (hu : u ∈ uIcc s t) :
    ‖∫ v in s..u, f v‖ ≤ ∫ v in uIoc s t, g v := by
  have hsub := uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hu)
  rw [norm_integral_eq_norm_integral_uIoc]
  refine le_trans (MeasureTheory.norm_integral_le_of_norm_le (hg.mono_set hsub) ?_)
    (setIntegral_mono_set hg ?_ (Eventually.of_forall fun _ hv => hsub hv))
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    exact hb v (uIoc_subset_uIcc (hsub hv))
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    exact (norm_nonneg _).trans (hb v (uIoc_subset_uIcc hv))

omit [CompleteSpace V] in
private lemma via_gronwall {D W : ℝ → V} {r d : ℝ}
    (hk : 0 < K)
    (hw : ∀ u ∈ uIcc s t, HasDerivWithinAt W (A u * D u) (uIcc s t) u)
    (ha : ∀ u ∈ uIcc s t, ‖A u‖ ≤ K)
    (hr : ∀ u ∈ uIcc s t, ‖D u‖ ≤ ‖W u‖ + r)
    (hs : ‖W s‖ ≤ d) :
    ‖D t‖ ≤ Real.exp (K * |t - s|) * (d + r) := by
  have he : ‖W t‖ ≤ gronwallBound d K (K*r) |t-s| :=
    norm_le_gronwall hw hs fun u hu => calc
      ‖A u * D u‖ ≤ ‖A u‖ * ‖D u‖ := norm_mul_le ..
      _ ≤ K * (‖W u‖ + r) := mul_le_mul (ha u hu) (hr u hu) (norm_nonneg _) hk.le
      _ = _ := mul_add ..
  rw [gronwallBound_of_K_ne_0 hk.ne', mul_div_cancel_left₀ _ hk.ne'] at he
  linarith [hr t right_mem_uIcc]

omit [CompleteSpace V] in
private lemma integral_bound {f : ℝ → V} {C M N : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (uIcc s t))
    (hb : ∀ v ∈ uIcc s t, ‖f v‖ ≤ (C + M * g v) * N)
    (hu : u ∈ uIcc s t) :
    ‖∫ v in s..u, f v‖ ≤ (|t-s| * C + M * ∫ v in uIoc s t, g v) * N := by
  have hc : Integrable (fun _ => C) (volume.restrict (uIoc s t)) :=
    intervalIntegrable_const.def'
  have hm : Integrable (fun v => M * g v) (volume.restrict (uIoc s t)) :=
    (continuousOn_const.mul hg).intervalIntegrable.def'
  refine (norm_integral_le ?_ hb hu).trans_eq ?_
  · exact (hc.add hm).mul_const N
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_add hc hm,
    MeasureTheory.integral_const_mul, setIntegral_const, Measure.real,
    Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

/-- Hypotheses for the elementary estimate on one interval. -/
structure Setup (X A Y B E : ℝ → V) (s t K δ : ℝ) : Prop where
  dX : ∀ u ∈ uIcc s t, HasDerivWithinAt X (A u * X u) (uIcc s t) u
  dY : ∀ u ∈ uIcc s t, HasDerivWithinAt Y ((B u + E u) * Y u) (uIcc s t) u
  cA : ContinuousOn A (uIcc s t)
  cB : ContinuousOn B (uIcc s t)
  cE : ContinuousOn E (uIcc s t)
  len : |t-s| ≤ K
  bX : ∀ u ∈ uIcc s t, ‖X u‖ ≤ K
  bA : ∀ u ∈ uIcc s t, ‖A u‖ ≤ K
  bB : ∀ u ∈ uIcc s t, ‖B u‖ ≤ K
  start : ‖Y s - X s‖ ≤ δ
  err : ∀ u ∈ uIcc s t, ‖B u - A u‖ ≤ δ
  prim : PrimGood E s t δ

namespace Setup
variable (h : Setup X A Y B E s t K δ)
include h

private def cost (K : ℝ) : ℝ := 1 + (K * (1+K) + 1)

/-- Integration by parts: the corrected difference
`W = Y - X - P Y + ∫ (P (B+E) - (B-A)) Y`
has derivative `A (Y-X)`. The correction terms are small in sup norm,
relative to Y. -/
private lemma corrected (hk : 0 < K) (hd : 0 < δ)
    {N : ℝ} (hn : ∀ u ∈ uIcc s t, ‖Y u‖ ≤ N) :
    ∃ W : ℝ → V, ‖W s‖ ≤ δ ∧
      (∀ u ∈ uIcc s t, HasDerivWithinAt W (A u * (Y u - X u)) (uIcc s t) u) ∧
      (∀ u ∈ uIcc s t, ‖Y u - X u‖ ≤ ‖W u‖ + cost K * δ * N) := by
  let P := fun u => ∫ v in s..u, E v
  let f := fun v => (P v * (B v + E v) - (B v - A v)) * Y v
  have cp : ContinuousOn P (uIcc s t) :=
    fun _ hu => (integral_deriv h.cE hu).continuousWithinAt
  have cf : ContinuousOn f (uIcc s t) :=
    ((cp.mul (h.cB.add h.cE)).sub (h.cB.sub h.cA)).mul
      (fun u hu => (h.dY u hu).continuousWithinAt)
  let W := fun u => Y u - X u - P u * Y u + ∫ v in s..u, f v
  refine ⟨W, by simpa [W, P] using h.start, fun u hu => ?_, fun u hu => ?_⟩
  · refine ((((h.dY u hu).sub (h.dX u hu)).sub
      ((integral_deriv h.cE hu).mul (h.dY u hu))).add
      (integral_deriv cf hu)).congr_deriv ?_
    change _ - (_ + P u * _) + f u = _
    simp only [f, mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
    abel
  obtain ⟨w, hw, hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨u, hu⟩ cp.norm
  let M := ‖P w‖
  have hp : M + M * (∫ v in uIoc s t, ‖E v‖) ≤ δ := by
    simpa only [mul_add, mul_one] using h.prim w hw
  have m0 : 0 ≤ M := norm_nonneg _
  have n0 : 0 ≤ N := (norm_nonneg _).trans (hn u hu)
  have md : M ≤ δ := le_trans (le_add_of_nonneg_right (mul_nonneg m0
    (MeasureTheory.integral_nonneg fun _ => norm_nonneg _))) hp
  have fb (v) (hv : v ∈ uIcc s t) : ‖f v‖ ≤ (δ * (1+K) + M * ‖E v‖) * N := by
    apply (norm_mul_le ..).trans
    refine mul_le_mul ((norm_sub_le ..).trans ?_) (hn v hv) (norm_nonneg _) (by positivity)
    have hi : ‖P v * (B v + E v)‖ ≤ M * (K + ‖E v‖) :=
      (norm_mul_le ..).trans (mul_le_mul (hmax hv)
        ((norm_add_le ..).trans (add_le_add_left (h.bB v hv) _))
        (norm_nonneg _) m0)
    linarith [h.err v hv, mul_le_mul_of_nonneg_right md hk.le]
  have py : ‖P u * Y u‖ ≤ δ * N :=
    (norm_mul_le ..).trans (mul_le_mul ((hmax hu).trans md) (hn u hu) (norm_nonneg _) hd.le)
  have hi : ‖∫ v in s..u, f v‖ ≤ (K * (δ * (1+K)) + δ) * N :=
    (integral_bound h.cE.norm fb hu).trans (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right h.len (by positivity)) (by linarith)) n0)
  have he : Y u - X u = W u + (P u * Y u - ∫ v in s..u, f v) := by unfold W; abel
  rw [he]
  refine (norm_add_le ..).trans (add_le_add (le_refl _)
    (((norm_sub_le ..).trans (add_le_add py hi)).trans_eq ?_))
  unfold cost
  ring

private lemma estimate (hk : 0 < K) (hd : 0 < δ)
    (hr : Real.exp (K*K) * cost K * δ ≤ 1/2) :
    ‖Y t - X t‖ ≤ 2 * Real.exp (K*K) * (δ + cost K * δ * K) := by
  have hc : ContinuousOn (fun u => Y u - X u) (uIcc s t) :=
    fun u hu => ((h.dY u hu).sub (h.dX u hu)).continuousWithinAt
  obtain ⟨w, hw, hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨_, left_mem_uIcc⟩ hc.norm
  let D := ‖Y w - X w‖
  have hn : ∀ u ∈ uIcc s t, ‖Y u‖ ≤ D + K := fun u hu =>
    (norm_le_norm_sub_add _ _).trans (add_le_add (hmax hu) (h.bX u hu))
  obtain ⟨W, hws, hwd, hwr⟩ := h.corrected hk hd hn
  have hs := uIcc_subset_uIcc_left hw
  have hm := via_gronwall (D := fun u => Y u - X u) hk
    (fun u hu => (hwd u (hs hu)).mono hs)
    (fun u hu => h.bA _ (hs hu)) (fun u hu => hwr _ (hs hu)) hws
  have c0 : 0 ≤ cost K := by unfold cost; positivity
  have d0 : 0 ≤ D := norm_nonneg _
  have hK : |w-s| ≤ K := (abs_sub_le_of_uIcc_subset_uIcc hs).trans h.len
  have hD : D ≤ Real.exp (K*K) * (δ + cost K * δ * (D + K)) :=
    hm.trans (by gcongr)
  refine (hmax right_mem_uIcc).trans ?_
  change D ≤ _
  linarith [mul_le_mul_of_nonneg_right hr d0]

end Setup

/-- The small-primitive estimate on a bounded interval.
For fixed bounds (length, reference solution X, reference coefficients A B),
Y is close to X provided the initial error, error B - A and primitive condition
on E are sufficiently small. -/
lemma small (hk : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {X A Y B E : ℝ → V} {s t : ℝ},
      Setup X A Y B E s t K δ → ‖Y t - X t‖ < ε := by
  have h₁ : Continuous (fun δ => Real.exp (K*K) * Setup.cost K * δ) :=
    continuous_const.mul continuous_id'
  have h₂ : Continuous (fun δ => 2 * Real.exp (K*K) * (δ + Setup.cost K * δ * K)) := by
    fun_prop
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have ha : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Real.exp (K*K) * Setup.cost K * δ < 1/2 :=
    h₁.continuousWithinAt.eventually (gt_mem_nhds (by simp))
  have hb : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * Real.exp (K*K) * (δ + Setup.cost K * δ * K) < ε :=
    h₂.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  obtain ⟨δ, hd, hr, hb⟩ := (hp.and (ha.and hb)).exists
  exact ⟨δ, hd, fun h => lt_of_le_of_lt (h.estimate hk hd hr.le) hb⟩

/-- Primitive comparison for linear ODEs with moving endpoints. All
regularity, ODE and principal-part convergence hypotheses here are local
on the limiting time interval. -/
lemma tendsto_linear {si ti : ι → ℝ} {Yi Bi Ei : ι → ℝ → V}
    (hs : Tendsto si l (𝓝 s)) (ht : Tendsto ti l (𝓝 t))
    (href : ∀ u ∈ uIcc s t, ∀ᶠ v in 𝓝 u,
      HasDerivAt X (A v * X v) v ∧ ContinuousAt A v)
    (hsol : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 u,
      HasDerivAt (Yi z.1) ((Bi z.1 z.2 + Ei z.1 z.2) * Yi z.1 z.2) z.2 ∧
      ContinuousAt (Bi z.1) z.2 ∧ ContinuousAt (Ei z.1) z.2)
    (hb : ∀ u ∈ uIcc s t, Tendsto (fun z => Bi z.1 z.2) (l ×ˢ 𝓝 u) (𝓝 (A u)))
    (hprim : ∀ δ > 0, ∀ᶠ i in l, PrimGood (Ei i) (si i) (ti i) δ)
    (hinit : Tendsto (fun i => Yi i (si i)) l (𝓝 (X s))) :
    Tendsto (fun i => Yi i (ti i)) l (𝓝 (X t)) := by
  have cx : ∀ u ∈ uIcc s t, ContinuousAt X u :=
    fun _ hu => (href _ hu).self_of_nhds.1.continuousAt
  have ca : ∀ u ∈ uIcc s t, ContinuousAt A u :=
    fun _ hu => (href _ hu).self_of_nhds.2
  obtain ⟨a, ha⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (fun _ hu => (ca _ hu).continuousWithinAt)
  obtain ⟨x, hx⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (fun _ hu => (cx _ hu).continuousWithinAt)
  obtain ⟨K, htK, haK, hxK⟩ : ∃ K, |t-s| < K ∧ a < K ∧ x < K := by
    simpa only [max_lt_iff] using exists_gt (max |t-s| (max a x))
  have herr : Tendsto (fun i => Yi i (ti i) - X (ti i)) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hd, hsmall⟩ := small (V := V) ((abs_nonneg _).trans_lt htK) hε
    have hbd : ∀ᶠ i in l, ∀ u ∈ uIcc (si i) (ti i), ‖X u‖ < K ∧
        ‖A u‖ < K ∧ ‖Bi i u‖ < K ∧ ‖Bi i u - A u‖ < δ := by
      refine Evolution.eventually_uIcc hs ht fun u hu => ?_
      have ta := (ca _ hu).tendsto.comp (tendsto_snd (f := l))
      have tx := (cx _ hu).tendsto.comp (tendsto_snd (f := l))
      have h₁ := gt_mem_nhds ((ha _ hu).trans_lt haK)
      exact (tx.norm.eventually (gt_mem_nhds ((hx _ hu).trans_lt hxK))).and
        ((ta.norm.eventually h₁).and (((hb _ hu).norm.eventually h₁).and
          (((hb _ hu).sub ta).norm.eventually (gt_mem_nhds (by simpa)))))
    have hr : ∀ᶠ i in l, ∀ u ∈ uIcc (si i) (ti i),
        HasDerivAt X (A u * X u) u ∧ ContinuousAt A u :=
      Evolution.eventually_uIcc hs ht fun _ hu => tendsto_snd.eventually (href _ hu)
    have hstart : ∀ᶠ i in l, ‖Yi i (si i) - X (si i)‖ < δ :=
      (hinit.sub ((cx _ left_mem_uIcc).tendsto.comp hs)).norm.eventually (gt_mem_nhds (by simpa))
    have hy := Evolution.eventually_uIcc (p := fun i u =>
      HasDerivAt (Yi i) ((Bi i u + Ei i u) * Yi i u) u ∧
      ContinuousAt (Bi i) u ∧ ContinuousAt (Ei i) u) hs ht hsol
    filter_upwards [hr, hy, hbd, hstart,
      (ht.sub hs).abs.eventually (gt_mem_nhds htK), hprim δ hd]
      with i dr dy bd h0 hlen prim
    rw [dist_zero_right]
    exact hsmall ⟨fun _ hu => (dr _ hu).1.hasDerivWithinAt,
      fun _ hu => (dy _ hu).1.hasDerivWithinAt,
      fun _ hu => (dr _ hu).2.continuousWithinAt,
      fun _ hu => (dy _ hu).2.1.continuousWithinAt,
      fun _ hu => (dy _ hu).2.2.continuousWithinAt,
      hlen.le, fun _ hu => (bd _ hu).1.le, fun _ hu => (bd _ hu).2.1.le,
      fun _ hu => (bd _ hu).2.2.1.le, h0.le, fun _ hu => (bd _ hu).2.2.2.le, prim⟩
  have hend : Tendsto (fun i => X (ti i)) l (𝓝 (X t)) := (cx t right_mem_uIcc).tendsto.comp ht
  simpa using herr.add hend

end PrimGood

/-! ## Application to corrected rays -/

abbrev VarCoeff := ℝ × Phase → (Phase →L[ℝ] Phase)

/-- Phase variational coefficient of raw ray field.
For the corrected one see `cMat`. -/
def fieldD (g : Met) : VarCoeff :=
  fun q => fderiv ℝ (fun y => field g (q.1, y)) q.2

def alongC (g : Met) (c : Corr) (M : VarCoeff) (s : ℝ) (e : Phase) (t : ℝ) :
    Phase →L[ℝ] Phase :=
  M (t, cRay g c s e t)

/-- Difference of variational coefficients, along a corrected ray.
One can take M to be `fieldD` for a reference metric. -/
def dErr (g : Met) (c : Corr) (M : VarCoeff) (s : ℝ) (e : Phase) :
    ℝ → (Phase →L[ℝ] Phase) :=
  alongC g c (cMat g c - M) s e

/-- C¹ regularity of corrected generator locally eventually over U. -/
def GeneratorCD (l : Filter ι) (gi : ι → Met) (ci : ι → Corr) (U : Set (V 4)) : Prop :=
  ∀ q ∈ phaseOver U, ∀ᶠ z in l ×ˢ 𝓝 q, ContDiffAt ℝ 1 (cField (gi z.1) (ci z.1)) z.2

/-- C⁰ convergence of reference variational coefficients. -/
abbrev VarApprox (l : Filter ι) (Mi : ι → VarCoeff) (g : Met) (U : Set (V 4)) :=
  TendsCOn 0 l Mi (fieldD g) (phaseOver U)

/-- Smallness test local at a limiting through-segment. -/
def PrimTest (l : Filter ι) (gi : ι → Met) (ci : ι → Corr) (Mi : ι → VarCoeff)
    (s : ℝ) (e : Phase) (t : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ y in l ×ˢ 𝓝 (s, e, t),
    PrimGood (dErr (gi y.1) (ci y.1) (Mi y.1) y.2.1 y.2.2.1) y.2.1 y.2.2.2 δ

variable {gi : ι → Met} {ci : ι → Corr} {Mi : ι → VarCoeff}
  {g : Met} {c : Corr} {U : Set (V 4)} {e : Phase} {M : VarCoeff}

lemma dErr_eq :
    dErr g c M s e t = cMat g c (t, cRay g c s e t) - M (t, cRay g c s e t) := rfl

lemma CLives.continuous_alongC (h : CLives g c s e t)
    (hm : ContinuousAt M (t, cRay g c s e t)) :
    ContinuousAt (alongC g c M s e) t :=
  hm.comp (f := fun u => (u, cRay g c s e u)) (continuousAt_id.prodMk h.deriv.continuousAt)

lemma CLives.continuous_dErr (h : CLives g c s e t)
    (hr : ContDiffAt ℝ 1 (cField g c) (t, cRay g c s e t))
    (hm : ContinuousAt M (t, cRay g c s e t)) :
    ContinuousAt (dErr g c M s e) t :=
  h.continuous_alongC ((continuous_cMat hr).sub hm)

lemma CLives.deriv_split (h : CLives g c s e t)
    (hr : ContDiffAt ℝ 1 (cField g c) (t, cRay g c s e t)) (M : VarCoeff) :
    HasDerivAt (phaseD (cRay g c) s e)
      ((alongC g c M s e t + dErr g c M s e t) * phaseD (cRay g c) s e t) t := by
  rw [dErr_eq, alongC, add_sub_cancel]
  exact h.deriv_phaseD_cRay hr

lemma generatorCD_of_regular (hb : BaseLimit l gi g U)
    (hc : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Regular 2 y.2) :
    GeneratorCD l gi ci U := by
  rintro ⟨s, e⟩ hq
  have hz := ((txCLE 3).continuous.comp
    (continuous_fst.prodMk continuous_snd.fst)).tendsto (s, e)
  filter_upwards [hb.eventually_domain _ hq,
    (tendsto_fst.prodMk (hz.comp tendsto_snd)).eventually (hc _ hq.1)] with y hy hr
  exact cd1_cField hy hr

lemma GeneratorCD.reindex (h : GeneratorCD l gi ci U)
    {α : Type*} {a : α → ι} {m : Filter α} (ha : Tendsto a m l) :
    GeneratorCD m (fun i => gi (a i)) (fun i => ci (a i)) U :=
  fun q hq => (ha.prodMap tendsto_id).eventually (h q hq)

lemma varApprox_of_tends {ri : ι → Met} (hr : ∀ z ∈ U, Regular g z)
    (hm : TendsCOn 2 l ri g U) :
    VarApprox l (fun i => fieldD (ri i)) g U := by
  rintro ⟨s, e⟩ hq
  have hf := tends_field (e := e) (n := 1) (hm _ hq.1) (hr _ hq.1).sliced hq.2
  exact hf.fderiv2 le_rfl

namespace Lite

variable (h : Lite l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hr : GeneratorCD l gi ci U) (hm : VarApprox l Mi g U)
    {si ti : ι → ℝ} {ei : ι → Phase} (hl : Through g U s e t)
    (hs : Tendsto si l (𝓝 s)) (he : Tendsto ei l (𝓝 e))
include h hc hl hs he

private lemma tends_pair_cRay :
    Tendsto (fun z => (z.1, z.2, cRay (gi z.1) (ci z.1) (si z.1) (ei z.1) z.2))
      (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 (t, ray g s e t)) :=
  tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ((h.reindex tendsto_fst).tendsto_cRay
    (hc.reindex tendsto_fst) hl (hs.comp tendsto_fst) (he.comp tendsto_fst) tendsto_snd))

include hr hm

lemma eventually_var :
    ∀ᶠ z in l ×ˢ 𝓝 t,
      let e' := cRay (gi z.1) (ci z.1) (si z.1) (ei z.1) z.2
      CLives (gi z.1) (ci z.1) (si z.1) (ei z.1) z.2 ∧
      ContDiffAt ℝ 1 (cField (gi z.1) (ci z.1)) (z.2, e') ∧
      ContinuousAt (Mi z.1) (z.2, e') := by
  have hh := h.tends_pair_cRay hc hl hs he
  filter_upwards [(h.reindex tendsto_fst).tends_clives (hc.reindex tendsto_fst) hl
    (hs.comp tendsto_fst) (he.comp tendsto_fst) tendsto_snd,
    hh.eventually (hr _ hl.phase_finish),
    hh.eventually ((hm _ hl.phase_finish).eventually_contDiffAt le_rfl (by simp))]
    with z hz h₁ h₂
  exact ⟨hz, h₁, h₂.continuousAt⟩

lemma eventually_dErr (ht : Tendsto ti l (𝓝 t)) :
    ∀ᶠ i in l, ContinuousOn (dErr (gi i) (ci i) (Mi i) (si i) (ei i)) (uIcc (si i) (ti i)) := by
  have hb : ∀ᶠ i in l, ∀ u ∈ uIcc (si i) (ti i),
      ContinuousAt (dErr (gi i) (ci i) (Mi i) (si i) (ei i)) u :=
    Evolution.eventually_uIcc hs ht fun _ hu =>
      (h.eventually_var hc hr hm (hl.sub hu) hs he).mono fun _ hz =>
        hz.1.continuous_dErr hz.2.1 hz.2.2
  exact hb.mono fun _ hi u hu => (hi u hu).continuousWithinAt

lemma tendsto_phase_prim (ht : Tendsto ti l (𝓝 t))
    (hp : ∀ δ > 0, ∀ᶠ i in l,
      PrimGood (dErr (gi i) (ci i) (Mi i) (si i) (ei i)) (si i) (ti i) δ) :
    Tendsto (fun i => phaseD (cRay (gi i) (ci i)) (si i) (ei i) (ti i)) l
      (𝓝 (phaseD (ray g) s e t)) := by
  refine PrimGood.tendsto_linear (A := fun u => fieldD g (u, ray g s e u))
    (Yi := fun i => phaseD (cRay (gi i) (ci i)) (si i) (ei i))
    (Bi := fun i => alongC (gi i) (ci i) (Mi i) (si i) (ei i))
    hs ht ?_ ?_ ?_ hp ?_
  · intro u hu
    have hv := (hm _ (hl.sub hu).phase_finish).contDiffAt
    have hx := continuousAt_id.prodMk (hl.sub hu).lives.deriv.continuousAt
    filter_upwards [(hl.sub hu).lives.eventually_end,
      hx.eventually (hv.eventually (by simp))] with v hv hcd
    exact ⟨hv.deriv_phaseD_ray, hcd.continuousAt.comp (f := fun u => (u, ray g s e u))
      (continuousAt_id.prodMk hv.deriv.continuousAt)⟩
  · intro u hu
    exact (h.eventually_var hc hr hm (hl.sub hu) hs he).mono fun _ hz =>
      ⟨hz.1.deriv_split hz.2.1 _, hz.1.continuous_alongC hz.2.2,
        hz.1.continuous_dErr hz.2.1 hz.2.2⟩
  · intro u hu
    exact (hm _ (hl.sub hu).phase_finish).tendsto.comp (h.tends_pair_cRay hc (hl.sub hu) hs he)
  · rw [phaseD_self]
    exact tendsto_const_nhds.congr' ((h.tends_clives hc hl hs he ht).mono
      fun _ hi => hi.phaseD_self.symm)

end Lite

section

variable (hb : BaseLimit l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : GeneratorLimit l gi ci g U)
    (hr : GeneratorCD l gi ci U)
    (hm : VarApprox l Mi g U)
include hb hc hf hr hm

lemma fullAt_of_prim (hl : Through g U s e t)
    (hp : PrimTest l gi ci Mi s e t) :
    FullAt l gi ci g s e t := by
  have h := lite_of_cField hb hc hf
  refine fullAt_of_phase h hc hf hl ?_
  have hi := tendsto_snd (f := l) (g := 𝓝 (s, e, t))
  have H := (h.reindex tendsto_fst).tendsto_phase_prim
    (Mi := fun z => Mi z.1)
    (hc.reindex tendsto_fst) (hr.reindex tendsto_fst)
    (fun _ hq => (hm _ hq).reindex (a := Prod.fst) tendsto_fst)
    hl hi.fst_nhds hi.snd_nhds.fst_nhds hi.snd_nhds.snd_nhds
  exact H hp

lemma plus_of_prim_short
    (hp : ∀ s e, Through g U s e s →
      ∀ᶠ y in 𝓝 (s, e, s), PrimTest l gi ci Mi y.1 y.2.1 y.2.2) :
    Plus l gi ci g U := by
  refine plus_of_short (lite_of_cField hb hc hf) hc fun s e has => ?_
  filter_upwards [has.eventually hb.op, hp s e has] with y hy hpy
  exact fullAt_of_prim hb hc hf hr hm hy hpy

lemma plus_of_prim
    (hp : ∀ s e t, Through g U s e t → PrimTest l gi ci Mi s e t) :
    Plus l gi ci g U :=
  plus_of_full (lite_of_cField hb hc hf) hc fun _ ht =>
    fullAt_of_prim hb hc hf hr hm ht (hp _ _ _ ht)

end

/-- With actual convergence of variational coefficients the primitive
condition is superfluous. -/
lemma plus_of_cMat (hb : BaseLimit l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : GeneratorLimit l gi ci g U) (hr : GeneratorCD l gi ci U)
    (hm : VarApprox l (fun i => cMat (gi i) (ci i)) g U) :
    Plus l gi ci g U := by
  refine plus_of_prim hb hc hf hr hm (fun _ _ _ _ δ hd => Eventually.of_forall ?_)
  intro y u _
  simp [dErr_eq, hd.le]

lemma plus_of_tends_generator (hb : BaseLimit l gi g U) (hc : TendsCorr l ci Corr.unit U)
    (hf : TendsCOn 1 l (fun i => cField (gi i) (ci i)) (field g) (phaseOver U)) :
    Plus l gi ci g U :=
  plus_of_cMat hb hc (fun _ hq => (hf _ hq).tendsto)
    (fun _ hq => (hf _ hq).eventually_contDiffAt le_rfl (by simp))
    (fun _ hq => (hf _ hq).fderiv2 (m := 0) le_rfl)

/-- Example specialization: take the reference coefficients from a C²
converging family of metrics. -/
lemma plus_of_reference {ri : ι → Met} (hb : BaseLimit l gi g U)
    (hc : TendsCorr l ci Corr.unit U)
    (hf : GeneratorLimit l gi ci g U)
    (hr : ∀ z ∈ U, ∀ᶠ y in l ×ˢ 𝓝 z, (ci y.1).Regular 2 y.2)
    (hm : TendsCOn 2 l ri g U)
    (hp : ∀ s e t, Through g U s e t →
      PrimTest l gi ci (fun i => fieldD (ri i)) s e t) :
    Plus l gi ci g U :=
  plus_of_prim hb hc hf (generatorCD_of_regular hb hr) (varApprox_of_tends hb.regular hm) hp

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar
