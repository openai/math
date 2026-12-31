module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Packet
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build

open scoped Names

open_stabilization_methods

/-!
# Horizontal probes

Read spacetime jets, and their Eulerian variations, on finite-dimensional
probes. Specifically, both the trajectory of the cusp emitter and its
variation may be replaced, through second order in time, by a smooth path
and true parameter variation in this probe. It only has to use two nested
lens steps (for value, velocity and acceleration). Uses the motion and
tangent equations on a span; no assumptions of high time regularity.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

/-! ## Midpoint rule for predicting a 2-jet -/

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : ℝ → E} {t : ℝ}

lemma jet_two (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t)
    (h : f t = g t) (h' : deriv f t = deriv g t)
    (h'' : deriv (deriv f) t = deriv (deriv g) t) :
    EqJet 2 f g t := by
  refine ⟨hf, hg, fun j hj => ?_⟩
  ext
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  congr 1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · simpa
  · simpa
  · rw [show 2 = 1 + 1 from rfl]
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h''

lemma mp_second {w : ℝ → E} (hw : ContDiffAt ℝ 2 w t) (u : E) :
    let k (s : ℝ) := u + (s - t) • w s
    deriv k t = w t ∧ deriv (deriv k) t = 2 • deriv w t := by
  intro k
  have h : deriv k =ᶠ[𝓝 t] fun s => w s + (s - t) • deriv w s := by
    filter_upwards [hw.eventually (by decide)] with s hs
    have d := ((((hasDerivAt_id' s).sub_const t).smul
      (hs.differentiableAt (by decide)).hasDerivAt).const_add u).deriv
    simpa [k, add_comm] using! d
  constructor
  · simpa using h.self_of_nhds
  rw [h.deriv_eq]
  have d := (hw.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  simpa [two_smul] using! ((hw.differentiableAt (by decide)).hasDerivAt.add
    (((hasDerivAt_id' t).sub_const t).smul d.hasDerivAt)).deriv

lemma midpoint_jet (hf : ContDiffAt ℝ 2 f t) {T : Set ℝ}
    (hT : Span T) (ht : t ∈ T)
    {x : ℝ → G} {v} (hx : HasDerivAt x v t)
    {F : G → E} (hF : ContDiffAt ℝ 2 F (x t))
    (eqv : ∀ s ∈ T, HasDerivAt f (F (x s)) s) :
    EqJet 2 (fun s => f t + (s - t) • F (x t + ((s - t) / 2) • v)) f t := by
  let m := fun s => x t + ((s - t) / 2) • v
  have hm : m t = x t := by simp [m]
  have hw : ContDiffAt ℝ 2 (F ∘ m) t :=
    cdReach (f := m) (g := F) (contDiffAt_const.add (((contDiffAt_id.sub contDiffAt_const).div_const _).smul
      contDiffAt_const)) hF hm
  obtain ⟨a, b⟩ := mp_second hw (f t)
  refine jet_two (contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).smul hw)) hf
    (by simp) ?_ ?_
  · exact a.trans (by rw [Function.comp_apply, hm, (eqv t ht).deriv])
  refine b.trans ?_
  have h := hF.differentiableAt (by decide)
  have dx := h.hasFDerivAt.comp_hasDerivAt _ hx
  have dd := (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have e := dx.hasDerivWithinAt.congr (fun s hs => (eqv s hs).deriv) (eqv t ht).deriv
  have u := hT.uniqueDiffOn t ht
  rw [← dd.hasDerivAt.hasDerivWithinAt.derivWithin u, e.derivWithin u]
  rw [← hm] at h
  have dm : HasDerivAt m ((1 / 2 : ℝ) • v) t :=
    ((((hasDerivAt_id' t).sub_const t).div_const _).smul_const _).const_add _
  rw [(h.hasFDerivAt.comp_hasDerivAt t dm).deriv, hm, map_smul, two_smul, ← add_smul]
  norm_num

end

section
variable {E G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (see : X →L[ℝ] E) (read : X →L[ℝ] G)
  (step : X → G) (vel : G → E)

def sweep (a : X) (s : ℝ) : E :=
  see a + s • vel (read a + (s / 2) • step a)

variable {a b : X} {T : Set ℝ} {t : ℝ} {x dx : ℝ → G} {f : ℝ → E}

lemma sweep_cd (hs : ContDiffAt ℝ ∞ step a)
    (hv : ContDiffAt ℝ ∞ vel (read a)) :
    ContDiffAt ℝ ∞ (Function.uncurry (sweep see read step vel)) (a, 0) := by
  let c : X × ℝ := (a, 0)
  have h : ContDiffAt ℝ ∞ (fun z : X × ℝ => read z.1 + (z.2 / 2) • step z.1) c :=
    (read.contDiff.comp_contDiffAt c contDiffAt_fst).add
      ((contDiffAt_snd.div_const _).smul (hs.comp c contDiffAt_fst))
  have d := cdReach h hv (by simp [c])
  exact (see.contDiff.comp_contDiffAt c contDiffAt_fst).add (contDiffAt_snd.smul d)

lemma sweep_jet (hT : Span T) (ht : t ∈ T)
    (hv : ContDiffAt ℝ ∞ vel (x t))
    (hx : HasDerivAt x (step a) t)
    (hf : ContDiffAt ℝ 2 f t)
    (hd : ∀ s ∈ T, HasDerivAt f (vel (x s)) s)
    (hr : read a = x t) (he : see a = f t) :
    EqJet 2 (fun s => sweep see read step vel a (s - t)) f t := by
  simp only [sweep, he, hr]
  exact midpoint_jet hf hT ht hx (hv.of_le (by decide)) hd

lemma sweep_djet (hT : Span T) (ht : t ∈ T)
    (hv : ContDiffAt ℝ ∞ vel (x t)) (hs : ContDiffAt ℝ ∞ step a)
    (hx : HasDerivAt x (step a) t)
    (hy : HasDerivAt dx (fderiv ℝ step a b) t)
    (hf : ContDiffAt ℝ 2 f t)
    (hd : ∀ s ∈ T, HasDerivAt f (fderiv ℝ vel (x s) (dx s)) s)
    (hr : read a = x t) (hj : read b = dx t) (he : see b = f t)
    {p : ℝ → X} (hp : HasDerivAt p b 0) (e : p 0 = a) :
    EqJet 2 (fun s => deriv (fun c => sweep see read step vel (p c) (s - t)) 0) f t := by
  subst a
  let F (z : G × G) := fderiv ℝ vel z.1 z.2
  have hF : ContDiffAt ℝ 2 F (x t, dx t) :=
    ((hv.fderiv_right (by decide)).comp (x t, dx t) contDiffAt_fst).clm_apply contDiffAt_snd
  have h := midpoint_jet hf hT ht (hx.prodMk hy) hF hd
  refine h.congr_left ?_
  have hc : Continuous (fun s => read (p 0) + ((s - t) / 2) • step (p 0)) :=
    continuous_const.add (((continuous_id'.sub continuous_const).div_const _).smul continuous_const)
  have hc' := hc.continuousAt (x := t)
  rw [ContinuousAt, show _ + _ = x t by simp [hr]] at hc'
  filter_upwards [hc'.eventually ((hv.of_le (show 1 ≤ (∞:ℕ∞ω) by decide)).eventually (by decide))] with s hvs
  have st := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hp
  have rd := read.hasFDerivAt.comp_hasDerivAt _ hp
  have mid := rd.add (st.const_smul ((s - t) / 2))
  have d := (hvs.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ mid
  rw [← he, ← hr, ← hj]
  exact ((see.hasFDerivAt.comp_hasDerivAt _ hp).add (d.const_smul (s - t))).deriv

end

/-! ## Lens steps -/

abbrev Eye (θ : Turf) := Lens θ (focus θ)

def study (i : Input θ) (t : ℝ) : Eye θ := i.lens (focus θ) t
def dstudy (i v : Input θ) (t : ℝ) : Eye θ := i.dlens v (focus θ) t

variable (hθ : θ.Valid)

include hθ in
lemma cover : 1 ≤ depth θ ∧ depth θ + 1 ≤ focus θ ∧ focus θ + 2 ≤ buffer θ := by
  have := q_sizes hθ
  unfold depth focus buffer
  omega

include hθ in
lemma d_le : depth θ ≤ focus θ := Nat.le_of_succ_le (cover hθ).2.1

variable [Engine]

def velocity (z : Readout θ) : View θ :=
  Lens.track (z.low (cover hθ).1, cook z)

def observe : Eye θ →L[ℝ] Readout θ :=
  Lens.lowL (d_le hθ)

def step (a : Eye θ) : Readout θ :=
  Lens.roll (a.low (cover hθ).2.1, cook (observe hθ a))

def proxy :=
  sweep Lens.viewL (observe hθ) (step hθ) (velocity hθ)

variable {a b : Eye θ} {y : Readout θ}

@[simp] lemma proxy_zero (a) : proxy hθ a 0 = a.view := by simp [proxy, sweep, Lens.view]

variable [LocatorAPI]

lemma cd_velocity (hy : y.Fine) :
    ContDiffAt ℝ ∞ (velocity hθ) y :=
  Lens.cd_track.comp_contDiffAt _ (((Lens.lowL _).contDiff.contDiffAt).prodMk
    (LocatorAPI.smooth hθ hy))

lemma cd_step (ha : a.Fine) :
    ContDiffAt ℝ ∞ (step hθ) a :=
  Lens.cd_roll.comp_contDiffAt _ (((Lens.lowL _).contDiff.contDiffAt).prodMk
    ((LocatorAPI.smooth hθ (a := observe hθ a) ha).comp _ (observe hθ).contDiff.contDiffAt))

lemma cd_proxy (ha : a.Fine) :
    ContDiffAt ℝ ∞ (Function.uncurry (proxy hθ)) (a, 0) :=
  sweep_cd _ _ _ _ (cd_step hθ ha) (cd_velocity hθ (y := observe hθ a) ha)

omit [Engine] [LocatorAPI] in
lemma viaD {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x c v w} {f : E → G} {p : ℝ → E} (hf : DifferentiableAt ℝ f x)
    (hp : HasDerivAt p v c) (e : p c = x) (h : HasDerivAt (fun c => f (p c)) w c) :
    fderiv ℝ f x v = w := by
  subst x
  exact (hf.hasFDerivAt.comp_hasDerivAt c hp).unique h

omit [Engine] [LocatorAPI] in
lemma dReach {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x c v} {f : E → G} {p : ℝ → E} (hp : HasDerivAt p v c)
    (hf : DifferentiableAt ℝ f x) (e : p c = x) :
    HasDerivAt (fun c => f (p c)) (fderiv ℝ f x v) c := by
  subst x
  exact hf.hasFDerivAt.comp_hasDerivAt c hp

/-! ### Following trajectories -/

variable {i v : Input θ} {t : ℝ} {T : Set ℝ}

lemma w_slot (hi : i.Motion T) (ht : t ∈ T) :
    HasDerivAt i.q (cook (i.lens (depth θ) t)) t := by
  rw [← LocatorAPI.field]; exact hi.law _ ht

include hθ in
lemma dw_slot (hv : i.DMotion v T) (ht : t ∈ T) :
    HasDerivAt v.q (fderiv ℝ cook (i.lens (depth θ) t) (i.dlens v (depth θ) t)) t := by
  have := cover hθ
  rw [← LocatorAPI.dfield (at_tip (by omega) hv.reg i ht)]
  exact hv.dlaw _ ht

lemma w_view (hi : i.Motion T) (ht : t ∈ T) :
    HasDerivAt i.view (velocity hθ (i.lens (depth θ) t)) t := by
  have := cover hθ
  exact Input.hdr_view (at_tip (k := 1) (by omega) hi.reg i ht) (w_slot hi ht)

lemma w_lens (hi : i.Motion T) (ht : t ∈ T) :
    HasDerivAt (i.lens (depth θ)) (step hθ (study i t)) t := by
  have := cover hθ
  exact Input.hdr_lens (at_tip (by omega) hi.reg i ht) (w_slot hi ht)

lemma proxy_jet (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) :
    EqJet 2 (fun s => proxy hθ (study i t) (s - t)) i.view t := by
  exact sweep_jet _ _ _ _ hT ht (cd_velocity hθ (hi.lens ht)) (w_lens hθ hi ht)
    (view_valid hθ hi ht) (fun _ => w_view hθ hi) rfl (Input.view_lens ..)

omit [Engine] [LocatorAPI] in
lemma links {E X Y W G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] X) (M : E →L[ℝ] Y)
    {e} {f : Y → W} (hf : DifferentiableAt ℝ f (M e))
    {g : X × W → G} (hg : DifferentiableAt ℝ g (L e, f (M e))) (v) :
    fderiv ℝ (fun x => g (L x, f (M x))) e v =
      fderiv ℝ g (L e, f (M e)) (L v, fderiv ℝ f (M e) (M v)) :=
  let h := L.hasFDerivAt.prodMk (hf.hasFDerivAt.comp _ M.hasFDerivAt)
  congrArg (· v) (hg.hasFDerivAt.comp e h).fderiv

omit [Engine] [LocatorAPI] in
lemma lens_lowL {m n : ℕ} (h : m ≤ n) :
    Lens.lowL h (i.lens n t) = i.lens m t := rfl

omit [Engine] [LocatorAPI] in
lemma dlens_lowL {m n : ℕ} (h : m ≤ n) :
    Lens.lowL h (i.dlens v n t) = i.dlens v m t := rfl

lemma dw_view (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T) :
    HasDerivAt (i.dview v)
      (fderiv ℝ (velocity hθ) (i.lens (depth θ) t) (i.dlens v (depth θ) t)) t := by
  have := cover hθ
  have h := links (Lens.lowL this.1) (ContinuousLinearMap.id ℝ _) (e := i.lens (depth θ) t)
    ((LocatorAPI.smooth hθ (hi.lens ht)).differentiableAt (by decide))
    (Lens.cd_track.differentiable one_ne_zero _) (i.dlens v (depth θ) t)
  change fderiv ℝ (velocity hθ) (i.lens (depth θ) t) (i.dlens v (depth θ) t) = _ at h
  rw [h]
  simp only [lens_lowL, dlens_lowL, ContinuousLinearMap.id_apply]
  have hh := Input.hdr_dview (at_tip (k := 2) (by omega) hi.reg i ht)
    (at_tip (k := 1) (by omega) hv.reg i ht) (w_slot hi ht) (dw_slot hθ hv ht)
  exact hh

lemma dw_lens (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T) :
    HasDerivAt (i.dlens v (depth θ))
      (fderiv ℝ (step hθ) (study i t) (dstudy i v t)) t := by
  have := cover hθ
  have h := links (Lens.lowL this.2.1) (observe hθ) (e := study i t)
    ((LocatorAPI.smooth hθ (hi.lens ht)).differentiableAt (by decide))
    (Lens.cd_roll.differentiable one_ne_zero _) (dstudy i v t)
  change fderiv ℝ (step hθ) (study i t) (dstudy i v t) = _ at h
  rw [h]
  simp only [observe, study, dstudy, lens_lowL, dlens_lowL]
  have hh := Input.hdr_dlens (n := depth θ) (at_tip (by omega) hi.reg i ht)
    (at_tip (by omega) hv.reg i ht) (w_slot hi ht) (dw_slot hθ hv ht)
  exact hh

lemma proxy_djet (hT : Span T) (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T)
    {p : ℝ → Eye θ} (hp : HasDerivAt p (dstudy i v t) 0) (e : p 0 = study i t) :
    EqJet 2 (fun s => deriv (fun c => proxy hθ (p c) (s - t)) 0) (i.dview v) t := by
  have := cover hθ
  exact sweep_djet _ _ _ _ hT ht (cd_velocity hθ (hi.lens ht))
    (cd_step hθ (a := study i t) (hi.lens ht)) (w_lens hθ hi ht) (dw_lens hθ hi hv ht)
    (dview_valid hθ hi hv ht) (fun _ => dw_view hθ hi hv) rfl rfl
    (Input.view_dlens (n := focus θ) (at_tip (by omega) hi.reg i ht) (at_tip (by omega) hv.reg i ht))
    hp e

end

/-!
# Spatial and parameter jets
-/

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

open SmoothBranching.Extensions

section
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → X → E} {c : ℝ} {x : X}

lemma xd (hf : DifferentiableAt ℝ (Function.uncurry f) (c, x)) (v) :
    fderiv ℝ (f c) x v = fderiv ℝ (Function.uncurry f) (c, x) (0, v) :=
  let h := hf.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) c x).prodMk (hasFDerivAt_id ..))
  congrArg (· v) h.fderiv

lemma td (hf : DifferentiableAt ℝ (Function.uncurry f) (c, x)) :
    HasDerivAt (fun t => f t x) (fderiv ℝ (Function.uncurry f) (c, x) (1, 0)) c :=
  let he := (hasDerivAt_id' c).prodMk (hasDerivAt_const c x)
  let h := dReach he hf rfl
  h

def dots (c : ℝ) (f : ℝ → X → E) (x : X) :=
  deriv (fun t => f t x) c

lemma swap_xt (hf : ContDiffAt ℝ 2 (Function.uncurry f) (c, x)) (v) :
    HasDerivAt (fun t => fderiv ℝ (f t) x v)
      (fderiv ℝ (dots c f) x v) c := by
  let D := fderiv ℝ (Function.uncurry f)
  let l (w : ℝ × X) := ContinuousLinearMap.apply ℝ E w
  have hD : DifferentiableAt ℝ D (c, x) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have h : dots c f =ᶠ[𝓝 x] fun y => D (c, y) (1, 0) :=
    (((continuousAt_const (y := c)).prodMk continuousAt_id).eventually
      (hf.eventually (by decide))).mono fun _ h => (td (h.differentiableAt (by decide))).deriv
  rw [h.fderiv_eq]
  have k := (l (1, 0)).hasFDerivAt.comp x (hD.hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) c x).prodMk (hasFDerivAt_id ..)))
  change HasFDerivAt (fun y => D (c, y) (1, 0)) _ x at k
  rw [k.fderiv]
  change HasDerivAt _ (fderiv ℝ D (c, x) (0, v) (1, 0)) _
  unfold D
  rw [(hf.isSymmSndFDerivAt (by simp)).eq]
  have a := (l (0, v)).hasFDerivAt.comp_hasDerivAt c (td (f := fun t x => D (t, x)) hD)
  refine a.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
    (hf.eventually (by decide))] with t ht
  exact xd (ht.differentiableAt (by decide)) v

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : ℝ → (ι → ℝ) → E} {c : ℝ} {x : ι → ℝ}

lemma swap_pds (l : List ι)
    (hf : ContDiffAt ℝ (l.length + 1 : ℕ) (Function.uncurry f) (c, x)) :
    HasDerivAt (fun t => pds l (f t) x) (pds l (dots c f) x) c := by
  induction l generalizing x with
  | nil =>
    exact (td (hf.differentiableAt (by simp))).differentiableAt.hasDerivAt
  | cons i l ih =>
    let F t := pds l (f t)
    simp only [List.length_cons] at hf
    have hg := Jar.cd_pds (l := l) (k := 2) (hf.of_le (by push_cast; rw [add_comm 2]; exact le_rfl))
    have h : dots c F =ᶠ[𝓝 x] pds l (dots c f) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
        (hf.eventually (by simp))] with y hy
      exact (ih (hy.of_le (by simp))).deriv
    change HasDerivAt _ (pd i (pds l (dots c f)) x) _
    rw [← h.pd_eq]
    exact swap_xt (f := F) hg (Pi.single i 1)

lemma swap_jar {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) (Function.uncurry f) (c, x)) :
    HasDerivAt (fun t => jar n (f t) x) (jar n (dots c f) x) c :=
  hasDerivAt_pi.mpr fun s =>
    swap_pds s.val.toList (hf.of_le (by
      exact_mod_cast Nat.add_le_add_right
        (by simpa using Taylor.mem_through.mp s.property : s.val.toList.length ≤ n) 1))

end

lemma swap_j2 {f : ℝ → V 4 → E} {c x}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (c, x)) :
    HasDerivAt (fun t => j2 (f t) x) (j2 (dots c f) x) c := by
  refine (HasDerivAt.prodMk (HasDerivAt.prodMk ?_ ?_) ?_)
  · exact swap_pds [] (hf.of_le (by decide))
  · exact hasDerivAt_pi.mpr fun i => swap_pds [i] (hf.of_le (by simp; decide))
  · exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => swap_pds [i, j] hf

lemma jet_two_eq {x} {f g : V 4 → E} (h : EqJet 2 f g x) :
    j2 f x = j2 g x :=
  Prod.ext (Prod.ext h.value (funext fun i => h.pds_eq (l := [i]) (by simp)))
    (funext fun i => funext fun j => h.pds_eq (l := [i, j]) (by simp))

lemma variation_jet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {z : V 4} {u v : V 4 → G} {f : ℝ → V 4 → G}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (0, z))
    (hu : EqJet 2 (f 0) u z)
    (hv : EqJet 2 (dots 0 f) v z)
    {F : G → E} (hF : ContDiffAt ℝ 3 F (u z)) :
    HasDerivAt (fun t => j2 (fun x => F (f t x)) z)
      (j2 (fun x => fderiv ℝ F (u x) (v x)) z) 0 := by
  let q t x := F (f t x)
  have h := swap_j2 (f := q) (cdReach (g := F) hf hF hu.value)
  rw [← hu.value] at hF
  have k := (hu.post (hF.fderiv_right le_rfl)).clm_apply hv
  have e : dots 0 q =ᶠ[𝓝 z] fun x => fderiv ℝ F (f 0 x) (dots 0 f x) := by
    filter_upwards [hu.left.continuousAt.eventually (hF.eventually (by decide)),
      (continuousAt_const.prodMk continuousAt_id).eventually (hf.eventually (by decide))] with x h1 h2
    have d := td (h2.differentiableAt (by decide))
    have df := dReach d.differentiableAt.hasDerivAt (h1.differentiableAt (by decide)) rfl
    exact df.deriv
  rw [jet_two_eq (k.congr_left e)] at h
  exact h

/-! ## Probes for actual pages -/

abbrev Scan (θ : Turf) := V 3 × Eye θ

variable (hθ : θ.Valid) [Engine]

def pathProbe (t : ℝ) (a : Eye θ) (z : V 4) : Sample θ :=
  (z, proxy hθ a (z 0 - t))

def probe (t : ℝ) (F : Sample θ → E) (w : Scan θ) : Jet2 E :=
  j2 (fun z => F (pathProbe hθ t w.2 z)) (tx t w.1)

variable [LocatorAPI]
variable {a : Eye θ} {k : ℕ∞ω} {F : Sample θ → E} {x : V 3} {t : ℝ}

omit [LocatorAPI] in
lemma pathProbe_here (t) (a : Eye θ) (x) :
    pathProbe hθ t a (tx t x) = (tx t x, a.view) := by simp [pathProbe]

lemma cd_pathProbe (ha : a.Fine) (t x) :
    ContDiffAt ℝ ∞ (Function.uncurry (pathProbe hθ t)) (a, tx t x) := by
  let c := (a, tx t x)
  have hs : ContDiffAt ℝ ∞ (fun w : Eye θ × V 4 => (w.1, w.2 0 - t)) c :=
    contDiffAt_fst.prodMk ((contDiffAt_pi.mp contDiffAt_snd 0).sub contDiffAt_const)
  have p := cdReach hs (cd_proxy hθ ha) (by simp [c])
  unfold Function.uncurry pathProbe
  simp only [Function.uncurry] at p
  exact contDiffAt_snd.prodMk p

lemma cd_probe (hk : k ≤ ∞) (ha : a.Fine)
    (hF : ContDiffAt ℝ (k + 2) F (tx t x, a.view)) :
    ContDiffAt ℝ k (probe hθ t F) (x, a) := by
  have hk' : k + 2 ≤ ∞ := add_le_add_left hk _ |>.trans le_rfl
  have hg := cdReach ((cd_pathProbe hθ ha t x).of_le hk') hF (pathProbe_here ..)
  have hj := cd_j2_param (f := fun a z => F (pathProbe hθ t a z)) hg
  have hp : ContDiffAt ℝ k (fun w : Scan θ => (w.2, tx t w.1)) (x, a) :=
    contDiffAt_snd.prodMk (contDiffAt_const.tx contDiffAt_fst)
  have h := cdReach hp hj rfl
  exact h

variable {T : Set ℝ} {i v : Input θ}

def render (i : Input θ) (F : Sample θ → E) (z) :=
  F (i.sampleZ z)

def drender (i v : Input θ) (F : Sample θ → E) (z) :=
  fderiv ℝ F (i.sampleZ z) (i.delta v (z 0))

lemma pathProbe_jet (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) (x) :
    EqJet 2 (pathProbe hθ t (study i t)) i.sampleZ (tx t x) := by
  have h : ContDiffAt ℝ 2 (fun z : V 4 => z 0) (tx t x) :=
    (contDiff_apply ℝ ℝ _).contDiffAt
  have p := (proxy_jet hθ hT hi ht).comp_of_eq (EqJet.refl h) (by simp)
  exact EqJet.id.prodMk p

lemma probe_render (hT : Span T) (hi : i.Motion T) (ht : t ∈ T)
    (hF : ContDiffAt ℝ 2 F (i.sampleZ (tx t x))) :
    probe hθ t F (x, study i t) = j2 (render i F) (tx t x) :=
  (jet_two_eq ((pathProbe_jet hθ hT hi ht x).symm.post hF)).symm

omit [Engine] [LocatorAPI] in
lemma dots_pair {g : ℝ → E} (hd : DifferentiableAt ℝ g 0) (z : V 4) :
    deriv (fun t => (z, g t)) 0 = (0, deriv g 0) :=
  ((hasDerivAt_const (0 : ℝ) z).prodMk hd.hasDerivAt).deriv

lemma fd_probe (hT : Span T) (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T)
    (hF : ContDiffAt ℝ 3 F (i.sampleZ (tx t x))) :
    fderiv ℝ (probe hθ t F) (x, study i t) (0, dstudy i v t)
      = j2 (drender i v F) (tx t x) := by
  let a := study i t
  let b := dstudy i v t
  let p (c : ℝ) := a + c • b
  have cp : ContDiff ℝ 3 p := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hp : HasDerivAt p b 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  have p0 : p 0 = a := by simp [p]
  have ha : a.Fine := hi.lens ht
  let f c := pathProbe hθ t (p c)
  have hf : ContDiffAt ℝ 3 (Function.uncurry f) (0, tx t x) := by
    have h : ContDiffAt ℝ 3 (fun z : ℝ × V 4 => (p z.1, z.2)) (0, tx t x) :=
      (cp.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd
    have k := cdReach h ((cd_pathProbe hθ ha t x).of_le (by decide)) (by simp [p0])
    exact k
  have f0 : f 0 = pathProbe hθ t a := congrArg (pathProbe hθ t) p0
  have hu : EqJet 2 (f 0) i.sampleZ (tx t x) := by rw [f0]; exact pathProbe_jet hθ hT hi ht x
  have hx : ContDiffAt ℝ 2 (fun z : V 4 => z 0) (tx t x) :=
    (contDiff_apply ℝ ℝ _).contDiffAt
  have hd : EqJet 2 (dots 0 f) (fun z => i.delta v (z 0)) (tx t x) := by
    have h := (proxy_djet hθ hT hi hv ht hp p0).comp_of_eq (EqJet.refl hx) (by simp)
    refine ((EqJet.const (0 : V 4)).prodMk h).congr_left ?_
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hf.eventually (by decide))] with z hz
    have k := (td (hz.differentiableAt (by decide))).differentiableAt.snd
    unfold f pathProbe at k; dsimp only at k
    simp only [dots, f, pathProbe]
    exact dots_pair k z
  have h := variation_jet hf hu hd hF
  rw [← hu.value, f0, pathProbe_here] at hF
  have g := (cd_probe hθ (k := 1) (by decide) ha hF).differentiableAt one_ne_zero
  have k := (hasDerivAt_const (0 : ℝ) x).prodMk hp
  have d := viaD g k (by simp [p0]) h
  exact d

omit [Engine] [LocatorAPI] in
lemma jadd {F G : V 4 → E} {z} (hf : ContDiffAt ℝ 2 F z) (hg : ContDiffAt ℝ 2 G z) :
    j2 (F + G) z = j2 F z + j2 G z :=
  Prod.ext (Prod.ext rfl (funext fun _ => pd_add (hf.differentiableAt (by decide))
    (hg.differentiableAt (by decide)))) (funext fun i => funext fun j => pds_add (l := [i, j]) hf hg)

omit [Engine] [LocatorAPI] in
lemma jscale (c : ℝ) (F : V 4 → E) (z) :
    j2 (c • F) z = c • j2 F z :=
  Prod.ext (Prod.ext rfl (funext fun _ => pd_const_smul c))
    (funext fun i => funext fun j => pds_const_smul (l := [i, j]) c)

lemma probe_cd₂ (ha : a.Fine) (hF : ContDiffAt ℝ 2 F (tx t x, a.view)) :
    ContDiffAt ℝ 2 (fun z => F (pathProbe hθ t a z)) (tx t x) := by
  have h := cdReach ((cd_pathProbe hθ ha t x).of_le (by decide)) hF (pathProbe_here ..)
  have g := cdReach ((contDiffAt_const (c := a)).prodMk contDiffAt_id) h rfl
  exact g

lemma probe_add {G : Sample θ → E} (ha : a.Fine)
    (hF : ContDiffAt ℝ 2 F (tx t x, a.view)) (hG : ContDiffAt ℝ 2 G (tx t x, a.view)) :
    probe hθ t (F + G) (x, a) = probe hθ t F (x, a) + probe hθ t G (x, a) :=
  jadd (probe_cd₂ hθ ha hF) (probe_cd₂ hθ ha hG)

omit [LocatorAPI] in
lemma probe_smul (F : Sample θ → E) (t c) (w : Scan θ) :
    probe hθ t ((c : ℝ) • F) w = c • probe hθ t F w :=
  jscale c (fun z => F (pathProbe hθ t w.2 z)) _

variable [FlashAPI] {cut P : ℝ} {p : Page}

/-- Payload of a page (observation point and study data may vary). -/
def loadJet (t cut o) (p : Page) :=
  probe hθ t (flash θ cut o p)

lemma cd_loadJet (ha : a.Fine) (t cut o p x) :
    ContDiffAt ℝ ∞ (loadJet hθ t cut o p) (x, a) :=
  cd_probe hθ le_rfl ha (FlashAPI.cd hθ cut o p (tx t x) ha)

lemma load_linear (ha : a.Fine) (t cut o x) :
    IsLinearMap ℝ (fun p => loadJet hθ t cut o p (x, a)) where
  map_add p q := by
    have hp p := (FlashAPI.cd hθ cut o p (tx t x) ha).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by decide)
    rw [loadJet, flash_add, probe_add hθ ha (hp p) (hp q)]
    rfl
  map_smul c p := by rw [loadJet, flash_smul, probe_smul]; rfl

omit [Engine] [FlashAPI] [LocatorAPI] in
lemma local_eye (ha : a.Fine) : ∀ᶠ b in 𝓝 a, b.Fine :=
  ((Lens.cd_view (k := 0)).continuous.continuousAt).eventually ha.eventually

omit [Engine] [FlashAPI] [LocatorAPI] in
lemma lin_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommMonoid Y] [Module ℝ Y]
    (f : Y → X → E) (x : X)
    (h : ∀ᶠ z in 𝓝 x, IsLinearMap ℝ (fun p => f p z))
    (hd : ∀ p, DifferentiableAt ℝ (f p) x) :
    IsLinearMap ℝ (fun p => fderiv ℝ (f p) x) where
  map_add p q := by
    have e : f (p + q) =ᶠ[𝓝 x] f p + f q := h.mono fun _ h => h.map_add p q
    rw [e.fderiv_eq, fderiv_add (hd p) (hd q)]
  map_smul c p := by
    have e : f (c • p) =ᶠ[𝓝 x] c • f p := h.mono fun _ h => h.map_smul c p
    rw [e.fderiv_eq, fderiv_const_smul (hd p)]

lemma dload_linear (ha : a.Fine) (t cut o x) :
    IsLinearMap ℝ (fun p => fderiv ℝ (loadJet hθ t cut o p) (x, a)) :=
  lin_deriv _ _
    ((continuousAt_snd.eventually (local_eye ha)).mono fun z hz =>
      load_linear hθ hz t cut o z.1)
    (fun _ => (cd_loadJet hθ ha t cut o _ x).differentiableAt (by decide))

omit [LocatorAPI] [FlashAPI] in
lemma sampleZ_fine (hi : i.Motion T) (ht : t ∈ T) (x) :
    (i.sampleZ (tx t x)).2.Fine := by
  unfold Input.sampleZ
  simpa using hi.view ht

lemma load_packet (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) (cut o p x) :
    loadJet hθ t cut o p (x, study i t) =
      j2 (i.packet cut o (i.cam o i.center) (Dv θ.L p)) (tx t x) := by
  have hf := FlashAPI.cd hθ cut o p (tx t x) (sampleZ_fine hi ht x)
  rw [loadJet, probe_render hθ hT hi ht (x := x) (hf.of_le (by decide))]
  rfl

lemma dload_render (hT : Span T) (hi : i.Motion T) (hv : i.DMotion v T)
    (ht : t ∈ T) (cut o p x) :
    fderiv ℝ (loadJet hθ t cut o p) (x, study i t) (0, dstudy i v t) =
      j2 (drender i v (flash θ cut o p)) (tx t x) :=
  fd_probe hθ hT hi hv ht ((FlashAPI.cd hθ cut o p _ (sampleZ_fine hi ht x)).of_le (by decide))

/-! ### Singleton playback -/

variable [EmitAPI]

omit [LocatorAPI] [FlashAPI] in
include hθ in
lemma emit_flash_eqv (hP : 0 < P) {R} (hR : 0 < R) (hp : Page.In R p)
    (j : ℤ) {z : V 4} (hz : ‖sp z‖ < 0.6) {w : View θ} (hw : w.Well cut) :
    emit θ cut P (Pi.single j p) =ᶠ[𝓝 (z, w)] flash θ cut (j * P) p := by
  filter_upwards [continuousAt_snd.eventually hw.eventually,
    (continuous_sp.comp continuous_fst).norm.continuousAt.eventually (gt_mem_nhds hz)]
    with ⟨x, v⟩ hv hx
  exact emit_single hθ hP hR hp (le_of_lt hx) hv j

lemma single_jets (hT : Span T) (hi : i.Motion T) (ht : t ∈ T)
    (hw : (i.view t).Well cut) (hP : 0 < P) {R} (hR : 0 < R) (hp : Page.In R p)
    (j : ℤ) (hx : ‖x‖ < 0.6) :
    let L := loadJet hθ t cut (j * P) p
    j2 (i.play cut P (Pi.single j p)).uncurry (tx t x) = L (x, study i t) ∧
    ∀ v, i.DMotion v T →
      j2 (i.dplay v cut P (Pi.single j p) 0).uncurry (tx t x) =
        fderiv ℝ L (x, study i t) (0, dstudy i v t) := by
  dsimp only
  have cv : ContinuousAt (fun z : V 4 => i.view (z 0)) (tx t x) := by
    have h : ContinuousAt i.view (tx t x 0) := by
      simpa using (view_valid hθ hi ht).continuousAt
    exact h.comp (f := fun z : V 4 => z 0) (continuous_apply _).continuousAt
  have ew : ∀ᶠ z in 𝓝 (tx t x), (i.view (z 0)).Well cut :=
    cv.eventually (by dsimp; simpa using hw.eventually)
  have ex : ∀ᶠ z in 𝓝 (tx t x), ‖sp z‖ < 0.6 :=
    continuous_sp.norm.continuousAt.eventually (gt_mem_nhds (by simpa using hx))
  constructor
  · have hf := FlashAPI.cd hθ cut (j * P) p (tx t x) (sampleZ_fine hi ht x)
    rw [loadJet, probe_render hθ hT hi ht (x := x) (hf.of_le (by decide))]
    refine j2_congr ?_
    filter_upwards [ew, ex] with z hw hz
    rw [Ground.uncurry_apply, EmitAPI.play, tx_sp]
    exact emit_single hθ hP hR hp hz.le hw j
  · intro v hv
    rw [dload_render hθ hT hi hv ht]
    refine j2_congr ?_
    filter_upwards [ew, ex] with z hw hz
    rw [Ground.uncurry_apply, EmitAPI.dplay hθ hP _ _ hw, tx_sp,
      map_zero, Pi.zero_apply, add_zero, (emit_flash_eqv hθ hP hR hp j hz hw).fderiv_eq]
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build
