module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Adapter.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Infinitesimal retarded gauge

Linearize the actual (off-shell) gauge operation at a background.
Pointwise this is a smooth coefficient times a first jet.
We pay for the resulting residual using first derivatives of the
background residual, not via the differentiated phase formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open CEFE Action Action.Adapter WGeo Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

/-! ## Moving the point -/

def join (a b : ESU) : ESU := (a.1+b.1, a.2*b.2)
def origin : ESU := (0,1)

lemma join_origin (p) : join origin p = p :=
  Prod.ext (zero_add _) (one_mul _)

variable {n : ℕ} {M : Mfd n}

lemma join_cd {k} {a b : M → ESU} (ha : Cd M ESU k a) (hb : Cd M ESU k b) :
    Cd M ESU k (fun x => join (a x) (b x)) :=
  ((((cd_fst reg_line).cm.comp ha).add ((cd_fst reg_line).cm.comp hb)).cd line).prodMk
    (((cd_snd S3.reg).comp ha).mulS3 ((cd_snd S3.reg).comp hb))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}

lemma E_join (p x : ESU) (hf : CmAt ESU 1 f (join x p)) (i) :
    Ederiv i (fun y => f (join y p)) x = Ederiv i f (join x p) := by
  obtain ⟨t,q⟩ := x
  have h : CmAt ESU 1 (fun y => f (join y p)) (t,q) :=
    hf.comp (p := fun y => join y p) (t,q) (join_cd ESU.reg.id cd_const _)
  change CmAt ESU 1 f (t+p.1,q*p.2) at hf
  cases i using Fin.cases with
  | zero =>
    exact (hasDerivAt_Ederiv h).unique (by
      simpa only [one_smul] using!
        (hasDerivAt_Ederiv hf).scomp t ((hasDerivAt_id' t).add_const p.1))
  | succ i =>
    rw [Ederiv_space h, join, Ederiv_space hf]
    exact Qderiv_mul_const (hf.slice_right S3.reg) i
end

section
variable [Kinematics]

def unbox : ℝ × V 4 →L[ℝ] V 4 :=
  (show IsLinearMap ℝ (Ray.boxCo origin) from
    ⟨Ray.boxCo_add _, Ray.boxCo_smul _⟩).mk'.toContinuousLinearMap

def vel : TAlg →L[ℝ] V 4 :=
  unbox.comp (fderiv ℝ (Ray.incl ∘ step) 0)

section
variable [ChangeAPI]

lemma step_incl : ContDiff ℝ ∞ (Ray.incl ∘ step) :=
  smooth_step_time.prodMk smooth_step_space

lemma step_cd {a : M → TAlg} (ha : Cm M ∞ a) : Cd M ESU ∞ (step ∘ a) :=
  fun _ => ESU.cdAt_iff_cm_incl.mpr (ha.postcomp step_incl _)

lemma via_cd {a : M → TAlg} {b : M → ESU} (ha : Cm M ∞ a) (hb : Cd M ESU ∞ b) :
    Cd M ESU ∞ (fun x => via (a x) (b x)) :=
  join_cd (step_cd ha) hb

variable [Ray.GaugeTheory] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ESU → E}

/-- Tangent of the point change in cylinder frame. -/
lemma via_deriv {p : ESU} (hf : CmAt ESU 1 f p) (s : TAlg) :
    HasDerivAt (fun t : ℝ => f (via (t • s) p)) (∑ i, vel s i • Ederiv i f p) 0 := by
  let a (t : ℝ) := step (t • s)
  have z : a 0 = origin := by dsimp only [a]; rw [zero_smul, step_zero]; rfl
  have hc : Cd line ESU ∞ a := step_cd (reg_line.id.cm.smul cm_const)
  let v : V 4 := fun i => frJac line ESU lineFrame ESU.coframe a 0 i 0
  have core {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ESU → F}
      (hg : CmAt ESU 1 g origin) :
      HasDerivAt (fun t => g (a t)) (∑ i, v i • Ederiv i g origin) 0 := by
    rw [← z] at hg ⊢
    have h : CdAt line ESU 1 a 0 := (hc _).of_le (by decide)
    simp only [v, Ederiv, ← ESU.isDFrame.frD_comp hg h, frD_line]
    exact (((cmAt_iff_contDiffAt line).mp (hg.comp 0 h)).differentiableAt (by decide)).hasDerivAt
  have ev : vel s = v := by
    have d := core (g := Ray.incl) ESU.cm_incl.cmAt
    simp only [Ederiv, ← mderiv_mulVec_fr, Ray.incl_frame] at d
    have r : HasDerivAt (fun t : ℝ => t • s) s 0 :=
      (ContinuousLinearMap.toSpanSingleton ℝ s).hasFDerivAt
    have w := (step_incl.differentiable (by decide) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 r
      (zero_smul ℝ s).symm
    change unbox (fderiv ℝ _ _ _) = _
    rw [w.unique d]
    exact Ray.boxCo_boxFrame _ _
  have h : CmAt ESU 1 f (join origin p) := by rwa [join_origin]
  have d := core (h.comp origin (join_cd ESU.reg.id cd_const _))
  simp only [Function.comp_def, id_eq, E_join p origin h, join_origin] at d
  rw [ev]
  exact d
end

end

/-! ## Gauge jets -/

abbrev Stitch := TAlg × Rly
abbrev Knot := ESU → Stitch
abbrev kσ (x : Knot) (p : ESU) := (x p).1
abbrev kc (x : Knot) (p : ESU) := (x p).2

abbrev Fold := Stitch × Frm Stitch

abbrev Fold.s (j : Fold) := j.1.1
abbrev Fold.c (j : Fold) := j.1.2
def Fold.rt (j : Fold) := birdL (j.c, fun i => (j.2 i).2)
def Fold.ch (j : Fold) : Frm TAlg :=
  (fun i => (j.2 i).1) + fun i => (ESU.A₀ i).br j.s

lemma rt_cd : ContDiff ℝ ∞ Fold.rt :=
  birdL.contDiff.comp ((contDiff_fst.snd).prodMk (contDiff_pi.mpr fun i =>
    (contDiff_pi.mp contDiff_snd i).snd))

lemma ch_cd : ContDiff ℝ ∞ Fold.ch := by poly_fam

variable {x : Knot} {p : ESU} {P : ESU → Phase}

lemma ch_eq (hx : CmAt ESU 1 x p) :
    connDiff₀ (kσ x) p = Fold.ch (jet x p) := by
  have e : Ed (kσ x) p = fun i => (Ed x p i).1 :=
    funext (jet_linear hx (LinearMap.fst ℝ _ _).isLinear)
  rw [connDiff₀,e]
  rfl

lemma highDiff_bird (y p) : highDiff y p = birdL (jet y p) := rfl

lemma rt_eq (hx : CmAt ESU 1 x p) :
    highDiff (kc x) p = Fold.rt (jet x p) := by
  have e : Ed (kc x) p = fun i => (Ed x p i).2 :=
    funext (jet_linear hx (LinearMap.snd ℝ _ _).isLinear)
  rw [highDiff_bird, jet, e]
  rfl

lemma ch_lin : IsLinearMap ℝ Fold.ch := by poly_fam

lemma conn_scale (hx : CmAt ESU 1 x p) (t : ℝ) :
    connDiff₀ (kσ (t • x)) p = t • connDiff₀ (kσ x) p := by
  have h : CmAt ESU 1 (t • x) p := (cmAt_const (y := t)).smul hx
  rw [ch_eq h, ch_eq hx, jet_smul _ hx, ch_lin.map_smul]

attribute [local irreducible] Fold.ch Fold.rt highDiff birdL

abbrev Prior := Tcr × Phase

def prior (P : ESU → Phase) (q : ESU) : Prior := (ESU.I₀ q, P q)
def mouth (z : Prior) : Raw := (z.1, ESU.A₀ + z.2.a, z.2.F)

lemma prior_cm (hP : Cm ESU ∞ P) : Cm ESU ∞ (prior P) :=
  I₀_cm.prodMk hP

lemma mouth_cd : ContDiff ℝ ∞ mouth := by poly_fam

lemma insert_lin (I) : IsLinearMap ℝ (insertJ₁ I) := by poly_fam

lemma toRaw_clean [SplitAPI] (hc : cw P = 0) : toRaw P = mouth ∘ prior P := by
  funext q
  have c : (P q).c = 0 := congrFun hc q
  let u := toRaw P q
  have e : splitConn 0 u = (P q).a :=
    c ▸ splitConn_toRaw P q
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [splitConn, (insert_lin _).map_zero, sub_zero, Adapter.diff, sub_eq_iff_eq_add'] at e
    exact e
  obtain ⟨g⟩ := grading
  have h := splitHigh_toRaw P q
  change splitHigh _ u = highDiff (cw P) q + _ at h
  have s : rShift u.I (splitConn 0 u) 0 = 0 :=
    (g.shift u.I (splitConn 0 u,0)).trans (map_zero _)
  rw [c, hc, highDiff_bird, jet_zero, map_zero, zero_add, splitHigh, s, sub_zero] at h
  exact h

/-! ## A first-order gauge operator -/

section

variable [Kinematics]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def track (d : Frm E) : Fold →L[ℝ] E :=
  let v : Fold →L[ℝ] V 4 := vel.comp ((ContinuousLinearMap.fst ℝ _ _).comp
    (ContinuousLinearMap.fst ℝ _ _))
  ∑ i : Fin 4, ((ContinuousLinearMap.proj i).comp v).smulRight (d i)

lemma track_eq (d : Frm E) (k) : track d k = ∑ i, vel k.s i • d i := by
  unfold track
  dsimp only
  rw [sum_apply]
  rfl

def needler (f : Fold × E → F) (j : E × Frm E) : Fold →L[ℝ] F :=
  (fderiv ℝ f (0, j.1)).comp ((ContinuousLinearMap.id ℝ Fold).prod (track j.2))

variable {f : Fold × E → F}

lemma needler_cd (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (needler f) := by
  rw [contDiff_clm_apply_iff]
  intro k
  change ContDiff ℝ ∞ (fun j : E × Frm E => fderiv ℝ f (0, j.1) (k, track j.2 k))
  simp only [track_eq]
  exact ((hf.fderiv_right le_rfl).comp (contDiff_const.prodMk contDiff_fst)).clm_apply
    (contDiff_const.prodMk (ContDiff.sum fun i _ =>
      contDiff_const.smul (contDiff_pi.mp contDiff_snd i)))

lemma needler_zero (hf : ContDiff ℝ ∞ f) (hz : ∀ k, f (k, 0) = 0) :
    needler f 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro k
  change fderiv ℝ f (0, 0) (k, track 0 k) = 0
  have path : HasDerivAt (fun t : ℝ => t • k) k 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ k).hasFDerivAt
  have h := (hf.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt 0
    (path.prodMk (hasDerivAt_const 0 (0 : E)))
  simp only [Function.comp_def, hz, zero_smul] at h
  simp only [track_eq, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  exact h.unique (hasDerivAt_const _ _)

lemma needle [ChangeAPI] [Ray.GaugeTheory] (hf : ContDiff ℝ ∞ f)
    {y : ESU → E} (hy : CmAt ESU 1 y p) (k : Fold) :
    HasDerivAt (fun t : ℝ => f (t • k, y (via (t • k.s) p)))
      (needler f (jet y p) k) 0 := by
  have path : HasDerivAt (fun t : ℝ => t • k) k 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ k).hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => y (via (t • k.s) p)) (track (jet y p).2 k) 0 := by
    rw [track_eq]
    exact via_deriv hy k.s
  exact (hf.differentiable (by decide) (0, y p)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (path.prodMk h) (by rw [zero_smul, zero_smul, via_zero])
end

attribute [local irreducible] needler

def castSite (z : Fold × Prior) : Phase :=
  resplitAt z.1.c z.1.rt (warp z.1.s z.1.ch (mouth z.2))

def snagSite (z : Fold × Res) : Res :=
  toPhaseError z.1.c (errorWarp z.1.s z.1.ch z.2)

/-- Gauge variation at the background. -/
def stitch (P : ESU → Phase) (x : Knot) (q : ESU) : Phase :=
  needler castSite (jet (prior P) q) (jet x q)

attribute [local irreducible] resplitAt warp errorWarp toPhaseError mouth

lemma cast_cd [ChangeAPI] [SplitAPI] : ContDiff ℝ ∞ castSite :=
  smooth_resplitAt.comp (contDiff_fst.fst.snd.prodMk ((rt_cd.comp contDiff_fst).prodMk
    (smooth_warp.comp (contDiff_fst.fst.fst.prodMk
      ((ch_cd.comp contDiff_fst).prodMk (mouth_cd.comp contDiff_snd))))))

lemma snag_cd [ChangeAPI] [SplitAPI] : ContDiff ℝ ∞ snagSite :=
  smooth_toPhaseError.comp (contDiff_fst.fst.snd.prodMk
    (smooth_errorWarp.comp (contDiff_fst.fst.fst.prodMk
      ((ch_cd.comp contDiff_fst).prodMk contDiff_snd))))

lemma snag_zero [ChangeAPI] [SplitAPI] : needler snagSite 0 = 0 := by
  apply needler_zero snag_cd
  intro k
  change toPhaseError k.c (errorWarp k.s k.ch 0) = _
  rw [(linear_errorWarp ..).map_zero, (linear_toPhaseError _).map_zero]

lemma stitch_cm [ChangeAPI] [SplitAPI] (hP : Cm ESU ∞ P) (hx : Cm ESU ∞ x) :
    Cm ESU ∞ (stitch P x) :=
  fun p => ((jet_cmAt (prior_cm hP p)).postcomp
    (needler_cd cast_cd).contDiffAt).clm_apply (jet_cmAt (hx p))

lemma stitch_zero : stitch P 0 = 0 := by
  funext p; rw [stitch, jet_zero, map_zero]; rfl

lemma stitch_add (hx : Cm ESU ∞ x) {y : Knot} (hy : Cm ESU ∞ y) :
    stitch P (x+y) = stitch P x + stitch P y := by
  funext p
  rw [stitch, jet_add ((hx p).of_le (by decide)) ((hy p).of_le (by decide)), map_add]
  rfl

lemma stitch_sub (hx : Cm ESU ∞ x) {y : Knot} (hy : Cm ESU ∞ y) :
    stitch P (x-y) = stitch P x - stitch P y := by
  funext p
  rw [stitch, jet_sub ((hx p).of_le (by decide)) ((hy p).of_le (by decide)), map_sub]
  rfl

lemma stitch_smul (hx : Cm ESU ∞ x) (t : ℝ) :
    stitch P (t • x) = t • stitch P x := by
  funext p
  rw [stitch, jet_smul _ ((hx p).of_le (by decide)), map_smul]
  rfl

lemma stitch_time (P x) (s : ℝ) :
    stitch (P ∘ ESU.shift s) (x ∘ ESU.shift s) = stitch P x ∘ ESU.shift s := by
  funext p
  rw [stitch, show prior (P ∘ ESU.shift s) = prior P ∘ ESU.shift s from rfl,
      jet_shift s (prior P), jet_shift s x]
  rfl

lemma stitch_germ {y : Knot} (e : x =ᶠ[𝓝 p] y) :
    stitch P x p = stitch P y p := by rw [stitch, jet_germ e, stitch]
end

/-! ## Admissibility -/

structure Hoop (x : Knot) : Prop where
  smooth : Cm ESU ∞ x
  fixes : ∀ p ∈ ESU.half, Fixes p (kσ x p)
  wall : ∀ p, ESU.z p = 0 → kσ x p = 0
  trace : ∀ p, ESU.z p = 0 → traceOne p (kc x p)

lemma Hoop.thick [SplitAPI] (hx : Hoop x) (hp : p ∈ ESU.half) :
    p ∈ closure (interior {q | Fixes q (kσ x q)}) :=
  closure_mono (interior_mono (fun {q} h => hx.fixes q h.2)) (slab_thick p.1 ⟨le_refl p.1,hp⟩)

lemma fixes_lin (p) : IsLinearMap ℝ (fun a : TAlg => a.act (ESU.I₀ p)) := by poly_fam

section
variable [EdgeAPI] {y : Knot}

lemma Hoop.zero : Hoop 0 where
  smooth := cm_const
  fixes _ _ := (fixes_lin _).map_zero
  wall _ _ := rfl
  trace _ _ := EdgeAPI.traceOne_zero _

lemma Hoop.add [SplitAPI] (hx : Hoop x) (hy : Hoop y) : Hoop (x+y) where
  smooth := hx.smooth.add hy.smooth
  fixes p hp := fixes_add (hx.fixes p hp) (hy.fixes p hp)
  wall p hp := by
    change kσ x p + kσ y p = _
    rw [hx.wall p hp, hy.wall p hp, add_zero]
  trace p hp := EdgeAPI.traceOne_add (hx.trace p hp) (hy.trace p hp)

lemma Hoop.sub [SplitAPI] (hx : Hoop x) (hy : Hoop y) : Hoop (x-y) where
  smooth := hx.smooth.sub hy.smooth
  fixes p hp := fixes_sub (hx.fixes p hp) (hy.fixes p hp)
  wall p hp := by
    change kσ x p - kσ y p = _
    rw [hx.wall p hp, hy.wall p hp, sub_self]
  trace p hp := EdgeAPI.traceOne_sub (hx.trace p hp) (hy.trace p hp)

lemma Hoop.weight (hx : Hoop x) {w : ESU → ℝ} (hw : Cm ESU ∞ w) :
    Hoop (fun p => w p • x p) where
  smooth := hw.smul hx.smooth
  fixes p hp := by
    change (w p • kσ x p).act (ESU.I₀ p) = _
    rw [(fixes_lin p).map_smul, hx.fixes p hp, smul_zero]
  wall p hp := by change w p • kσ x p = _; rw [hx.wall p hp, smul_zero]
  trace p hp := EdgeAPI.traceOne_smul _ (hx.trace p hp)

lemma Hoop.smul (hx : Hoop x) (t : ℝ) : Hoop (t • x) :=
  hx.weight (cm_const (y := t))

end

/-! ## Identification with gauge variations -/

variable [Kinematics]

def alter (P : ESU → Phase) (x : Knot) := gauging (kσ x) (kc x) P

attribute [local irreducible] resplitAt warp errorWarp toPhaseError needler

section
variable [SplitAPI]

lemma alter_eq (hx : Cm ESU ∞ x) (hc : cw P = 0) (p) :
    alter P x p = castSite (jet x p, prior P (via (kσ x p) p)) := by
  have h : CmAt ESU 1 x p := (hx p).of_le (by decide)
  rw [alter, gauging, resplit, rt_eq h, changeRaw, ch_eq h, toRaw_clean hc]
  rfl

omit [Kinematics] [SplitAPI] in
lemma knot_cm (hx : Cm ESU ∞ x) (t : ℝ) : Cm ESU ∞ (t • x) :=
  (cm_const (y := t)).smul hx

lemma alter_curve (hx : Cm ESU ∞ x) (hc : cw P = 0) (t : ℝ) (p) :
    alter P (t • x) p = castSite (t • jet x p, prior P (via (t • kσ x p) p)) := by
  rw [alter_eq (knot_cm hx t) hc, jet_smul _ ((hx p).of_le (by decide))]
  rfl

variable [ChangeAPI]

attribute [local irreducible] alter castSite snagSite

lemma alter_joint (hx : Cm ESU ∞ x) (hc : cw P = 0) (hP : Cm ESU ∞ P) :
    Cm (line ×ᵐ ESU) ∞ (fun z => alter P (z.1 • x) z.2) := by
  have j : Cm ESU ∞ (jet x) := fun p => jet_cmAt (hx p)
  have h1 : Cm (line ×ᵐ ESU) ∞ Prod.fst := (cd_fst reg_line).cm
  have h2 : Cd (line ×ᵐ ESU) ESU ∞ Prod.snd := cd_snd ESU.reg
  simp only [alter_curve hx hc]
  exact ((h1.smul (j.comp h2)).prodMk ((prior_cm hP).comp
    (via_cd (h1.smul (hx.fst.comp h2)) h2))).postcomp cast_cd

lemma alter_deriv [Ray.GaugeTheory] (hx : Cm ESU ∞ x) (hc : cw P = 0) (hP : Cm ESU ∞ P)
    (p) : HasDerivAt (fun t : ℝ => alter P (t • x) p) (stitch P x p) 0 := by
  simp only [alter_curve hx hc]
  exact needle cast_cd ((prior_cm hP p).of_le (by decide)) (jet x p)
end

open RM

omit [Kinematics] in
lemma cw_background [Period] (hP : Background P) : cw P = 0 := funext hP.c_zero

section
variable [Period] [SplitAPI] [ChangeAPI]

lemma alter_zero (hP : Background P) : alter P 0 = P :=
  funext fun _ => gauging_id cm_const cm_const hP.smooth (s := univ) (by simp)
    (fun {_} _ => rfl) (fun {q} _ => (hP.c_zero q).symm) (mem_univ _) (hP.good _)

lemma alter_good (hP : Background P) (hx : Hoop x) (hp : p ∈ ESU.half) :
    (alter P x p).Good p :=
  good_gauging hx.smooth.fst (hx.thick hp) (hP.good _) _

lemma alter_edge [EdgeAPI] (hP : Background P) (hx : Hoop x) (hz : ESU.z p = 0) :
    Edge p (alter P x p - P p) :=
  edge_gauging hx.smooth.fst hx.smooth.snd hP.smooth hP.c_zero (fun q _ => hx.wall q)
    (fun q _ => hx.trace q) (fun _ _ _ => by rw [sub_self]; exact EdgeAPI.edge_zero _)
    (hx.thick hz.ge) le_rfl hz (hP.good _)

attribute [local irreducible] Action.residual

lemma snag_here [RawAPI] (hP : Background P) (hx : Hoop x) (hp : p ∈ ESU.half)
    (hs : ‖kσ x p‖ < radius) :
    residual (alter P x) p = snagSite (jet x p, residual P (via (kσ x p) p)) := by
  rw [alter, residual_gauging hx.smooth.fst hx.smooth.snd hP.smooth hs (hx.thick hp),
      hP.c_zero, toRawError_zero_potential, ch_eq ((hx.smooth p).of_le (by decide))]
  rfl

omit [Period] [SplitAPI] in
lemma small_radius (x : Knot) (p : ESU) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖kσ (t • x) p‖ < radius :=
  have h : Continuous (fun t : ℝ => ‖t • kσ x p‖) :=
    (continuous_id.smul continuous_const).norm
  h.continuousAt.eventually_lt continuousAt_const (by simpa using radius_pos)

variable [EdgeAPI] [Ray.GaugeTheory]

attribute [local irreducible] alter snagSite stitch

lemma dawn_stitch [StabilizerAPI] (hP : Background P) (hx : Hoop x)
    (hp : p ∈ ESU.half) : Dawn p (P p) (stitch P x p) := by
  have z : alter P ((0:ℝ) • x) p = P p := by rw [zero_smul, alter_zero hP]
  rw [← z]
  exact dawn_deriv (alter_deriv hx.smooth (cw_background hP) hP.smooth p)
    (by rw [z, hP.c_zero]) (.of_forall fun t => alter_good hP (hx.smul t) hp)
    (.of_forall fun t => by rw [z]; exact alter_edge hP (hx.smul t))

lemma stitch_fault [RawAPI] (hP : Background P) (hx : Hoop x) (hp : p ∈ ESU.half) :
    fault P (stitch P x) p = needler snagSite (jet (residual P) p) (jet x p) := by
  have c := cw_background hP
  have r := (residual_cm hP.smooth p)
  have h := fault_deriv (t := 0) (p := p) (f := fun t => alter P (t • x))
    (alter_joint hx.smooth c hP.smooth _) (P := P) (by rw [zero_smul, alter_zero hP])
    (.of_forall (alter_deriv hx.smooth c hP.smooth))
  refine h.unique ((needle snag_cd (r.of_le (by decide)) (jet x p)).congr_of_eventuallyEq ?_)
  filter_upwards [small_radius x p] with t ht
  rw [snag_here hP (hx.smul t) hp ht, jet_smul _ ((hx.smooth p).of_le (by decide))]
  rfl

end

/-! ## Empty gauge -/

attribute [local irreducible] stitch

lemma stitch_c [SplitAPI] [ChangeAPI] [Ray.GaugeTheory] (hc : cw P = 0)
    (hP : Cm ESU ∞ P) (hx : Cm ESU ∞ x) :
    cw (stitch P x) = kc x := by
  funext p
  have h : HasDerivAt (fun t => (alter P (t • x) p).c) _ (0:ℝ) :=
    (alter_deriv hx hc hP p).snd.snd.fst
  have d : HasDerivAt (fun t : ℝ => t • kc x p) (kc x p) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ _).hasFDerivAt
  simp only [alter, gauging_c] at h
  exact h.unique d

lemma diff_warp_empty (s v) : diffWarp s v 0 = fun i => tilt s (v i) := by
  have g (h) : IsLinearMap ℝ (gaugeA h 0) := by
    unfold gaugeA; simp only [sub_zero]; poly_fam
  have l (m) : IsLinearMap ℝ (fun a : Frm TAlg => pull₁ m a) := by poly_fam
  funext i
  rw [diffWarp, (l _).map_zero, Pi.zero_apply, (g _).map_zero, add_zero]

lemma warp_r_zero (s v) (u : Raw) (h : u.r = 0) : (warp s v u).r = 0 := by
  have g (h m) : IsLinearMap ℝ (fun y => map₂ (gaugeR h) (pull₂ m y)) := by
    unfold gaugeR lorAd
    poly_fam
  unfold warp
  change map₂ _ (pull₂ _ _) = _
  rw [h]
  exact (g _ _).map_zero

section
variable [SplitAPI] [ChangeAPI]

lemma alter_empty_a (hp : Fixes p (kσ x p)) :
    aw (alter 0 x) p =
      (fun i => tilt (kσ x p) (connDiff₀ (kσ x) p i)) -
      insertJ₁ (ESU.I₀ p) (kc x p) := by
  have e (q) : Adapter.diff (toRaw 0 q) = 0 := by
    rw [toRaw_clean rfl]
    change ESU.A₀ + 0 - ESU.A₀ = _
    rw [add_zero, sub_self]
  rw [aw, alter, gauging_a, splitConn, changeRaw_I hp, changeRaw, diff_warp,
      e, diff_warp_empty]

lemma alter_empty_f (hp : Fixes p (kσ x p)) :
    fw (alter 0 x) p = -rShift (ESU.I₀ p) (aw (alter 0 x) p) (kc x p) -
      highDiff (kc x) p := by
  have e : (changeRaw (kσ x) (toRaw 0) p).r = 0 := by
    rw [changeRaw, toRaw_clean rfl]
    exact warp_r_zero _ _ _ rfl
  have k := gauging_high (kσ x) (kc x) 0 p
  simp only [gauging_c] at k
  rw [eq_sub_iff_add_eq', aw, fw, alter, k, splitHigh, changeRaw_I hp,
      gauging_a, e, zero_sub]

variable [EdgeAPI]

def lilt (s : TAlg) (a : Frm TAlg) : Frm TAlg := fun i => tilt s (a i)

lemma empty_scale_a (hx : Hoop x) (hp : p ∈ ESU.half) (t : ℝ) :
    aw (alter 0 (t • x)) p =
      t • (lilt (t • kσ x p) (connDiff₀ (kσ x) p) -
        insertJ₁ (ESU.I₀ p) (kc x p)) := by
  rw [alter_empty_a ((hx.smul t).fixes p hp), conn_scale ((hx.smooth p).of_le (by decide)),
      show kc (t • x) p = t • kc x p from rfl, (insert_lin _).map_smul, smul_sub]
  congr 1
  exact funext fun i => (tilt _).map_smul t _

variable [Ray.GaugeTheory]

lemma stitch_empty_a (hx : Hoop x) (hp : p ∈ ESU.half) :
    aw (stitch 0 x) p = connDiff₀ (kσ x) p - insertJ₁ (ESU.I₀ p) (kc x p) := by
  let a := connDiff₀ (kσ x) p
  let b := insertJ₁ (ESU.I₀ p) (kc x p)
  have h : HasDerivAt (fun t => aw (alter 0 (t • x)) p) (aw (stitch 0 x) p) (0:ℝ) :=
    (alter_deriv hx.smooth rfl cm_const p).fst
  have d : ContDiff ℝ ∞ (fun t : ℝ => lilt (t • kσ x p) a - b) :=
    (contDiff_pi.mpr fun i => smooth_tilt.comp
      ((contDiff_id.smul contDiff_const).prodMk (contDiff_const (c := a i)))).sub contDiff_const
  have w := (hasDerivAt_id' (0 : ℝ)).smul (d.differentiable (by decide) 0).hasDerivAt
  rw [one_smul, zero_smul, zero_smul, show lilt 0 a = a from funext fun i => tilt_zero (a i)] at w
  simp only [empty_scale_a hx hp] at h
  simpa only [add_zero, zero_add] using h.unique w

end

omit [Kinematics] in
lemma rShift_zero_deriv [SplitAPI] (I)
    {a : ℝ → Frm TAlg} {a'} (ha : HasDerivAt a a' 0) (ha0 : a 0 = 0) (c : Rly) :
    HasDerivAt (fun t => rShift I (a t) (t • c)) 0 0 := by
  obtain ⟨g⟩ := grading
  have d : HasDerivAt (fun t : ℝ => t • c) c 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ c).hasFDerivAt
  have b := d.prodMk (hasDerivAt_const 0 (0 : Two LorAlg))
  have j := ha.prodMk b
  have h := (g.B₀ I).hasFDerivAt.comp_hasDerivAt _ j
  have w := h.clm_apply b
  simp only [Function.comp_apply, ha0, zero_smul, show (0,0) = (0 : HighPair) from rfl,
    show (0,0) = (0 : Reduced) from rfl,
    map_zero, zero_apply, add_zero] at w
  exact w.congr_of_eventuallyEq (.of_forall fun t => g.shift I (a t,t • c,0))

attribute [local irreducible] alter

lemma stitch_empty_high [Ray.GaugeTheory] [SplitAPI] [ChangeAPI] [EdgeAPI]
    (hx : Hoop x) (hp : p ∈ ESU.half) : high (stitch 0 x) p = 0 := by
  let c := kc x
  let f (t : ℝ) := alter 0 (t • x)
  have d := alter_deriv (P := 0) hx.smooth rfl cm_const p
  have a : HasDerivAt (fun t => aw (f t) p) (aw (stitch 0 x) p) 0 := d.fst
  have az : aw (f 0) p = 0 := by unfold f; rw [empty_scale_a hx hp, zero_smul]
  have r := rShift_zero_deriv (ESU.I₀ p) a az (c p)
  have b : HasDerivAt (fun t : ℝ => t • highDiff c p) (highDiff c p) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ _).hasFDerivAt
  have j : HasDerivAt (fun t => fw (f t) p) (fw (stitch 0 x) p) 0 := d.snd.snd.snd
  change highDiff (cw (stitch 0 x)) p + fw (stitch 0 x) p = _
  rw [stitch_c (P := 0) rfl cm_const hx.smooth, add_eq_zero_iff_neg_eq]
  have k := r.neg.sub b
  rw [neg_zero, zero_sub] at k
  refine (j.unique (k.congr_of_eventuallyEq (.of_forall fun t => ?_))).symm
  have h : CmAt ESU 1 c p := ((hx.smooth p).of_le (by decide)).snd
  dsimp only [f]
  rw [alter_empty_f ((hx.smul t).fixes p hp), show kc (t • x) = t • c from rfl,
      highDiff_bird, jet_smul _ h, map_smul, ← highDiff_bird]
  rfl

/-! ## Metric variation -/

def walk (x : Knot) (t : ℝ) := moved (kσ (t • x))

section
variable [ChangeAPI]

lemma walk_cd (hx : Cm ESU ∞ x) : Cd (line ×ᵐ ESU) ESU ∞ (Function.uncurry (walk x)) :=
  via_cd ((cd_fst reg_line).cm.smul (hx.fst.comp (cd_snd ESU.reg))) (cd_snd ESU.reg)

lemma walk_zero (x : Knot) : walk x 0 = id := by
  funext p
  rw [walk, zero_smul]
  exact via_zero p

lemma walk_vel [Ray.GaugeTheory] (x : Knot) (p : ESU) :
    Ray.boxCo p (deriv (fun t => Ray.incl (walk x t p)) 0) = vel (kσ x p) := by
  have d := via_deriv (f := Ray.incl) (p := p) ESU.cm_incl.cmAt (kσ x p)
  change HasDerivAt (fun t => Ray.incl (walk x t p)) _ _ at d
  rw [d.deriv]
  simp only [Ederiv, ← mderiv_mulVec_fr, Ray.incl_frame, Ray.boxCo_boxFrame]

lemma walk_jac [Ray.GaugeTheory] (hx : Cm ESU ∞ x) (p : ESU) :
    ∀ᶠ t in 𝓝 0, Ray.frameJac (walk x t) p =
      jacWarp (kσ (t • x) p) (connDiff₀ (kσ (t • x)) p) := by
  filter_upwards [small_radius x p] with t ht
  have h : CmAt ESU 1 (kσ (t • x)) p := (knot_cm hx t).fst.cmAt.of_le (by decide)
  rw [walk, Ray.frameJac_eq (cdAt_moved (by decide) h), jac_moved h ht]

end

omit [Kinematics] in
lemma metric_deriv [PairingAPI] {f : ℝ → Phase} {u}
    (h : HasDerivAt f u 0) :
    HasDerivAt (fun t => (f t).metric) (solderVar (f 0).solder (legPart u.a)) 0 := by
  have e : HasDerivAt (fun t => (f t).solder) (legPart u.a) 0 := by
    simp only [PairingAPI.solder_eq]
    exact (PairingAPI.legPart_lin.mk'.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      h.fst).const_add _
  have b : IsBilinearMap ℝ (fun d e : Mat 4 4 => dᵀ * ESU.eta * e) := by poly_fam
  let L := (LinearMap.toContinuousLinearMap.toLinearMap.comp b.toLinearMap).toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt 0 e).clm_apply e

lemma stitch_metric [Ray.GaugeTheory] [RawAPI] [SplitAPI] [ChangeAPI] [PairingAPI] [Period]
    (hP : Background P) (hx : Cm ESU ∞ x)
    {g : ESU → Mat 4 4} (hg : g =ᶠ[𝓝 p] (fun q => (P q).metric)) :
    ∃ a : ℝ, solderVar (P p).solder (legPart (aw (stitch P x) p)) =
      deriv (fun t => pull (g (walk x t p)) (Ray.frameJac (walk x t) p)) 0 + a • g p := by
  let w (t : ℝ) := (Cartan.factor (rotor (kσ (t • x) p)) ^ 2)⁻¹
  have hw (t : ℝ) : Cartan.factor (rotor (kσ (t • x) p)) ^ 2 ≠ 0 :=
    (sq_pos_of_pos (factor_pos _)).ne'
  have d : ContDiff ℝ ∞ w :=
    ((smooth_factor.comp (contDiff_id.smul (contDiff_const (c := kσ x p)))).pow 2).inv hw
  have wz : w 0 = 1 := by
    change (Cartan.factor (rotor ((0:ℝ) • kσ x p)) ^ 2)⁻¹ = _
    rw [zero_smul, rotor_zero, Cartan.factor_one, one_pow, inv_one]
  have hwk : Tendsto (fun t => walk x t p) (𝓝 0) (𝓝 p) := by
    have m := (walk_cd hx (0,p)).continuousAt.tendsto.comp
      (tendsto_id.prodMk_nhds tendsto_const_nhds)
    simpa only [Function.uncurry_apply_pair, walk_zero, id_eq] using! m
  have eqn :
      (fun t => pull (g (walk x t p)) (Ray.frameJac (walk x t) p)) =ᶠ[𝓝 0]
        (fun t => w t • (alter P (t • x) p).metric) := by
    filter_upwards [hwk.eventually hg, walk_jac hx p] with t ht he
    unfold w
    rw [ht, he, alter, metric_gauging, inv_smul_smul₀ (hw t)]
    rfl
  have h := metric_deriv (alter_deriv hx (cw_background hP) hP.smooth p)
  have k := ((d.differentiable (by decide) 0).hasDerivAt.smul h).congr_of_eventuallyEq eqn
  rw [wz, one_smul, zero_smul, alter_zero hP] at k
  refine ⟨-deriv w 0, ?_⟩
  rw [k.deriv, hg.eq_of_nhds, neg_smul, add_neg_cancel_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Jac
