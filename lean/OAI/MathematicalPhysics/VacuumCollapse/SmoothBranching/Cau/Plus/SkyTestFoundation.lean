module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Sky
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Recognizing the last cut: basics

Shared setup for the comparison and test arguments (CLK W4d,e). Includes a
continuation principle and calculations with momenta; we work directly with
the physical affine parameter.

Also proves a local leading-symbol type observation: to show a Jacobian matrix
has a limit, one can probe against a family of light vector fields near one
nonzero light direction. These directions span, as one expects by strict
convexity; here we probe symmetrically at ± small perturbations, returned to
the cone by a timelike correction. Adding and subtracting gives convergence on
all columns (`matrix_limit`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Asymptotics
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {N X : Mfd 4}

namespace Light

variable {g : Lor N} {h : Lor X} {p : Tangent N} {U : Set N} {t : ℝ}

lemma causal (hp : Light g p) : g.causal p.base p.vec := hp.1
lemma null (hp : Light g p) : bil (g.mat p.base) p.vec p.vec = 0 := hp.2.1
lemma ne (hp : Light g p) : p.vec ≠ 0 := hp.2.2

lemma flow [Lor.GeoAPI] (hp : Light g p) (hg : g.Regular 2 U) (ht : g.Lives U p t) :
    Light g (g.flow U p t) :=
  ⟨ht.isCausal hg hp.1, (ht.normSq_flow hg).trans hp.2.1, ht.flow_vec_ne_zero hg hp.ne⟩

lemma map (hp : Light g p) {k : ℕ∞ω} {W : Set X} {f : N → X}
    (hf : g.LocalIso h k U W f) (hb : p.base ∈ U) :
    Light h (tangentMap N X f p) :=
  ⟨(hf.causal_iff hb).mpr hp.causal, (hf.bil hb ..).trans hp.null,
    mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (hf.det _ hb)) hp.ne⟩

lemma inChart (hp : Light g p) {e : OpenPartialHomeomorph N (V 4)} (he : IsChart N 1 e)
    (hb : p.base ∈ e.source) :
    Light (g.inChart e) ⟨e p.base, Tangent.coord N e p⟩ :=
  hp.map (g.isoEmb_chart₁ he).toLocalIso hb

lemma smul (hp : Light g p) (ht : 0 < t) : Light g (t • p) := by
  refine ⟨hp.causal.smul ht.le, ?_, smul_ne_zero ht.ne' hp.ne⟩
  rw [Lor.normSq, Tangent.smul_vec, Tangent.smul_base, bil_smul_left, bil_smul_right,
    hp.null, mul_zero, mul_zero]

end Light

namespace Collar
open scoped RealArith

/-! ## Chart conventions -/

abbrev CoordChart (X : Mfd 4) := OpenPartialHomeomorph X (V 4)

/-- Tangent coordinates. -/
abbrev vel (e : CoordChart X) := Tangent.coord X e
/-- Base coordinates. -/
abbrev loc (e : CoordChart X) (p : Tangent X) := e p.base

variable {c : Collar X} {e : CoordChart X} {p q : Tangent X} {x : X}
  {s t : ℝ} {ι : Type*} {l : Filter ι}

lemma Extensions.Filter.Tendsto.skyBase {P : ι → Tangent X}
    (h : Tendsto P l (𝓝 p)) : Tendsto (fun i => (P i).base) l (𝓝 p.base) :=
  Tangent.continuous_base.continuousAt.tendsto.comp h

lemma continuousAt_loc (hx : p.base ∈ e.source) :
    ContinuousAt (loc e) p :=
  (e.continuousAt hx).comp Tangent.continuous_base.continuousAt

lemma continuousAt_vel (he : IsChart X 1 e) (hx : p.base ∈ e.source) :
    ContinuousAt (vel e) p :=
  ((Tangent.tendsto_iff_chart he hx).mp tendsto_id).2

lemma ext_vel (he : IsChart X 1 e) (hx : p.base ∈ e.source)
    (hb : p.base = q.base) (hv : vel e p = vel e q) : p = q := by
  refine Tangent.ext hb (mulVec_injective_iff_det_ne.mpr (he.det_jac_ne hx) ?_)
  rwa [vel, Tangent.coord, Tangent.coord, ← hb] at hv

lemma ne_vel (he : IsChart X 1 e) (hx : p.base ∈ e.source)
    (hp : p.vec ≠ 0) : vel e p ≠ 0 :=
  mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (he.det_jac_ne hx)) hp

/-- Attach chart velocity at a point. -/
def attach (e : CoordChart X) (x : X) (u : V 4) : Tangent X :=
  ⟨x, (jac X (flat 4) e x)⁻¹ *ᵥ u⟩

lemma vel_attach (he : IsChart X 1 e) (hx : x ∈ e.source) (u : V 4) :
    vel e (attach e x u) = u :=
  mulVec_inv_mulVec₀ (he.det_jac_ne hx) _

lemma tendsto_attach (he : IsChart X 1 e) (hx : p.base ∈ e.source)
    {y : ι → X} {u : ι → V 4} (hy : Tendsto y l (𝓝 p.base)) (hu : Tendsto u l (𝓝 (vel e p))) :
    Tendsto (fun i => attach e (y i) (u i)) l (𝓝 p) := by
  refine (Tangent.tendsto_iff_chart he hx).mpr ⟨hy, hu.congr' ?_⟩
  filter_upwards [hy (e.open_source.mem_nhds hx)] with i hi
  exact (vel_attach he hi _).symm

/-! ## Geometry of collars -/

/-- Boundary. -/
abbrev face (c : Collar X) := c.D \ c.P

def sky (c : Collar X) := {p : Tangent X | p.base ∈ c.D ∧ Light c.h p}
def rays (c : Collar X) := {p : Tangent X | p.base ∈ c.P ∧ Light c.g p}

/-- Conformal metric in chart. -/
abbrev H (c : Collar X) (e : CoordChart X) : V 4 → Mat 4 4 := (c.h.inChart e).mat

/-- Physical metric in chart. -/
abbrev G (c : Collar X) (e : CoordChart X) : V 4 → Mat 4 4 := (c.g.inChart e).mat

/-- Height. -/
abbrev y (c : Collar X) (p : Tangent X) := c.Ω p.base
def dy (c : Collar X) (p : Tangent X) := jac X line c.Ω p.base 0 ⬝ᵥ p.vec

/-- Transverse terminal data. -/
structure Target (c : Collar X) (q : Tangent X) : Prop where
  face : q.base ∈ c.face
  light : Light c.h q
  neg : c.dy q < 0

lemma Target.mem (hq : c.Target q) : q ∈ c.sky := ⟨hq.face.1, hq.light⟩

lemma Chart.zero (he : c.Chart x e) (hx : x ∈ c.face) : e x 0 = 0 := by
  have ⟨h1, h2⟩ := he.side.self_of_nhds
  exact le_antisymm (not_lt.mp (h2.not.mp hx.2)) (h1.mp hx.1)

lemma Chart.one (he : c.Chart x e) : IsChart X 1 e := he.chart.of_le (by decide)

lemma cases_mem (hx : x ∈ c.D) : x ∈ c.P ∨ x ∈ c.face :=
  (em _).imp_right (fun h' => ⟨hx, h'⟩)

open Collar.Extensions

namespace Good

variable (h : c.Good)
include h

lemma cont (hx : x ∈ c.D) : ContinuousAt c.Ω x := (h.cd x hx).continuousAt

lemma cont_y (hp : p.base ∈ c.D) : ContinuousAt c.y p :=
  (h.cont hp).comp Tangent.continuous_base.continuousAt

lemma zero (hx : x ∈ c.face) : c.Ω x = 0 := by
  obtain ⟨_, he⟩ := h.chart _ hx
  obtain ⟨_, _, _, hf⟩ := he.ratio
  rw [hf.self_of_nhds, he.zero hx, zero_mul]

lemma Ω_pos (hx : x ∈ c.P) : 0 < c.Ω x := h.pos x hx
lemma y_pos (hp : p.base ∈ c.P) : 0 < c.y p := h.pos _ hp

lemma mem_pos (hx : x ∈ c.D) (hp : 0 < c.Ω x) : x ∈ c.P :=
  (cases_mem hx).resolve_right (fun hb => hp.ne' (h.zero hb))

lemma face_zero (hx : x ∈ c.D) (hy : c.Ω x = 0) : x ∈ c.face :=
  ⟨hx, fun hp => (h.Ω_pos hp).ne' hy⟩

lemma nonneg (hx : x ∈ c.D) : 0 ≤ c.Ω x :=
  (cases_mem hx).elim (fun hp => (h.Ω_pos hp).le) (fun hb => (h.zero hb).ge)

lemma closed_near (hx : x ∈ c.D) : ∀ᶠ z in 𝓝 x, z ∈ closure c.D → z ∈ c.D := by
  rcases cases_mem hx with hp|hb
  · exact (h.regular.isOpen.eventually_mem hp).mono (fun _ hz _ => h.subset hz)
  obtain ⟨e, he⟩ := h.chart _ hb
  filter_upwards [e.open_source.eventually_mem he.source, he.side.eventually_nhds] with z hz he hzD
  apply he.self_of_nhds.1.mpr
  have : (𝓝[c.D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzD
  apply ge_of_tendsto ((tendsto_pi_nhds.mp (e.continuousAt hz) 0).mono_left (nhdsWithin_le_nhds (s := c.D)))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with _ he hd
  exact he.1.mp hd

lemma chart_good (he : IsChart X 1 e) (hx : x ∈ c.D) (hx' : x ∈ e.source) :
    ((c.h.inChart e).cone (e x)).Good :=
  Lor.inChart_good he hx' (h.continuous.good _ hx)

lemma tendsto_cone (he : IsChart X 1 e) (hx : x ∈ c.D) (hx' : x ∈ e.source)
    {z : ι → X} (hz : Tendsto z l (𝓝 x)) (hm : ∀ᶠ i in l, z i ∈ c.D) :
    Tendsto (fun i => (c.h.inChart e).cone (e (z i))) l (𝓝 ((c.h.inChart e).cone (e x))) :=
  (Lor.coneLimit_flat.mp ((h.continuous.coneLimit hx hz hm).inChart he hx')).2.2

lemma tendsto_H (he : IsChart X 1 e) (hx : x ∈ c.D) (hx' : x ∈ e.source)
    {z : ι → X} (hz : Tendsto z l (𝓝 x)) (hm : ∀ᶠ i in l, z i ∈ c.D) :
    Tendsto (fun i => c.H e (e (z i))) l (𝓝 (c.H e (e x))) :=
  Cone.continuous_g.continuousAt.tendsto.comp (h.tendsto_cone he hx hx' hz hm)

lemma sky_closed_near (hp : p ∈ c.sky) :
    ∀ᶠ q in 𝓝 p, q ∈ closure c.sky → q ∈ c.sky := by
  have he := X.isChart p.base
  have hb := X.mem p.base
  filter_upwards [Tangent.continuous_base.continuousAt.tendsto.eventually (h.closed_near hp.1),
    (continuousAt_vel he hb).eventually_ne (ne_vel he hb hp.2.ne)] with q hD hne hq
  have hm : q.base ∈ c.D := hD (MapsTo.closure (s := c.sky) (fun _ hp => hp.1)
    Tangent.continuous_base hq)
  have : (𝓝[c.sky] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq
  have ev : ∀ᶠ z in 𝓝[c.sky] q, z ∈ c.sky := self_mem_nhdsWithin
  have t : Tendsto (fun z => (⟨z.base, z.vec⟩ : Tangent X)) (𝓝[c.sky] q) (𝓝 ⟨q.base, q.vec⟩) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl := h.continuous.coneLimit hm t.skyBase (ev.mono (fun _ hz => hz.1))
  refine ⟨hm, hl.causal_of_frequently t (ev.frequently.mono fun _ hz => hz.2.causal), ?_, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hl.tendsto_bil t t) tendsto_const_nhds
      (ev.mono fun _ hz => hz.2.null)
  · exact fun hz => hne (by rw [vel, Tangent.coord, hz, Matrix.mulVec_zero])

lemma locCompact : LocallyCompactSpace (Tangent X) :=
  @instLocallyCompactSpaceCarrier _ (X.TM h.regular.reg₂)

end Good

lemma compact_near {A : Type*} [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A]
    {S U : Set A} {x : A} (hs : ∀ᶠ y in 𝓝 x, y ∈ closure S → y ∈ S) (hU : U ∈ 𝓝[S] x) :
    ∃ K ∈ 𝓝[S] x, IsCompact K ∧ K ⊆ S ∧ K ⊆ U := by
  obtain ⟨K, ⟨hK, hc⟩, hm⟩ := (compact_basis_nhds x).mem_iff.mp
    (hs.and (mem_nhdsWithin_iff_eventually.mp hU))
  refine ⟨K ∩ closure S, ?_, hc.inter_right isClosed_closure,
    fun _ hy => (hm hy.1).1 hy.2, fun _ hy => (hm hy.1).2 ((hm hy.1).1 hy.2)⟩
  exact inter_mem (mem_nhdsWithin_of_mem_nhds hK) (mem_of_superset self_mem_nhdsWithin subset_closure)

namespace Good

variable (h : c.Good)
include h

lemma H_Lorentz (he : IsChart X 1 e) (hx : x ∈ c.D) (hx' : x ∈ e.source) :
    Lorentz (c.H e (e x)) :=
  (h.chart_good he hx hx').toLorentz

lemma light_iff (hp : p.base ∈ c.P) : Light c.h p ↔ Light c.g p := by
  have hne := pow_ne_zero 2 (h.Ω_pos hp).ne'
  rw [Light, Light, Lor.normSq, Lor.normSq, Lor.IsCausal, Lor.IsCausal,
    h.conformal _ hp, h.same.causal, smul_bil, mul_eq_zero, or_iff_right hne]

lemma rays_sky : c.rays ⊆ c.sky :=
  fun _ hp => ⟨h.subset hp.1, (h.light_iff hp.1).mpr hp.2⟩

lemma bil_normal (hp : p.base ∈ c.D) :
    bil (c.h.mat p.base) (c.normal p.base) p.vec = c.dy p :=
  bil_raise_left (h.continuous.good _ hp).isSymm (h.continuous.good _ hp).det_ne ..

end Good

/-! ## Physical geodesics and lifted flow -/

abbrev live (c : Collar X) := c.g.Lives c.P
abbrev go (c : Collar X) := c.g.flow c.P

def lower (c : Collar X) (p : Tangent X) := c.y p ^ 2 • p
def raise (c : Collar X) (p : Tangent X) := (c.y p ^ 2)⁻¹ • p

/-- Conformal tangent along physical flow. -/
abbrev lift (c : Collar X) (p : Tangent X) (t : ℝ) := c.raise (c.go p t)

namespace Good
variable (h : c.Good)
include h

lemma raise_lower (hp : p.base ∈ c.P) : c.raise (c.lower p) = p :=
  inv_smul_smul₀ (pow_ne_zero 2 (h.Ω_pos hp).ne') _

lemma lower_raise (hp : p.base ∈ c.P) : c.lower (c.raise p) = p :=
  smul_inv_smul₀ (pow_ne_zero 2 (h.Ω_pos hp).ne') _

lemma lower_lift (ht : c.live p t) : c.lower (c.lift p t) = c.go p t :=
  h.lower_raise ht.pos_mem

lemma vel_go (e : CoordChart X) (ht : c.live p t) :
    vel e (c.go p t) = c.y (c.lift p t)^2 • vel e (c.lift p t) :=
  (congrArg (vel e) (h.lower_lift ht).symm).trans (Tangent.coord_smul ..)

lemma lift_lower (hp : p.base ∈ c.P) : c.lift (c.lower p) 0 = p := by
  rw [lift, go, Lor.flow_zero, h.raise_lower hp]

lemma lower_mem (hp : p ∈ c.rays) : c.lower p ∈ c.rays :=
  ⟨hp.1, hp.2.smul (pow_pos (h.y_pos hp.1) _)⟩

lemma raise_mem (hp : p ∈ c.rays) : c.raise p ∈ c.rays :=
  ⟨hp.1, hp.2.smul (inv_pos.mpr (pow_pos (h.y_pos hp.1) _))⟩

lemma cont_lower (hp : p.base ∈ c.D) : ContinuousAt c.lower p :=
  ((h.cont_y hp).pow 2).smul continuousAt_id

lemma cont_raise (hp : p.base ∈ c.P) : ContinuousAt c.raise p :=
  (((h.cont_y (h.subset hp)).pow 2).inv₀ (pow_pos (h.y_pos hp) _).ne').smul continuousAt_id

variable [Lor.GeoAPI]

lemma go_mem (hp : p ∈ c.rays) (ht : c.live p t) : c.go p t ∈ c.rays :=
  ⟨ht.pos_mem, hp.2.flow h.regular ht⟩

lemma lift_mem (hp : p ∈ c.rays) (ht : c.live p t) : c.lift p t ∈ c.rays :=
  h.raise_mem (h.go_mem hp ht)

lemma live_zero (hp : p ∈ c.rays) : c.live p 0 := h.regular.lives_zero hp.1

lemma tendsto_go {P : ι → Tangent X} {T : ι → ℝ} (ht : c.live p t)
    (hP : Tendsto P l (𝓝 p)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => c.go (P i) (T i)) l (𝓝 (c.go p t)) := by
  have r := (ht.continuousAt_flow h.regular).tendsto.comp (hP.prodMk_nhds hT)
  exact r

lemma tendsto_lift {P : ι → Tangent X} {T : ι → ℝ} (ht : c.live p t)
    (hP : Tendsto P l (𝓝 p)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => c.lift (P i) (T i)) l (𝓝 (c.lift p t)) :=
  (h.cont_raise ht.pos_mem).tendsto.comp (h.tendsto_go ht hP hT)

lemma lift_sub (hs : c.live p s) (ht : c.live p t) :
    c.lift (c.go p s) (t - s) = c.lift p t :=
  congrArg c.raise (hs.flow_sub h.regular ht)

lemma lift_add (hs : c.live p s) (ht : c.live (c.go p s) t) :
    c.lift p (s + t) = c.lift (c.go p s) t :=
  congrArg c.raise (hs.flow_add h.regular ht)

end Good

/-! ## Height and derivatives -/

abbrev height (c : Collar X) (e : CoordChart X) := c.Ω ∘ e.symm

lemma height_eq (hx : x ∈ e.source) : c.height e (e x) = c.Ω x :=
  congrArg c.Ω (e.left_inv hx)

lemma dy_smul (t : ℝ) : c.dy (t • p) = t * c.dy p := by
  rw [dy, Tangent.smul_base, Tangent.smul_vec, dotProduct_smul, smul_eq_mul, dy]

namespace Good
variable (h : c.Good)
include h

lemma hderiv {z : ℝ → X} {v : V 4} (hz : z t ∈ c.D) (hv : HasVelAt X z v t) :
    HasDerivAt (fun s => c.Ω (z s)) (c.dy ⟨z t, v⟩) t :=
  hasVelAt_line_iff.mp (((h.cd _ hz).hasJacAt (by decide)).comp_hasVelAt t hv)

lemma height_cd (he : IsChart X 1 e) (hx : x ∈ c.D) (hx' : x ∈ e.source) :
    ContDiffAt ℝ 1 (c.height e) (e x) :=
  (cdAt_iff_contDiffAt (flat 4) line).mp
    ((cdAt_iff_source he hx').mp ((h.cd _ hx).of_le (by decide)))

lemma dy_eq (he : IsChart X 1 e) (hp : p.base ∈ c.D) (hb : p.base ∈ e.source) :
    c.dy p = fderiv ℝ (c.height e) (loc e p) (vel e p) := by
  rcases p with ⟨x, v⟩
  obtain ⟨z, rfl, hz⟩ := exists_hasVelAt 0 x v
  have hd := ((h.height_cd he hp hb).differentiableAt one_ne_zero).hasFDerivAt
  apply (h.hderiv hp hz).unique
  refine (hd.comp_hasDerivAt 0 (hz.chart he hb)).congr_of_eventuallyEq ?_
  filter_upwards [hz.continuousAt (e.open_source.mem_nhds hb)] with _ hx
  exact (height_eq hx).symm

lemma tendsto_dy {P : ι → Tangent X} (hp : p.base ∈ c.D)
    (hP : Tendsto P l (𝓝 p)) (hm : ∀ᶠ i in l, (P i).base ∈ c.D) :
    Tendsto (fun i => c.dy (P i)) l (𝓝 (c.dy p)) := by
  have he := X.isChart p.base
  have hb := X.mem p.base
  have hc := (h.height_cd he hp hb).continuousAt_fderiv one_ne_zero
  rw [h.dy_eq he hp hb]
  have hd := (hc.comp (f := loc _) (continuousAt_loc hb)).clm_apply (continuousAt_vel he hb)
  refine (hd.tendsto.comp hP).congr' ?_
  filter_upwards [hm, hP.skyBase ((X.chart p.base).open_source.mem_nhds hb)] with _ hp hb
  exact (h.dy_eq he hp hb).symm

lemma chart_neg (hq : c.Target q) (he : c.Chart q.base e) : vel e q 0 < 0 := by
  rcases q with ⟨x, v⟩
  obtain ⟨z, rfl, hz⟩ := exists_hasVelAt 0 x v
  obtain ⟨f, hf, hc, heq⟩ := he.ratio
  have hd := (hasDerivAt_pi.mp (hz.chart he.one he.source) 0).mul
    (hasVelAt_line_iff.mp ((hc.hasJacAt le_rfl).comp_hasVelAt _ hz))
  have heq' := (h.hderiv hq.mem.1 hz).unique
    (hd.congr_of_eventuallyEq (hz.continuousAt.tendsto.eventually heq))
  rw [Function.comp_apply, Function.comp_apply, he.zero hq.face, zero_mul, add_zero] at heq'
  exact neg_of_mul_neg_left ((heq' ▸ hq.neg)) hf.le

variable [Lor.GeoAPI]

lemma deriv_y (ht : c.live p t) :
    HasDerivAt (fun s => c.y (c.go p s)) (c.dy (c.go p t)) t :=
  h.hderiv (h.subset ht.pos_mem) (ht.hasVelAt_pos h.regular)

lemma deriv_y_lift (ht : c.live p t) :
    HasDerivAt (fun s => c.y (c.lift p s))
      (c.y (c.lift p t)^2 * c.dy (c.lift p t)) t := by
  rw [← dy_smul, ← lower, h.lower_lift ht]
  exact h.deriv_y ht

lemma deriv_loc (he : IsChart X 1 e) (ht : c.live p t)
    (hb : (c.go p t).base ∈ e.source) :
    HasDerivAt (fun s => loc e (c.go p s)) (vel e (c.go p t)) t :=
  (ht.hasVelAt_pos h.regular).chart he hb

lemma deriv_loc_lift (he : IsChart X 1 e) (ht : c.live p t)
    (hb : (c.lift p t).base ∈ e.source) :
    HasDerivAt (fun s => loc e (c.lift p s))
      (c.y (c.lift p t)^2 • vel e (c.lift p t)) t := by
  rw [← h.vel_go e ht]
  exact h.deriv_loc he ht hb

end Good

/-! ## Momenta -/

/-- Koszul combination on a derivative `D`: Christoffel applied to `v,a`,
paired with `w`. -/
def koszul (D : V 4 →L[ℝ] Mat 4 4) (w v a : V 4) : ℝ :=
  2⁻¹ * (bil (D v) w a + bil (D a) w v - bil (D w) v a)

lemma koszul_diag (D : V 4 →L[ℝ] Mat 4 4) (v a : V 4) :
    koszul D v v a = bil (D a) v v / 2 := by
  unfold koszul; rarith

private lemma momentum_flat [ConnectAPI] [CurvatureAPI] {M : V 4 → Mat 4 4}
    {z w a : ℝ → V 4} {v a' : V 4}
    (hg : Coord.IsMetricAt 1 M (z t))
    (hw : (flat 4).HasCovAt M z w v 0 t) (ha : HasDerivAt a a' t) :
    HasDerivAt (fun s => bil (M (z s)) (w s) (a s))
      (bil (M (z t)) (w t) a' + koszul (fderiv ℝ M (z t)) (w t) v (a t)) t := by
  have hc : (flat 4).HasCovAt M z a v (a' + Coord.christApply M (z t) v (a t)) t :=
    ConnectAPI.hasCov_flat_iff.mpr ⟨(ConnectAPI.hasCov_flat_iff.mp hw).1,
      by rw [add_sub_cancel_right]; exact ha.hasDerivWithinAt⟩
  have hd := (hw.hasDeriv_bil hc (Mfd.isMetricAt_flat_iff.mpr hg)).hasDerivAt univ_mem
  rw [bil_zero_left, zero_add, bil_add_right, hg.bil_christApply] at hd
  exact hd

namespace Good
variable (h : c.Good)
include h

lemma metric (hx : x ∈ c.P) : X.IsMetricAt 1 c.g.mat x :=
  (h.regular.isMetricAt hx).of_le (by decide)

lemma G_metric (he : IsChart X 2 e) (hx : x ∈ c.P) (hb : x ∈ e.source) :
    Coord.IsMetricAt 1 (c.G e) (e x) :=
  (h.metric hx).inChart he hb

lemma H_metric (he : IsChart X 2 e) (hx : x ∈ c.P) (hb : x ∈ e.source) :
    Coord.IsMetricAt 1 (c.H e) (e x) :=
  ((h.regular_h.isMetricAt hx).of_le (by decide)).inChart he hb

lemma H_eq (hx : x ∈ c.P) (hb : x ∈ e.source) :
    c.H e (e x) = c.Ω x ^ 2 • c.G e (e x) := by
  change pull (c.h.mat (e.symm (e x))) _ = _ • pull (c.g.mat (e.symm (e x))) _
  rw [e.left_inv hb, h.conformal _ hx, smul_pull]

lemma dH_eq (he : IsChart X 2 e) (hx : x ∈ c.P) (hb : x ∈ e.source) (u : V 4) :
    fderiv ℝ (c.H e) (e x) u =
      c.Ω x ^ 2 • fderiv ℝ (c.G e) (e x) u +
      (2 * c.Ω x * fderiv ℝ (c.height e) (e x) u) • c.G e (e x) := by
  have eq : c.H e =ᶠ[𝓝 (e x)] fun z => c.height e z ^ 2 • c.G e z := by
    rw [← e.map_nhds_eq hb, eventuallyEq_map]
    filter_upwards [e.open_source.eventually_mem hb, h.regular.isOpen.eventually_mem hx] with z hz hp
    rw [Function.comp_apply, Function.comp_apply, height_eq hz, h.H_eq hp hz]
  have hd := (h.height_cd (he.of_le (by decide)) (h.subset hx) hb).differentiableAt one_ne_zero
  have hg := (h.G_metric he hx hb).contDiffAt.differentiableAt one_ne_zero
  rw [eq.fderiv_eq, fderiv_fun_smul (hd.fun_pow 2) hg, fderiv_fun_pow 2 hd, height_eq hb]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]

variable [ConnectAPI] [Lor.GeoAPI]

lemma cov (ht : c.live p t) :
    X.HasCovAt c.g.mat (fun s => (c.go p s).base) (fun s => (c.go p s).vec) (c.go p t).vec 0 t :=
  (h.regular.geoOn_flow p _ ht).hasCovAt (ht.eventually_time h.regular)

variable [CurvatureAPI]

omit [Lor.GeoAPI] in
lemma momentum (he : IsChart X 2 e) (ht : c.live p t) (hb : (c.go p t).base ∈ e.source)
    {w a : ℝ → V 4} {a' : V 4}
    (hw : X.HasCovAt c.g.mat (fun s => (c.go p s).base) w (c.go p t).vec 0 t)
    (ha : HasDerivAt a a' t) :
    let z s := loc e (c.go p s)
    let v := vel e (c.go p t)
    let W s := vel e ⟨(c.go p s).base, w s⟩
    HasDerivAt (fun s => bil (c.G e (z s)) (W s) (a s))
      (bil (c.G e (z t)) (W t) a' +
        koszul (fderiv ℝ (c.G e) (z t)) (W t) v (a t)) t := by
  intro z v W
  apply momentum_flat (h.G_metric he ht.pos_mem hb) _ ha
  have h' := ((ConnectAPI.hasCov_chart_iff (h.metric ht.pos_mem) he hb).mp hw).2
  rw [Matrix.mulVec_zero] at h'
  exact h'

lemma deriv_momentum (he : IsChart X 2 e) (ht : c.live p t)
    (hb : (c.go p t).base ∈ e.source) (a : V 4) :
    let z s := loc e (c.go p s)
    let v s := vel e (c.go p s)
    HasDerivAt (fun s => bil (c.G e (z s)) (v s) a)
      (bil (fderiv ℝ (c.G e) (z t) a) (v t) (v t) / 2) t := by
  intro z v
  have hd := h.momentum he ht hb (h.cov ht) (hasDerivAt_const t a)
  change HasDerivAt _ (bil (c.G e (z t)) (v t) 0 +
      koszul (fderiv ℝ (c.G e) (z t)) (v t) (v t) a) t at hd
  rw [bil_zero_right, zero_add, koszul_diag] at hd
  exact hd

lemma deriv_lift_momentum (he : IsChart X 2 e) (hp : p ∈ c.rays) (ht : c.live p t)
    (hb : (c.lift p t).base ∈ e.source) (a : V 4) :
    let z s := loc e (c.lift p s)
    let v s := vel e (c.lift p s)
    HasDerivAt (fun s => bil (c.H e (z s)) (v s) a)
      (c.y (c.lift p t)^2 * bil (fderiv ℝ (c.H e) (z t) a) (v t) (v t) / 2) t := by
  intro z v
  have hn : bil (c.G e (z t)) (v t) (v t) = 0 :=
    ((h.lift_mem hp ht).2.inChart (he.of_le (by decide)) hb).null
  have eq : c.y (c.lift p t)^2 * bil (fderiv ℝ (c.H e) (z t) a) (v t) (v t) =
      bil (fderiv ℝ (c.G e) (z t) a) (vel e (c.go p t)) (vel e (c.go p t)) := by
    have hd := h.dH_eq he (h.lift_mem hp ht).1 hb a
    change fderiv ℝ (c.H e) (z t) a =
      c.y (c.lift p t)^2 • fderiv ℝ (c.G e) (z t) a + _ • c.G e (z t) at hd
    rw [hd, add_bil, smul_bil, smul_bil, hn, mul_zero, add_zero,
      h.vel_go e ht, bil_smul_left, bil_smul_right]
  rw [eq]
  refine (h.deriv_momentum he ht hb a).congr_of_eventuallyEq ?_
  filter_upwards [ht.eventually_time h.regular,
    ht.continuousAt_path h.regular (e.open_source.mem_nhds hb)] with s hs hb
  change bil (c.H e (e (c.lift p s).base)) _ _ = bil _ _ _
  rw [h.H_eq (h.lift_mem hp hs).1 hb, smul_bil, h.vel_go e hs, bil_smul_left]
  rfl

end Good

/-! ## Continuation -/

lemma mvt_le (f f' : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hf : ∀ u ∈ Icc s t, HasDerivAt f (f' u) u) :
    ∃ u ∈ Icc s t, f t - f s = f' u * (t - s) := by
  rcases hst.eq_or_lt with rfl|hlt
  · exact ⟨s, left_mem_Icc.mpr le_rfl, by rarith⟩
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => hf _ (Ioo_subset_Icc_self hx))
  exact ⟨u, Ioo_subset_Icc_self hu, ((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm⟩

lemma mvt (f f' : ℝ → ℝ) {s t : ℝ}
    (hf : ∀ u ∈ uIcc s t, HasDerivAt f (f' u) u) :
    ∃ u ∈ uIcc s t, f t - f s = f' u * (t - s) := by
  rcases le_total s t with h|h
  · rw [uIcc_of_le h] at *
    exact mvt_le _ _ h hf
  · rw [uIcc_of_ge h] at *
    obtain ⟨u, hu, he⟩ := mvt_le _ _ h hf
    exact ⟨u, hu, by rarith [he]⟩

private lemma induction_segment {S : Set ℝ} (hc : IsClosed S) (hs : s ∈ S)
    (h : ∀ u ∈ uIcc s t, uIcc s u ⊆ S → S ∈ 𝓝 u) :
    uIcc s t ⊆ S := by
  rcases le_total s t with hst|hst
  · rw [uIcc_of_le hst] at *
    refine (hc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs ?_
    intro u hu hm
    exact mem_nhdsWithin_of_mem_nhds (h _ ⟨hu.1, hu.2.le⟩ (by rwa [uIcc_of_le hu.1]))
  · rw [uIcc_of_ge hst] at *
    let S' : Set ℝᵒᵈ := S
    have hh : Icc (α := ℝᵒᵈ) s t ⊆ S' := by
      refine ((show IsClosed S' from hc).inter isClosed_Icc)
        |>.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hs ?_
      intro u hu hm
      apply mem_nhdsWithin_of_mem_nhds
      apply h (OrderDual.ofDual u) ⟨hu.2.le, hu.1⟩
      rw [uIcc_of_ge (show OrderDual.ofDual u ≤ s from hu.1)]
      exact fun _ hx => hm hx.symm
    exact fun _ hx => hh hx.symm

/-- Bootstrap in lifted flow coordinates.

While the lift remains in a compact set K (allowed to include boundary
states), control of log-height rate suffices for continuation. The bootstrap
hypothesis need only put the lifted curve locally in K when the preceding
segment is in K. Applies in either time direction. -/
lemma Good.bootstrap [Lor.GeoAPI] (h : c.Good)
    {A : Type*} [TopologicalSpace A] [T2Space A]
    {K : Set A} (hK : IsCompact K) (proj : A → Tangent X)
    (hc : ContinuousOn proj K) (hm : ∀ a ∈ K, (proj a).base ∈ c.D)
    (f : ℝ → A) (hf : ∀ t, c.live p t → ContinuousAt f t)
    (he : ∀ t, c.live p t → proj (f t) = c.go p t)
    {C : ℝ} (hb : ∀ t, c.live p t → f t ∈ K →
      |c.dy (c.go p t) / c.y (c.go p t)| ≤ C)
    (hp : c.live p 0) (hf0 : f 0 ∈ K) (T : ℝ)
    (step : ∀ t ∈ uIcc 0 T, (∀ s ∈ uIcc 0 t, c.live p s ∧ f s ∈ K) → ∀ᶠ s in 𝓝 t, f s ∈ K) :
    ∀ t ∈ uIcc 0 T, c.live p t ∧ f t ∈ K := by
  let y t := c.y (c.go p t)
  let R t := c.dy (c.go p t) / y t
  let δ := Real.exp (Real.log (y 0) - C * |T| - 1)
  let S := {t | c.live p t ∧ f t ∈ K ∧ δ ≤ y t}
  have closed : IsClosed S := by
    rw [isClosed_iff_ultrafilter]
    intro t l hid hs
    have ht : Tendsto id (l : Filter ℝ) (𝓝 t) := tendsto_id.mono_left hid
    have ev : ∀ᶠ s in (l : Filter ℝ), s ∈ S := hs
    have evK := ev.mono (fun _ hs => hs.2.1)
    obtain ⟨a, ha, hlim⟩ := compact_lim hK evK
    have hg : Tendsto (c.go p) (l : Filter ℝ) (𝓝 (proj a)) :=
      ((hc a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, evK⟩)).congr'
        (ev.mono fun _ hs => he _ hs.1)
    have hδ : δ ≤ c.y (proj a) :=
      ge_of_tendsto ((h.cont_y (hm _ ha)).tendsto.comp hg) (ev.mono fun _ hs => hs.2.2)
    have hl := h.regular.lives_zero (h.mem_pos (hm _ ha) ((Real.exp_pos _).trans_le hδ))
    have hl' : c.live p t := by
      have hd : Tendsto (fun s => t - s) (l : Filter ℝ) (𝓝 0) := by
        simpa only [sub_self, id_eq] using ht.const_sub t
      obtain ⟨s, hs, hl⟩ := (ev.and ((hg.prodMk_nhds hd).eventually (hl.eventually h.regular))).exists
      simpa only [add_sub_cancel] using hs.1.add h.regular hl
    refine ⟨hl', hK.isClosed.mem_of_tendsto ((hf _ hl').tendsto.comp ht) evK, ?_⟩
    exact ge_of_tendsto ((h.deriv_y hl').continuousAt.tendsto.comp ht) (ev.mono fun _ hs => hs.2.2)
  suffices hall : uIcc 0 T ⊆ S from fun _ ht => ⟨(hall ht).1, (hall ht).2.1⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb _ hp hf0)
  have hy {t} (ht : c.live p t) : 0 < y t := h.y_pos ht.pos_mem
  refine induction_segment closed ⟨hp, hf0, ?_⟩ ?_
  · exact ((Real.lt_log_iff_exp_lt (hy hp)).mp
      (by rarith [mul_nonneg hC (abs_nonneg T)])).le
  intro t ht hs
  have hl := (hs right_mem_uIcc).1
  have hy' : δ < y t := by
    obtain ⟨s, hs', he⟩ := mvt (fun t => Real.log (y t)) R
      (fun _ hr => (h.deriv_y (hs hr).1).log (hy (hs hr).1).ne')
    have hb' : |R s * (t - 0)| ≤ C * |T| := by
      rw [abs_mul]
      apply mul_le_mul (hb _ (hs hs').1 (hs hs').2.1) _ (abs_nonneg _) hC
      exact (abs_sub_left_of_mem_uIcc ht).trans (by rw [sub_zero])
    apply (Real.lt_log_iff_exp_lt (hy hl)).mp
    rarith [he, (abs_le.mp hb').1]
  filter_upwards [hl.eventually_time h.regular,
    step t ht (fun _ hr => ⟨(hs hr).1, (hs hr).2.1⟩),
    (h.deriv_y hl).continuousAt.tendsto.eventually (lt_mem_nhds hy')] with _ hl hm hy
  exact ⟨hl, hm, hy.le⟩

/-! ## Light probes -/

namespace Good

variable (h : c.Good)
include h

/-- There is a transverse direction at every boundary point. -/
lemma exists_target (hx : x ∈ c.face) : ∃ v, c.Target ⟨x, v⟩ := by
  have hn := h.future _ hx
  let n := c.normal x
  let g := c.h.mat x
  have hg := h.continuous.good _ hx.1
  obtain ⟨v, hv⟩ := hg.exists_time
  have hn0 : bil g n n = 0 := hn.null
  have hvn : bil g v n < 0 := hg.bil_time_causal hv hn.causal hn.ne
  let a := bil g v v / (2 * bil g v n)
  have ha : a * (2 * bil g v n) = bil g v v :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hvn.ne)
  let w := v - a • n
  have hwn : bil g w w = 0 := by
    unfold w
    rw [bil_sub_self hg.isSymm v, bil_smul_right, bil_smul_left,
      bil_smul_right, hn0]
    rarith [ha]
  have hbw : bil g n w < 0 := by
    unfold w
    rw [bil_comm hg.isSymm, bil_sub_left, bil_smul_left, hn0, mul_zero, sub_zero]
    exact hvn
  refine ⟨w, hx, ⟨hg.causal_of_bil_neg hn.causal hwn.le hbw, hwn, ?_⟩, ?_⟩
  · exact fun hw => hbw.ne (by rw [show w = 0 from hw, bil_zero_right])
  · rwa [← h.bil_normal hx.1]

end Good

namespace Probe
open SmoothBranching.Extensions

def disc (g : Mat 4 4) (v u : V 4) := bil g v u ^ 2 - bil g v v * bil g u u
def shift (g : Mat 4 4) (v u : V 4) := (-√(disc g v u) - bil g v u) / bil g v v

variable {g : Mat 4 4} {v u : V 4}

lemma shift_spec (hg : g.IsSymm) (hv : bil g v v < 0) (hd : 0 < disc g v u) :
    let w := u + shift g v u • v
    bil g w w = 0 ∧ bil g v w < 0 := by
  intro w
  have hbw : bil g v w = -√(disc g v u) := by
    unfold w
    rw [bil_add_right, bil_smul_right, shift, div_mul_cancel₀ _ hv.ne]; rarith
  have he : disc g v w = disc g v u := by
    unfold w disc
    rw [bil_add_right, bil_add_self hg, bil_smul_right, bil_smul_right, bil_comm hg u v,
      bil_smul_left, bil_smul_right]
    rarith
  rw [disc, hbw, neg_sq, Real.sq_sqrt hd.le] at he
  refine ⟨(mul_eq_zero.mp ((sub_eq_self).mp he)).resolve_left hv.ne, ?_⟩
  rw [hbw]
  exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hd)

lemma shift_center (hu : bil g u u = 0) (hn : bil g v u < 0) :
    0 < disc g v u ∧ shift g v u = 0 := by
  rw [shift, disc, hu, mul_zero, sub_zero]
  refine ⟨sq_pos_of_ne_zero hn.ne, ?_⟩
  rw [Real.sqrt_sq_eq_abs, abs_of_neg hn, neg_neg, sub_self, zero_div]

lemma tendsto_disc {M : ι → Mat 4 4} {U : ι → V 4}
    (hg : Tendsto M l (𝓝 g)) (hu : Tendsto U l (𝓝 u)) :
    Tendsto (fun i => disc (M i) v (U i)) l (𝓝 (disc g v u)) :=
  ((hg.bil tendsto_const_nhds hu).pow 2).sub
    ((hg.bil tendsto_const_nhds tendsto_const_nhds).mul (hg.bil hu hu))

lemma tendsto_shift {M : ι → Mat 4 4} {U : ι → V 4}
    (hg : Tendsto M l (𝓝 g)) (hu : Tendsto U l (𝓝 u)) (hv : bil g v v < 0) :
    Tendsto (fun i => shift (M i) v (U i)) l (𝓝 (shift g v u)) :=
  (((tendsto_disc hg hu).sqrt.neg).sub (hg.bil tendsto_const_nhds hu)).div
    (hg.bil tendsto_const_nhds tendsto_const_nhds) hv.ne

lemma shift_pos (hv : bil g v v < 0) (hu : 0 < bil g u u) : 0 < shift g v u := by
  have hd : bil g v u ^ 2 < disc g v u :=
    by unfold disc; rarith [mul_neg_of_neg_of_pos hv hu]
  apply div_pos_of_neg_of_neg _ hv
  have hd' := Real.sqrt_lt_sqrt (sq_nonneg _) hd
  rw [Real.sqrt_sq_eq_abs] at hd'
  exact sub_neg.mpr (abs_lt.mp hd').1

private lemma perp (hg : Lorentz g) (hv : bil g v v < 0) (u : V 4) :
    ∃ w, 0 < bil g w w ∧ bil g u w = 0 := by
  let L (z : V 4) : V 4 →ₗ[ℝ] ℝ := (bil_linear2 (g := g) (u := z)).mk' _
  let A := (L v).prod (L u)
  have : ¬ Function.Injective A := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_prod, Module.finrank_self] at h
    exact (by decide : ¬ 4 ≤ (1:ℕ) + 1) h
  obtain ⟨a, b, he, hn⟩ := Function.not_injective_iff.mp this
  have hd : A (a - b) = 0 := by rw [map_sub, he, sub_self]
  exact ⟨a - b, hg.perp_pos hv (congrArg Prod.fst hd) (sub_ne_zero.mpr hn),
    congrArg Prod.snd hd⟩

private lemma perturb {P : V 4 → Prop} (h : ∀ᶠ z in 𝓝 u, P z) (w : V 4) :
    ∃ t : ℝ, t ≠ 0 ∧ P (u + t • w) ∧ P (u - t • w) := by
  have ht : Tendsto (fun t => t • w) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [← zero_smul ℝ w]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds
  have ha := ht.const_add u
  have hs := ht.const_sub u
  rw [add_zero] at ha
  rw [sub_zero] at hs
  obtain ⟨t, ht, hp⟩ := ((eventually_mem_nhdsWithin).and ((ha.eventually h).and (hs.eventually h))).exists
  exact ⟨t, ne_of_gt ht, hp⟩

lemma matrix {A M : ι → Mat 4 4}
    (hg : Lorentz g) (hu : bil g u u = 0) (hv : bil g v v < 0) (hn : bil g v u < 0)
    (hm : Tendsto M l (𝓝 g))
    (he : ∀ᶠ z in 𝓝 u, ∃ a, Tendsto (fun i => A i *ᵥ (z + shift (M i) v z • v)) l (𝓝 a)) :
    ∃ B, Tendsto A l (𝓝 B) := by
  let s z i := shift (M i) v z
  have hs (z) : Tendsto (s z) l (𝓝 (shift g v z)) :=
    tendsto_shift hm tendsto_const_nhds hv
  obtain ⟨a₀, h₀⟩ := he.self_of_nhds
  have hvlim : ∃ a, Tendsto (fun i => A i *ᵥ v) l (𝓝 a) := by
    obtain ⟨w, hw, hw'⟩ := perp hg hv u
    obtain ⟨t, ht, ⟨_, hp⟩, _, hq⟩ := perturb he w
    have htw : 0 < bil g (t • w) (t • w) := by
      rw [bil_smul_left, bil_smul_right, ← mul_assoc]
      exact mul_pos (mul_self_pos.mpr ht) hw
    let p := u + t • w
    let q := u - t • w
    have sp : 0 < shift g v p :=
      shift_pos hv (by unfold p; rw [bil_add_self hg.isSymm, hu, bil_smul_right, hw']; rarith [htw])
    have sq : 0 < shift g v q :=
      shift_pos hv (by unfold q; rw [bil_sub_self hg.isSymm, hu, bil_smul_right, hw']; rarith [htw])
    have hlim := ((hs p).sub (hs u)).add ((hs q).sub (hs u))
    rw [(shift_center hu hn).2, sub_zero, sub_zero] at hlim
    have hne := (add_pos sp sq).ne'
    refine ⟨_, ((hlim.inv₀ hne).smul ((hp.sub h₀).add (hq.sub h₀))).congr' ?_⟩
    filter_upwards [hlim.eventually (eventually_ne_nhds hne)] with i hi
    rw [inv_smul_eq_iff₀ hi, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub,
      ← Matrix.mulVec_add, ← Matrix.mulVec_smul]
    congr 1
    rw [add_smul, sub_smul, sub_smul]
    dsimp [s, p, q]
    abel
  obtain ⟨_, ht⟩ := hvlim
  have near : ∀ᶠ z in 𝓝 u, ∃ a, Tendsto (fun i => A i *ᵥ z) l (𝓝 a) := by
    filter_upwards [he] with z hz
    obtain ⟨_, hz⟩ := hz
    exact ⟨_, (hz.sub ((hs z).smul ht)).congr
      (fun i => by rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_sub_cancel_right])⟩
  obtain ⟨_, hbase⟩ := near.self_of_nhds
  have cols (j : Fin 4) : ∃ a, Tendsto (fun i => (A i).col j) l (𝓝 a) := by
    obtain ⟨r, hr, ⟨_, ha⟩, _⟩ := perturb near (Pi.single j 1)
    refine ⟨_, ((ha.sub hbase).const_smul r⁻¹).congr (fun i => ?_)⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one,
      add_sub_cancel_left, inv_smul_smul₀ hr]
  choose a ha using cols
  exact ⟨Matrix.of (fun i j => a j i), tendsto_matrix.mpr
    (fun i j => tendsto_pi_nhds.mp (ha j) i)⟩

end Probe

namespace Good
open Probe

variable (h : c.Good)
include h

private lemma probes (he : IsChart X 1 e) (hx : x ∈ c.D) (hb : x ∈ e.source)
    {v z : V 4} (hv : (c.h.inChart e).time (e x) v) (hd : 0 < disc (c.H e (e x)) v z) :
    let w y := z + shift (c.H e (e y)) v z • v
    let Q y := attach e y (w y)
    Tendsto Q (𝓝[c.D] x) (𝓝 (Q x)) ∧ ∀ᶠ y in 𝓝[c.D] x, Q y ∈ c.sky := by
  intro w Q
  have t : Tendsto id (𝓝[c.D] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg := h.chart_good he hx hb
  obtain ⟨tm, tg, tv⟩ := (hg.tendsto_iff hv).mp (h.tendsto_cone he hx hb t self_mem_nhdsWithin)
  constructor
  · refine tendsto_attach he hb t ?_
    rw [show vel e (Q x) = w x from vel_attach he hb _]
    exact tendsto_const_nhds.add ((tendsto_shift tm tendsto_const_nhds (hg.neg hv)).smul tendsto_const_nhds)
  · filter_upwards [self_mem_nhdsWithin, t (e.open_source.mem_nhds hb), tg, tv,
      (tendsto_disc tm tendsto_const_nhds).eventually (lt_mem_nhds hd)]
      with y hy hb hg hv hd
    have spec : bil (c.H e (e y)) (vel e (Q y)) (vel e (Q y)) = 0 ∧
        bil (c.H e (e y)) v (vel e (Q y)) < 0 := by
      rw [show vel e (Q y) = w y from vel_attach he hb _]
      exact shift_spec hg.isSymm (hg.neg hv) hd
    have hc := (hg.causal_iff hv).mpr ⟨spec.1.le, spec.2.le⟩
    have i := c.h.isoEmb_chart₁ he
    refine ⟨hy, (i.causal_iff hb).mp hc, (i.bil hb ..).symm.trans spec.1, ?_⟩
    intro hz
    apply spec.2.ne
    rw [vel, Tangent.coord, hz, Matrix.mulVec_zero, bil_zero_right]

lemma field (hp : p ∈ c.sky) :
    ∃ Q : X → Tangent X, (∀ x, (Q x).base = x) ∧
      Tendsto Q (𝓝[c.D] p.base) (𝓝 p) ∧ ∀ᶠ x in 𝓝[c.D] p.base, Q x ∈ c.sky := by
  have he := X.isChart p.base
  have hb := X.mem p.base
  have hg := h.chart_good he hp.1 hb
  obtain ⟨v, hv⟩ := hg.exists_time
  have hl := hp.2.inChart he hb
  obtain ⟨hd, hs⟩ := shift_center hl.null (hg.bil_time_causal hv hl.causal hl.ne)
  obtain ⟨t, m⟩ := h.probes he hp.1 hb hv hd
  refine ⟨_, fun _ => rfl, ?_, m⟩
  apply t.trans_eq
  symm
  apply congrArg
  refine ext_vel he hb rfl ?_
  beta_reduce
  rw [vel_attach he hb, hs, zero_smul, add_zero]

lemma field_inner {Q : X → Tangent X} (hb : ∀ x, (Q x).base = x)
    (t : Tendsto Q (𝓝[c.D] x) (𝓝 p)) (hm : ∀ᶠ y in 𝓝[c.D] x, Q y ∈ c.sky) :
    Tendsto Q (𝓝[c.P] x) (𝓝[c.rays] p) := by
  have le := nhdsWithin_mono x h.subset
  refine tendsto_nhdsWithin_iff.mpr ⟨t.mono_left le, ?_⟩
  filter_upwards [hm.filter_mono le, self_mem_nhdsWithin] with y hy hm
  have hp : (Q y).base ∈ c.P := by rwa [hb]
  exact ⟨hp, (h.light_iff hp).mp hy.2⟩

/-- To get a matrix limit at boundary, it suffices to probe on light directions,
even restricted to a neighborhood of one. -/
lemma matrix_limit (hp : p ∈ c.sky)
    (he : IsChart X 1 e) (hb : p.base ∈ e.source) (A : X → Mat 4 4)
    (ha : ∀ᶠ q in 𝓝 p, q ∈ c.sky → q.base = p.base →
      ∀ Q : X → Tangent X, (∀ x, (Q x).base = x) →
        Tendsto Q (𝓝[c.P] p.base) (𝓝[c.rays] q) →
        ∃ a, Tendsto (fun x => A x *ᵥ vel e (Q x)) (𝓝[c.P] p.base) (𝓝 a)) :
    ∃ B, Tendsto A (𝓝[c.P] p.base) (𝓝 B) := by
  have tid : Tendsto id (𝓝[c.P] p.base) (𝓝 p.base) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg := h.chart_good he hp.1 hb
  obtain ⟨v, hv⟩ := hg.exists_time
  have hv' := hg.neg hv
  let u := vel e p
  let g := c.H e (e p.base)
  have hl := hp.2.inChart he hb
  have hn : bil g v u < 0 := hg.bil_time_causal hv hl.causal hl.ne
  refine matrix hg.toLorentz hl.null hv' hn
    (h.tendsto_H he hp.1 hb tid (mem_of_superset self_mem_nhdsWithin h.subset)) ?_
  obtain ⟨hd, hs⟩ := shift_center hl.null hn
  let Q z x := attach e x (z + shift (c.H e (e x)) v z • v)
  have t : Tendsto (fun z => Q z p.base) (𝓝 u) (𝓝 p) := by
    refine tendsto_attach he hb tendsto_const_nhds ?_
    refine (tendsto_id.add ((tendsto_shift tendsto_const_nhds tendsto_id hv').smul
      tendsto_const_nhds)).trans_eq (congrArg _ ?_)
    rw [hs, zero_smul, add_zero]
  filter_upwards [t.eventually ha,
    (tendsto_disc tendsto_const_nhds tendsto_id).eventually (lt_mem_nhds hd)] with z ha hd
  obtain ⟨t, m⟩ := h.probes he hp.1 hb hv hd
  have hq : Q z p.base ∈ c.sky := m.self_of_nhdsWithin hp.1
  obtain ⟨_, ht⟩ := ha hq rfl (Q z) (fun _ => rfl) (h.field_inner (fun _ => rfl) t m)
  refine ⟨_, ht.congr' ?_⟩
  filter_upwards [tid (e.open_source.mem_nhds hb)] with x hx
  exact congrArg _ (vel_attach he hx _)

end Good

/-! ## Half-ball neighborhoods -/

structure Box (c : Collar X) (x : X) (e : CoordChart X) (U : Set (V 4)) : Prop where
  source : x ∈ e.source
  chart : IsChart X 1 e
  openU : IsOpen U
  convex : Convex ℝ U
  target : closure U ⊆ e.target
  inner : MapsTo e.symm U c.P
  outer : MapsTo e.symm (closure U) c.D
  center : e x ∈ closure U
  fullP : U ∈ 𝓝[e.symm ⁻¹' c.P] (e x)
  fullD : closure U ∈ 𝓝[e.symm ⁻¹' c.D] (e x)

namespace Good

private lemma half_closure (z : V 4) :
    z ∈ closure {w : V 4 | 0 < w 0} ↔ 0 ≤ z 0 := by
  constructor
  · exact fun hz => closure_minimal (fun _ h => le_of_lt h)
      (isClosed_le continuous_const (continuous_apply 0)) hz
  intro hz
  have t : Tendsto (fun s : ℝ => z + s • (1 : V 4)) (𝓝[>] 0) (𝓝 z) := by
    have th : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using! (th.smul (tendsto_const_nhds (x := (1 : V 4)))).const_add z
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact add_pos_of_nonneg_of_pos hz (mul_pos hs one_pos)

variable (h : c.Good)
include h

private lemma model (hx : x ∈ c.D) :
    ∃ (e : CoordChart X) (V₀ : Set (V 4)), x ∈ e.source ∧ IsChart X 1 e ∧
      IsOpen V₀ ∧ Convex ℝ V₀ ∧ ∀ᶠ y in 𝓝 x,
        (e y ∈ closure V₀ ↔ y ∈ c.D) ∧ (e y ∈ V₀ ↔ y ∈ c.P) := by
  rcases cases_mem hx with hp|hb
  · refine ⟨_, univ, X.mem _, X.isChart _, isOpen_univ, convex_univ, ?_⟩
    filter_upwards [h.regular.isOpen.eventually_mem hp] with y hy
    exact ⟨iff_of_true (subset_closure trivial) (h.subset hy), iff_of_true trivial hy⟩
  obtain ⟨e, he⟩ := h.chart _ hb
  refine ⟨e, {z | 0 < z 0}, he.source, he.one,
    isOpen_lt continuous_const (continuous_apply 0), convex_halfSpace_gt ⟨fun _ _ => rfl,
      fun _ _ => rfl⟩ _, ?_⟩
  filter_upwards [he.side] with y hy
  exact ⟨(half_closure _).trans hy.1.symm, hy.2.symm⟩

lemma box (hx : x ∈ c.D) {S : Set X} (hS : S ∈ 𝓝[c.D] x) :
    ∃ e U, c.Box x e U ∧ MapsTo e.symm (closure U) S := by
  obtain ⟨e, V₀, hb, he, ho, hv, hm⟩ := h.model hx
  have aux : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧
      (z ∈ closure V₀ ↔ e.symm z ∈ c.D) ∧ (z ∈ V₀ ↔ e.symm z ∈ c.P) ∧
      (e.symm z ∈ c.D → e.symm z ∈ S) := by
    rw [← e.map_nhds_eq hb, eventually_map]
    filter_upwards [e.open_source.eventually_mem hb, hm,
      mem_nhdsWithin_iff_eventually.mp hS] with y hy hm hs
    rw [e.left_inv hy]
    exact ⟨e.map_source hy, hm.1, hm.2, hs⟩
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp aux
  let B := Metric.ball (e x) r
  let U := B ∩ V₀
  have hB : B ∈ 𝓝 (e x) := Metric.ball_mem_nhds _ hr
  have sub : closure U ⊆ Metric.closedBall (e x) r :=
    (closure_mono inter_subset_left).trans Metric.closure_ball_subset_closedBall
  have out : MapsTo e.symm (closure U) c.D :=
    fun _ hz => (hr' (sub hz)).2.1.mp (closure_mono inter_subset_right hz)
  refine ⟨e, U, ⟨hb, he, Metric.isOpen_ball.inter ho, (convex_ball ..).inter hv,
    fun _ hz => (hr' (sub hz)).1, ?_, out, ?_, ?_, ?_⟩,
    fun _ hz => (hr' (sub hz)).2.2.2 (out hz)⟩
  · exact fun _ hz => (hr' (sub (subset_closure hz))).2.2.1.mp hz.2
  · exact Metric.isOpen_ball.inter_closure ⟨mem_of_mem_nhds hB, hm.self_of_nhds.1.mpr hx⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hB, aux] with _ hb ha hp using ⟨hb, ha.2.2.1.mpr hp⟩
  · rw [mem_nhdsWithin_iff_eventually]
    filter_upwards [hB, aux] with _ hb ha hd
    exact Metric.isOpen_ball.inter_closure ⟨hb, ha.2.1.mpr hd⟩

end Good

lemma Box.ud_inner {U : Set (V 4)} (b : c.Box x e U) {z : V 4} (hz : z ∈ closure U) :
    UniqueDiffWithinAt ℝ U z :=
  uniqueDiffWithinAt_convex b.convex
    (by rw [b.openU.interior_eq]; exact closure_nonempty_iff.mp ⟨_, hz⟩) hz

lemma Box.ud {U : Set (V 4)} (b : c.Box x e U) : UniqueDiffOn ℝ (closure U) :=
  fun _ hz => (b.ud_inner hz).mono subset_closure

namespace Good

variable (h : c.Good)
include h

lemma ud_inner (he : IsChart X 1 e) (hx : x ∈ c.D) (hb : x ∈ e.source) :
    UniqueDiffWithinAt ℝ (e.symm ⁻¹' c.P) (e x) := by
  obtain ⟨d, U, b, hm⟩ := h.box hx
    (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hb))
  have ht := d.map_source b.source
  have hx' : d.symm (d x) ∈ e.source := hm b.center
  have hd := hasJacAt_flat_iff.mp (((he.cdAt hx').hasJacAt le_rfl).comp _
    ((b.chart.symm_cdAt ht).hasJacAt le_rfl))
  rw [show e x = (e ∘ d.symm) (d x) from congrArg _ (d.left_inv b.source).symm]
  refine (hd.hasFDerivWithinAt.uniqueDiffWithinAt (b.ud_inner b.center) ?_).mono ?_
  · apply Function.Surjective.denseRange
    refine mulVec_surjective_iff_det_ne.mpr ?_
    rw [Matrix.det_mul]
    exact mul_ne_zero (he.det_jac_ne hx') (b.chart.det_jac_symm_ne ht)
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, Function.comp_apply, e.left_inv (hm (subset_closure hz))]
    exact b.inner hz

lemma uniqueJac_inner (hx : x ∈ c.D) : UniqueJacWithinAt X c.P x :=
  h.ud_inner (X.isChart x) hx (X.mem x)

lemma uniqueJac : UniqueJacOn X c.D :=
  fun _ hx => (h.uniqueJac_inner hx).mono h.subset

lemma dense (hx : x ∈ c.D) : x ∈ closure c.P := by
  obtain ⟨e, _, b, _⟩ := h.box hx univ_mem
  have hl := mem_closure_image (e.continuousAt_symm (e.map_source b.source)) b.center
  rw [e.left_inv b.source] at hl
  exact closure_mono b.inner.image_subset hl

lemma neBot (hx : x ∈ c.D) : (𝓝[c.P] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (h.dense hx)

lemma rays_dense (hp : p ∈ c.sky) : p ∈ closure c.rays := by
  obtain ⟨_, hb, t, m⟩ := h.field hp
  have := h.neBot hp.1
  exact mem_closure_iff_nhdsWithin_neBot.mpr (h.field_inner hb t m).neBot

lemma connected_basis (hx : x ∈ c.D) {S : Set X} (hS : S ∈ 𝓝[c.P] x) :
    ∃ T ∈ 𝓝[c.P] x, IsPreconnected T ∧ T ⊆ c.P ∧ T ⊆ S := by
  obtain ⟨e, U, b, hm⟩ := h.box hx (mem_nhdsWithin_of_mem_nhds
    (mem_nhdsWithin_iff_eventually.mp hS))
  refine ⟨e.symm '' U, ?_, b.convex.isPreconnected.image _ (e.continuousOn_symm.mono
    (subset_closure.trans b.target)), b.inner.image_subset, ?_⟩
  · rw [← e.left_inv b.source, ← e.symm.map_nhdsWithin_preimage_eq (e.map_source b.source)]
    exact image_mem_map b.fullP
  · rintro _ ⟨z, hz, rfl⟩
    exact hm (subset_closure hz) (b.inner hz)

end Good

end Collar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
