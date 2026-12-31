module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Projective
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# The regularized affine collar ODE (VI §JC2)

Our collar is based on an affine parameter `d` of the *physical*
metric. To start the geodesics we use static data at the launch
sphere. To integrate them we use an ODE regular in the unphysical
solution and admitting explicitly identifiable solutions right
on Scri. This is key to getting control all the way across the
shrinking layer in the AP shot construction.

We set up the map and its key transport properties here; we will
analyze its behavior on Scri in the next step.

* `diagonal`: an ansatz when Ω times Schouten annihilates grad Ω.
* `unit_launch`: launch data available for the sphere at Scri.
* `Q`, `Runs`: the map into canvas coordinates, and its domain.
* `Runs.scale`: exact M Ω = y.
* `Runs.cross`: radial metric components, to give the AP cross terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Conformal vacuum Hessian identity in the box
-/

open SmoothBranching
open scoped SmoothBranching.RealArith
variable (a : Canvas) {p q : V 4} {x : V 3}

open SmoothBranching.Coord

abbrev P := schouten a.c.g
abbrev J := gradUp a.c.g a.c.Ω
abbrev hes := hessian a.c.g a.c.Ω

abbrev s := NP.scaleS a.c.g a.c.Ω

def Field (p : V 4) := a.c.Vacuum a.j p

lemma two : 2 ≤ (a.j : ℕ∞ω) := a.ktwo.trans a.kj

namespace Field
variable {a : Canvas} (h : a.Field p)
include h

lemma vac : a.c.Vacuum a.j p := h

lemma near : ∀ᶠ q in 𝓝 p, a.Field q :=
  h.vac.eventually (by simp)

lemma reg : ∀ᶠ q in 𝓝 p, NP.RegVac a.c.g a.c.Ω q a.j :=
  h.near.mono fun _ h => NP.RegVac.cap h.vac

lemma met : IsMetricAt a.j a.c.g p := h.reg.self_of_nhds.metric

lemma mt : IsMetricAt 1 a.c.g p := h.met.of_le (a.n_one.trans a.nj)

lemma Ω : ContDiffAt ℝ a.j a.c.Ω p := h.vac.cd_Ω

lemma o2 : ContDiffAt ℝ 2 a.c.Ω p := h.Ω.of_le a.two

lemma do' : DifferentiableAt ℝ a.c.Ω p := h.o2.differentiableAt (by decide)

lemma cdJ : ContDiffAt ℝ a.n a.J p :=
  (h.met.of_le a.nj).gradUp_contDiffAt (h.Ω.of_le a.n_succ)

lemma cds : ContDiffAt ℝ 1 a.s p := NP.cd_scaleS h.met h.Ω a.three

lemma grad (v) : bil (a.c.g p) (a.J p) v = fderiv ℝ a.c.Ω p v := by
  rw [bil_comm h.met.isSymm, J, NP.bil_grad h.met]

variable [CurvatureAPI]

lemma hes_eq : a.hes p = a.s p • a.c.g p - a.c.Ω p • a.P p :=
  NP.RegVac.hessian_eq a.two h.reg

lemma zero (hn : ∀ᶠ q in 𝓝 p, fderiv ℝ a.c.Ω q (a.J q) = 0) : a.s p = 0 := by
  apply tendsto_nhds_unique_of_frequently_eq h.cds.continuousAt tendsto_const_nhds
  apply (h.reg.self_of_nhds.frequently.and_eventually (h.reg.and hn)).mono
  rintro q ⟨ho, hv, hz⟩
  have e := (hv.norm a.two ho).symm.trans hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right ho)).resolve_left two_ne_zero

lemma ds [BianchiAPI] (v) : fderiv ℝ a.s p v = -bil (a.P p) (a.J p) v := by
  rw [P, bil_comm (h.met.of_le a.two).isSymm_schouten]
  exact NP.RegVac.ds a.three h.reg v

/-- Covariant derivative in a special direction. -/
lemma auto (hs : ∀ w, a.c.Ω p * bil (a.P p) (a.J p) w = 0) :
    fderiv ℝ a.J p (a.J p) =
      a.s p • a.J p - christApply a.c.g p (a.J p) (a.J p) := by
  have hm : (a.hes p)ᵀ *ᵥ a.J p = a.s p • (a.c.g p *ᵥ a.J p) := by
    rw [h.hes_eq, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
      h.met.isSymm.eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    rw [sub_eq_self]
    ext i
    rw [Pi.smul_apply, smul_eq_mul, ← bil_single_right, hs, Pi.zero_apply]
  have he : (a.c.g p)⁻¹ *ᵥ ((a.hes p)ᵀ *ᵥ a.J p) = a.s p • a.J p := by
    rw [hm, Matrix.mulVec_smul, inv_mulVec_mulVec₀ h.met.det_ne]
  rw [← he, fderiv_apply_eq_sum_pd]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, J, hes,
    h.mt.pd_gradUp h.o2, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, christApply]
  rw [Finset.sum_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Field

lemma field (hp : p ∈ a.box.K) : a.Field p := (a.fold.leg.vacuum hp).self_of_nhds

/-!
## Null geodesics in physical affine parameter

Use the projective parameter ODE. By our launch choice
Ω multiplied by the multiplier M will be constant,
so away from Ω = 0 this is indeed physical affine.

Here we set up the general ODE and give a special case where solutions
compare directly to an evolution tangential to grad Ω (the diagonal
solution). This will give existence along Scri, calibration of scale,
and matching near the launch sphere.
-/

def rhs (v : ℝ × Projective.Phase) := Projective.G a.c v.2

def domain : Set (ℝ × Projective.Phase) := {z | a.Field z.2.1 ∧ 0 < z.2.2.2.1}

def evo := ode a.domain a.rhs

lemma domain_open : IsOpen a.domain :=
  have h : IsOpen {p | a.Field p} := isOpen_iff_mem_nhds.mpr fun _ => Field.near
  (h.preimage continuous_snd.fst).inter (isOpen_lt continuous_const continuous_snd.snd.snd.fst)

lemma cd_rhs : ContDiffOn ℝ a.n a.rhs a.domain :=
  fun z hz => ((Projective.cd_G (c := a.c) (p := z.2) hz.1.met hz.2 a.n_plus).comp z
    contDiffAt_snd).contDiffWithinAt

lemma good : a.evo.Good := ode_good_of_contDiffOn a.domain_open (a.cd_rhs.of_le a.n_one)

lemma smooth {z} (hl : z ∈ a.evo.flowSet) : ContDiffAt ℝ a.n a.evo.flowMap z :=
  (a.good.contDiffOn_flowMap a.n_one
    (a.n_top.trans_lt (by decide : ∞ < ω)).ne a.cd_rhs).contDiffAt
      (a.good.isOpen_flowSet.mem_nhds hl)

/-!
## Stationary launch

The corner of the box has Ω = R y (in DN variables) and dΩ null.
Thus s = 0 by the norm identity, and P annihilates grad Ω by the
equation for s. In particular we have the diagonal ansatz here.
See `Clear.trace_zero`, `Clear.schouten`.
-/

/-- Region with exact small-label simplification. -/
structure Clear (p : V 4) : Prop where
  field : a.Field p
  zone : Static.Zone 1 (a.bent p)
  weight : 4 * a.R * Far.y (a.bent p) < 1
  Ω : a.c.Ω =ᶠ[𝓝 p] (Quiet.edge 1 a.R).Ω
  g : a.c.g =ᶠ[𝓝 p] (Quiet.edge 1 a.R).g

lemma edgeWeight {R y} (h : 4 * R * y ≤ 1) : Quiet.edgeWeight R y = R := by
  simp only [Quiet.edgeWeight, Real.smoothTransition.zero_of_nonpos
    (show 4 * (R * y) - 1 ≤ 0 by rarith [h]), zero_mul, add_zero, div_one]

namespace Clear
variable {a : Canvas} (h : a.Clear p)
include h

lemma Ω_eq : a.c.Ω p = a.R * Far.y (a.bent p) := by
  rw [h.Ω.eq_of_nhds]
  change Quiet.edgeWeight a.R (Far.y (a.bent p)) * _ = _
  rw [edgeWeight h.weight.le]; rfl

lemma metric : a.c.g p = a.R ^ 2 • pullback a.bent (Static.h 1) p := by
  rw [h.g.eq_of_nhds]
  change Quiet.edgeWeight a.R (Far.y (a.bent p)) ^ 2 • _ = _
  rw [edgeWeight h.weight.le]; rfl

lemma dy : DifferentiableAt ℝ Far.y (a.bent p) :=
  (Far.contDiffAt_y (k := 1) h.zone.sp_ne).differentiableAt (by decide)

variable [Static.API]

lemma bentChart : Chart ∞ a.bent p := a.bent_chart (a.sp_bent ▸ h.zone.outer)

lemma near : ∀ᶠ q in 𝓝 p, a.Clear q := by
  have hc := h.bentChart.cont
  filter_upwards [h.field.near, hc.eventually h.zone.eventually,
    (continuousAt_const.mul (h.dy.continuousAt.comp hc)).eventually (gt_mem_nhds h.weight),
    h.Ω.eventuallyEq_nhds, h.g.eventuallyEq_nhds]
  exact fun _ => Clear.mk

lemma dΩ (v) : fderiv ℝ a.c.Ω p v =
    a.R * (fderiv ℝ Far.y (a.bent p) (fderiv ℝ a.bent p v)) := by
  have e : a.c.Ω =ᶠ[𝓝 p] fun z => a.R * (Far.y ∘ a.bent) z :=
    h.near.mono fun _ h => h.Ω_eq
  rw [e.fderiv_eq, fderiv_const_mul (h.dy.comp p h.bentChart.diff),
    fderiv_comp p h.dy h.bentChart.diff]; rfl

lemma null : fderiv ℝ a.c.Ω p (a.J p) = 0 := by
  have g := h.zone.zoneFacts
  have dy (v) : fderiv ℝ Far.y (a.bent p) v = Far.dy (a.bent p) ⬝ᵥ v :=
    d_dot ..
  obtain ⟨v, hv⟩ := h.bentChart.invertible.surjective
    ((Static.h 1 (a.bent p))⁻¹ *ᵥ Far.dy (a.bent p))
  have zero : fderiv ℝ a.c.Ω p v = 0 := by
    rw [h.dΩ, hv, dy]
    exact mul_eq_zero_of_right _ g.dn.null_y
  rw [← h.field.grad, h.metric, smul_bil, bil_pull, hv, bil_raise_right g.metric.det_ne,
    sq, mul_assoc] at zero
  rw [h.dΩ, dy]
  exact (mul_eq_zero.mp zero).resolve_left a.R_pos.ne'

variable [CurvatureAPI]

lemma trace_zero : a.s p = 0 := h.field.zero (h.near.mono fun _ h => h.null)

lemma schouten [BianchiAPI] (w) : bil (a.P p) (a.J p) w = 0 := by
  have e : a.s =ᶠ[𝓝 p] fun _ => 0 := h.near.mono fun _ h => h.trace_zero
  rw [← neg_eq_zero, ← h.field.ds, e.fderiv_eq, fderiv_fun_const]
  rfl

end Clear

/-! ### Spatial parameter

Use polar coordinates in an auxiliary 3-space with y the signed
distance to the unit sphere.
-/

def Y (x : V 3) := rad x - 1

def rate (x : V 3) := 2 / (1 - 2 * Y x)

def lift (y : ℝ) (x : V 3) := (1 + y) • x

variable {y : ℝ}

lemma y_lift (hx : rad x = 1) (hy : 0 < 1 + y) : Y (lift y x) = y := by
  rw [Y, lift, radius hy hx]; ring

lemma dir_lift (hx : rad x = 1) (hy : 0 < 1 + y) : dir (lift y x) = x := angle hy hx

lemma y_unit (hx : rad x = 1) : Y x = 0 := sub_eq_zero.mpr hx

lemma lift_dir (x) : lift (Y x) (dir x) = x := by
  rw [lift, Y, add_sub_cancel, rad_smul_dir]

@[simp] lemma lift_zero (x) : lift 0 x = x := by simp [lift]

lemma unit_ne (hx : rad x = 1) : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

lemma Y_cd {n : ℕ∞ω} (hx : x ≠ 0) : ContDiffAt ℝ n Y x :=
  (contDiffAt_rad hx).sub contDiffAt_const

def baseQ (x) := launch a.R (Y x) (dir x)

@[simp] lemma base_time (x) : a.baseQ x 0 = 0 := rfl

/-- Launch from the rim sphere at parameter y (in the direction dir x),
with velocity chosen to decrease static areal radius at unit speed
for y > 0. -/
def init (x : V 3) : Projective.Phase :=
  (a.baseQ x, (rate x * a.R) • a.J (a.baseQ x), a.R⁻¹, 0)

structure Launch (x : V 3) : Prop where
  ne : x ≠ 0
  small : 0 < 1 - 2 * Y x
  narrow : Narrow a.R (Y x)
  clear : a.Clear (a.baseQ x)

namespace Launch
open SmoothBranching.Extensions
variable {a : Canvas} (h : a.Launch x)
include h

lemma rate_pos : 0 < rate x := div_pos (by norm_num) h.small

lemma unit : rad (dir x) = 1 := rad_dir h.ne

lemma label : Far.y (a.bent (a.baseQ x)) = Y x := h.narrow.y_launch h.unit

lemma Ω : a.c.Ω (a.baseQ x) = a.R * Y x := h.clear.Ω_eq.trans (by rw [h.label])

lemma cd : ContDiffAt ℝ a.n a.baseQ x :=
  contDiffAt_const.tx (((h.narrow.cd.of_le a.n_top).comp x (Y_cd h.ne)).smul
    (contDiffAt_dir h.ne))

lemma rate_cd {n : ℕ∞ω} : ContDiffAt ℝ n rate x :=
  contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul (Y_cd h.ne))) h.small.ne'

lemma init_cd : ContDiffAt ℝ a.n a.init x :=
  h.cd.prodMk (((h.rate_cd.mul contDiffAt_const).smul
    (h.clear.field.cdJ.comp x h.cd)).prodMk contDiffAt_const)

lemma near [Static.API] : ∀ᶠ z in 𝓝 x, a.Launch z := by
  have hc := (Y_cd (n := 1) h.ne).continuousAt
  filter_upwards [eventually_ne_nhds h.ne,
    (continuousAt_const.sub (continuousAt_const.mul hc)).eventually (lt_mem_nhds h.small),
    hc.eventually h.narrow.ev, h.cd.continuousAt.eventually h.clear.near]
  exact fun _ => Launch.mk

end Launch

lemma unit_launch [Static.API] (hx : rad x = 1) : a.Launch x := by
  have h1 : a.R ≤ 10 * a.R := by rarith [a.R_pos]
  have hr := radius (a.R_pos.trans_le h1) hx
  let z := rim a.R (Y x) • dir x
  have he : rad z = 10 * a.R := by
    unfold z; rw [y_unit hx, dir_eq hx, rim_zero]; exact hr
  have hl : a.R ≤ rad z := h1.trans he.ge
  have hu := he.le
  have hb : a.baseQ x ∈ a.boxed := a.boxed_bottom.mpr ⟨(a.sec_range _).2.le.trans hl, hu⟩
  have n : Narrow a.R (Y x) := by rw [y_unit hx]; exact narrow_zero a.large
  have d := rad_dir (unit_ne hx)
  have e := a.fold.aligned hl hu
  refine ⟨unit_ne hx, by simp [y_unit hx], n, a.field hb.1, n.zone d, ?_,
    e.mono fun _ => And.right, e.mono fun _ => And.left⟩
  rw [show Far.y (a.bent (a.baseQ x)) = Y x from n.y_launch d, y_unit hx, mul_zero]
  exact zero_lt_one

/-!
## The affine collar map and its basic derivatives
-/

def state (p : V 4) := a.evo.flow 0 (a.init (sp p)) (p 0)
/-- Affine collar map. Input p = (d,x), output in canvas coordinates;
here d is old affine depth and x determines (y, direction). -/
def Q (p) := (a.state p).1
def vel (p) := (a.state p).2.1
def M (p) := (a.state p).2.2.1
def Mvel (p) := (a.state p).2.2.2

@[simp] lemma state_zero (x) : a.state (tx 0 x) = a.init x := by
  rw [state, sp_tx, tx_zero, Evolution.flow_self]

@[simp] lemma Q0 (x) : a.Q (tx 0 x) = a.baseQ x := by rw [Q, a.state_zero]; rfl

@[simp] lemma vel0 (x) :
    a.vel (tx 0 x) = (rate x * a.R) • a.J (a.baseQ x) := by rw [vel, a.state_zero]; rfl

@[simp] lemma M0 (x) : a.M (tx 0 x) = a.R⁻¹ := by rw [M, a.state_zero]; rfl

@[simp] lemma Mvel0 (x) : a.Mvel (tx 0 x) = 0 := by rw [Mvel, a.state_zero]; rfl

structure Runs (p : V 4) : Prop where
  launch : a.Launch (sp p)
  lives : a.evo.Lives 0 (a.init (sp p)) (p 0)

variable {d : ℝ}

lemma runs_tx : a.Runs (tx d x) ↔ a.Launch x ∧ a.evo.Lives 0 (a.init x) d := by
  conv_rhs => rw [← sp_tx d x]
  exact ⟨fun h => ⟨h.launch, h.lives⟩, fun ⟨f, g⟩ => ⟨f, g⟩⟩

lemma Launch.zero {a : Canvas} (h : a.Launch x) : a.Runs (tx 0 x) :=
  a.runs_tx.mpr ⟨h, a.good.lives_refl ⟨h.clear.field, inv_pos.mpr a.R_pos⟩⟩

/-- Comparison principle. Suppose along the gradient flow we have
Ω P(J,·) = 0. If we use the rate normalization and transport the
conformal multiplier M by s, we get exactly the collar solution. -/
lemma diagonal [Static.API] [CurvatureAPI] [BianchiAPI]
    (hl : a.Launch x) (q : ℝ → V 4) (F : ℝ → ℝ)
    (q₀ : q 0 = a.baseQ x) (F₀ : F 0 = a.R⁻¹)
    (hs : ∀ t ∈ uIcc 0 d, a.Field (q t) ∧ 0 < F t ∧
      (∀ w, a.c.Ω (q t) * bil (a.P (q t)) (a.J (q t)) w = 0) ∧
      HasDerivAt q ((rate x / F t) • a.J (q t)) t ∧
      HasDerivAt F (-rate x * a.s (q t)) t) :
    a.Runs (tx d x) ∧ a.Q (tx d x) = q d ∧
    a.vel (tx d x) = (rate x / F d) • a.J (q d) ∧
    a.M (tx d x) = F d := by
  let α t := rate x / F t
  let f : ℝ → Projective.Phase := fun t => (q t, α t • a.J (q t), F t, -rate x * a.s (q t))
  have sol : a.evo.Sol f (uIcc 0 d) := by
    intro t ht
    obtain ⟨h, hpos, hP, hq, hF⟩ := hs t ht
    refine ⟨⟨h, hpos⟩, HasDerivAt.hasDerivWithinAt ?_⟩
    have hα := (hasDerivAt_const t (rate x)).div hF hpos.ne'
    have hJ := (h.cdJ.differentiableAt a.nz).hasFDerivAt.comp_hasDerivAt t hq
    have hs' := (h.cds.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hq
    rw [map_smul, h.auto hP] at hJ
    rw [map_smul, h.ds] at hs'
    have hk := hα.smul hJ
    have hz := hs'.const_mul (-rate x)
    simp only [Function.comp_apply, Pi.div_apply] at hk hz
    change HasDerivAt f (a.rhs (t, f t)) t
    simp only [rhs, Projective.G, f, α]
    refine hq.prodMk (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk hF ?_))
    · rw [Projective.accel, christApply_smul_left, christApply_smul_right]
      refine hk.congr_deriv ?_
      module
    · rw [Projective.bend, bil_smul_left, bil_smul_right]
      exact hz.congr_deriv (by simp only [smul_eq_mul]; field_simp)
  have e : a.init x = f 0 := by
    simp only [f, α, init, q₀, F₀, hl.clear.trace_zero, mul_zero, div_eq_mul_inv, inv_inv]
  rw [a.runs_tx, Q, vel, M, state, sp_tx, tx_zero, e,
    a.good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc]
  exact ⟨⟨hl, a.good.lives_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc⟩,
    rfl, rfl, rfl⟩

namespace Runs
variable {a : Canvas}

lemma state' (h : a.Runs (tx d x)) : HasDerivAt (fun t => a.state (tx t x))
    (a.rhs (d, a.state (tx d x))) d := by
  simp only [state, sp_tx, tx_zero]
  exact a.good.hasDerivAt (a.runs_tx.mp h).2

lemma Q' (h : a.Runs (tx d x)) : HasDerivAt (fun t => a.Q (tx t x)) (a.vel (tx d x)) d :=
  h.state'.fst

variable (h : a.Runs p)
include h

lemma segment (hd : d ∈ uIcc 0 (p 0)) : a.Runs (tx d (sp p)) :=
  a.runs_tx.mpr ⟨h.launch, a.good.uIcc_life h.lives hd⟩

lemma field : a.Field (a.Q p) := (a.good.finish h.lives).1

lemma pos : 0 < a.M p := (a.good.finish h.lives).2

lemma entry :
    ContDiffAt ℝ a.n (fun p => ((0 : ℝ), a.init (sp p), p 0)) p :=
  contDiffAt_const.prodMk ((h.launch.init_cd.comp p contDiff_sp.contDiffAt).prodMk
    (contDiff_apply ℝ ℝ _).contDiffAt)

lemma near [Static.API] : ∀ᶠ q in 𝓝 p, a.Runs q := by
  filter_upwards [continuous_sp.continuousAt.eventually h.launch.near,
    h.entry.continuousAt.eventually (a.good.isOpen_flowSet.eventually_mem h.lives)]
  exact fun _ => Runs.mk

lemma smooth : ContDiffAt ℝ a.n a.state p :=
  (a.smooth (z := (0, a.init (sp p), p 0)) h.lives).comp (g := a.evo.flowMap) p h.entry

lemma cd : ContDiffAt ℝ a.n a.Q p := h.smooth.fst

lemma cdM : ContDiffAt ℝ a.n a.M p := h.smooth.snd.snd.fst

lemma dQ : DifferentiableAt ℝ a.Q p := h.cd.differentiableAt a.nz

/-!
### Applying the projective propagation lemmas

We choose launch with multiplier 1/R and derivative zero.
Ω at launch is R y; the initial velocity K is proportional
to grad Ω, null. Thus the rescaled Ω is constant y along
each ray. Also K pairs with launch variations by λ R² dy
in the original metric, thus λ dy in the rescaled metric;
the latter pairing propagates.
-/

lemma jet : Projective.Jet a.c (fun _ => Pi.single 0 1) a.Q a.vel a.M a.Mvel p := by
  have d := h.smooth.differentiableAt a.nz
  have u : HasTan p (Pi.single 0 1) a.state (a.rhs (p 0, a.state p)) := by
    refine ⟨d, ?_⟩
    rw [← tx_sp p] at d h ⊢
    exact (hasDerivAt_tx_left d).unique h.state'
  exact ⟨⟨u.fst, u.snd.fst, u.snd.snd.fst, u.snd.snd.snd⟩,
    h.field.mt, h.field.o2, h.cd.of_le (a.ktwo.trans a.kn), differentiableAt_const _, h.pos⟩

lemma pdQ : pd 0 a.Q p = a.vel p := h.jet.dy.eq

variable [Static.API]

lemma path : Projective.Segment a.c (fun _ => Pi.single 0 1) a.Q a.vel a.M a.Mvel
    (fun t => tx t (sp p)) (p 0) := by
  refine ⟨fun t _ => hasDerivAt_tx_left' t _, fun _ ht => (h.segment ht).jet, ?_⟩
  rw [a.Q0, a.vel0, bil_smul_left, bil_smul_right,
    h.launch.clear.field.grad, h.launch.clear.null, mul_zero, mul_zero]

variable [CurvatureAPI]

lemma null : bil (a.c.g (a.Q p)) (a.vel p) (a.vel p) = 0 := by
  simpa only [tx_sp] using h.path.null right_mem_uIcc

lemma scale : a.M p * a.c.Ω (a.Q p) = Y (sp p) := by
  have e := h.path.affine (fun _ ht _ => ⟨_, (h.segment ht).field.hes_eq⟩)
  rw [tx_sp, a.M0, a.Mvel0, a.Q0, a.vel0, h.launch.Ω, map_smul, h.launch.clear.null,
    smul_zero, zero_mul, mul_zero, add_zero, mul_zero, add_zero,
    inv_mul_cancel_left₀ a.R_pos.ne'] at e
  exact e

lemma thick : Projective.Thick a.c (fun _ => Pi.single 0 1) a.Q a.vel p := by
  refine ⟨univ, mem_univ _, uniqueDiffWithinAt_univ, ?_⟩
  rw [nhdsWithin_univ]
  exact h.near.mono fun _ u => ⟨u.pdQ, u.null⟩

lemma cross (v) :
    a.M p ^ 2 * bil (a.c.g (a.Q p)) (a.vel p) (fderiv ℝ a.Q p v) =
      rate (sp p) * fderiv ℝ Y (sp p) (sp v) := by
  have hv : v = tx 0 (sp v) + v 0 • Pi.single 0 1 := by
    rw [← tx_single_zero, ← tx_smul, ← tx_add]; simp
  conv => lhs; rw [hv]
  rw [map_add, map_smul, ← pd, h.pdQ, bil_add_right, bil_smul_right, h.null, mul_zero, add_zero]
  have e := h.path.cross (fun _ ht => (h.segment ht).thick) (fun _ => tx 0 (sp v))
    (fun _ _ => by rw [fderiv_fun_const]; exact HasTan.const ..)
  -- At launch, use that Ω∘Q at depth zero has spatial differential R dY.
  have b := h.launch.zero
  have he : (fun x => a.c.Ω (a.Q (tx 0 x))) =ᶠ[𝓝 (sp p)] fun x => a.R * Y x :=
    h.launch.near.mono fun _ g => by simp only [a.Q0, g.Ω]
  have d := ((((HasTan.const (sp p) (sp v) 0).tx (.id ..)).comp
      (.of_diff b.dQ)).comp (.of_diff b.field.do')).eq
  rw [he.fderiv_eq, fderiv_const_mul ((Y_cd (n := a.n) h.launch.ne).differentiableAt a.nz),
    smul_apply, smul_eq_mul, a.Q0] at d
  rw [tx_sp] at e
  rw [e, a.M0, a.Q0, a.vel0, bil_smul_left, h.launch.clear.field.grad, ← d]
  calc
    _ = (a.R⁻¹ * a.R) ^ 2 * (rate (sp p) * fderiv ℝ Y (sp p) (sp v)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ a.R_pos.ne', one_pow, one_mul]

end Runs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas
