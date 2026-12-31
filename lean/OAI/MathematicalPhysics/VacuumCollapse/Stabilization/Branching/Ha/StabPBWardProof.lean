module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBConvert
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.CuffAcross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.GateEinsteinScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Ward identities and overlap (Ha2 and Af1)

We apply the local reduced-system identities to the environment formed
by the actuators. In particular:

* matching of the environment, timing of readouts;
* X- and C-channel algebra including sender normalization;
* nonlinear residual identity and propagation including allocator stress;
* linearization purely pointwise (with the actuated profiles varying as
  prescribed);
* X equation interpretation.

We then prove ConvertAPI (transformation of residuals under compatible
settings, pointwise and in germs) and LapAPI (laws on the closed overlap).
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching

open _root_.Filter SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (ReducedAPI)
open scoped Topology ENat

open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => Vec ℝ

set_option synthInstance.maxSize 2048

@[expose] public section

/-! ## Scalar-at-point notation -/

namespace Scene

variable (s : Scene) (u v : Ground G) (w : Ground X) (dξ : Slots ℝ) (x : V 4)

theorem C_point_pb :
    (s.C u).uncurry = Reduced.constraint (s.env u).uncurry u.uncurry := by
  funext z
  rw [Reduced.constraint, ← Ground.uncurry_j1]
  rfl

theorem F_point_pb :
    (s.F u).uncurry x =
      Reduced.form.resid ((s.env u).uncurry x, j2 u.uncurry x) := by
  rw [← Ground.uncurry_j2]
  rfl

theorem dCξ_point_pb :
    (s.dCξ u v dξ).uncurry =
      Reduced.dConstraint (s.env u).uncurry u.uncurry (s.denvξ u v dξ).uncurry v.uncurry := by
  funext z
  rw [Reduced.dConstraint, ← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

theorem dFξ_point_pb :
    (s.dFξ u v dξ).uncurry x =
      fderiv ℝ Reduced.form.resid ((s.env u).uncurry x, j2 u.uncurry x)
        ((s.denvξ u v dξ).uncurry x, j2 v.uncurry x) := by
  rw [← Ground.uncurry_j2, ← Ground.uncurry_j2]
  rfl

theorem D_point_pb :
    (s.D u v).uncurry x =
      Reduced.D ((s.env u).uncurry x, j1 u.uncurry x) (j1 v.uncurry x) := by
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

theorem J_point_pb :
    (s.J u w).uncurry =
      fun z => Reduced.J ((s.env u).uncurry z, j1 u.uncurry z) (j1 w.uncurry z) := by
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

theorem aux_point_pb (a : Aux) :
    (s.aux a u w).uncurry x =
      (a.wave ((s.env u).uncurry x, j1 u.uncurry x)).resid (j2 w.uncurry x) +
        ((s.auxDelay a u).act w).uncurry x := by
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j2]
  rfl

end Scene

theorem NE_point_pb (u v : Ground G) (x : V 4) :
    (NE u v).uncurry x = Reduced.normE (u.uncurry x) *ᵥ v.uncurry x := rfl

/-! ## Sensor stress matching -/

namespace Scene

def returnC (s : Scene) (w : Ground X) : Ground G :=
  push s.setup.span s.setup.nc s.setup.sendC (s.setup.readC w)

def raisedReturnC (s : Scene) (u : Ground G) (w : Ground X) : Ground G :=
  fun t x => Reduced.sendRaise (u t x) (s.returnC w t x)

theorem raisedReturnC_uncurry (s : Scene) (u : Ground G) (w : Ground X) :
    (s.raisedReturnC u w).uncurry = fun z =>
      Reduced.sendRaise (u.uncurry z) ((s.returnC w).uncurry z) := rfl

theorem returnC_zero (s : Scene) {w : Ground X}
    (hz : ∀ z ∈ s.setup.sensors, w.uncurry z = 0) :
    s.returnC w = 0 := by
  have e : s.setup.readC w = s.setup.readC 0 :=
    funext fun _ => s.setup.readC_congr (fun z h => hz z h.2)
  have f := s.setup.readC_smul 0 w
  rw [zero_smul, zero_smul] at f
  funext t y
  simp only [returnC, e, f, push, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

theorem B_point_pb (s : Scene) (u : Ground G) (w : Ground X) (x : V 4) :
    (s.B u w).uncurry x =
      Reduced.B ((s.env u).uncurry x, u.uncurry x) (j1 w.uncurry x) +
        (s.raisedReturnC u w).uncurry x := by
  rw [← Ground.uncurry_j1]
  rfl

end Scene

variable {s : Scene} {u : Ground G} {x : V 4}

namespace Shape

variable {k : ℕ∞} (h : Shape k s)
include h

theorem signals_C (u) : (s.signals u).c = s.setup.readC (s.C u) :=
  funext fun _ => s.setup.readC_congr (fun z hz =>
    congrFun (h.Cfull_first orthodox u hz.1.1).symm (sp z))

theorem dsignals_C (u v dξ) : (s.dsignalsξ u v dξ).c = s.setup.readC (s.dC u v) :=
  funext fun _ => s.setup.readC_congr (fun z hz =>
    congrFun (h.dCfullξ_first orthodox u v 0 hz.1.1).symm (sp z))

theorem pair_signals (u x) :
    (s.actStress (s.signals u)).uncurry x =
      ((s.alloc (s.output u)).uncurry x, -(s.returnC (s.C u)).uncurry x) := by
  unfold Scene.actStress
  rw [h.signals_C]
  rfl

theorem pair_dsignals (u v dξ x) :
    (s.actStress (s.dsignalsξ u v dξ)).uncurry x =
      ((s.alloc (s.setup.readA v + dξ)).uncurry x, -(s.returnC (s.dC u v)).uncurry x) := by
  unfold Scene.actStress
  rw [h.dsignals_C]
  rfl

theorem stress_signals (u : Ground G) (x) :
    Reduced.loadT (u.uncurry x) ((s.actStress (s.signals u)).uncurry x) =
      -(s.raisedReturnC u (s.C u)).uncurry x + (s.alloc (s.output u)).uncurry x := by
  rw [h.pair_signals, Reduced.loadT_apply]
  simp only [map_neg]
  exact add_comm ..

theorem stress_dsignals (u : Ground G) (v dξ x) :
    Reduced.loadT (u.uncurry x) ((s.actStress (s.dsignalsξ u v dξ)).uncurry x) =
      -(s.raisedReturnC u (s.dC u v)).uncurry x + (s.alloc (s.setup.readA v + dξ)).uncurry x := by
  rw [h.pair_dsignals, Reduced.loadT_apply]
  simp only [map_neg]
  exact add_comm ..

theorem returnC (w) : Profile k (s.returnC w) :=
  let ⟨_, hp, ht⟩ := h.timed
  Profile.push h.smooth.setup.sendC ht.setup.sendC h.span_pos hp _ _

end Shape

/-! ## Matching the actuated parameters -/

namespace Scene

def actedS (s : Scene) (u : Ground G) : Ground PDE.Ein.Settings :=
  s.setup.localS + s.actS (s.signals u)

private theorem cell_env (h : Shape 1 s) (u x) :
    (s.env u).uncurry x =
      (j1 (s.actedS u).uncurry x, j1 (s.paint.dell + s.actDell (s.signals u)).uncurry x,
       (s.actStress (s.signals u)).uncurry x, s.paint.lam.uncurry x) := by
  rw [← Ground.uncurry_j1, ← Ground.uncurry_j1]
  exact orthodox.env_components u h _ _

theorem Tint.params {σ Λ} (h : s.Tint σ Λ u x) :
    (s.env u).uncurry =ᶠ[𝓝 x]
      Reduced.params (s.actedS u).uncurry σ (s.actStress (s.signals u)).uncurry Λ := by
  filter_upwards [h.scale, h.potential] with y hy hy'
  have e := cell_env (h.shape.of_le (by decide)) u y
  rw [e] at hy hy' ⊢
  exact Prod.ext rfl (Prod.ext hy (Prod.ext rfl hy'))

variable {c : Cyl.Ch}

private theorem actDell_zero (h : s.paint = Paint.basic c.sgn) (m) :
    s.actDell m = 0 := by
  rw [actDell, h]
  funext t
  exact smul_zero _

theorem params_basic (h : Shape 4 s) (hp : s.paint = Paint.basic c.sgn) (u) :
    (s.env u).uncurry =
      Reduced.params (s.actedS u).uncurry (seam c) (s.actStress (s.signals u)).uncurry 0 := by
  funext y
  rw [cell_env (h.of_le (by decide)), actDell_zero hp, add_zero, hp, Reduced.params,
    funext (grad_seam c), zero_mul]
  rfl

private theorem desk_tint (h : s.Desk c u x) : s.Tint (seam c) 0 u x := by
  refine ⟨h.shape, h.cd, h.good, seam_cd c, ?_, ?_⟩ <;>
    rw [params_basic h.shape h.paint] <;> exact .of_forall fun _ => rfl

private theorem basic_act (h : Shape 1 s) (hp : s.paint = Paint.basic c.sgn) (m x) :
    (s.act m).uncurry x = ((s.actS m).j1.uncurry x, 0, (s.actStress m).uncurry x, 0) := by
  unfold Ground.uncurry
  rw [h.act_components, actDell_zero hp]
  have e : (0 : Ground X).j1.uncurry x = 0 := by
    rw [Ground.uncurry_j1]
    exact Prod.ext rfl (funext fun _ => pd_zero)
  exact Prod.ext rfl (Prod.ext e rfl)

private theorem basic_pulse (h : Shape 1 s) (hp : s.paint = Paint.basic c.sgn) (m x) :
    (s.act m).uncurry x =
      Reduced.pulse ((s.actX m).j1.uncurry x) ((s.actStress m).uncurry x) :=
  (basic_act h hp m x).trans (Prod.ext (h.j1_actS m _ _) rfl)

private theorem Desk.dparams (h : s.Desk c u x) (v dξ) :
    (s.denvξ u v dξ).uncurry =
      Reduced.params (s.actS (s.dsignalsξ u v dξ)).uncurry 0
        (s.actStress (s.dsignalsξ u v dξ)).uncurry 0 := by
  funext y
  refine (basic_act (h.shape.of_le (by decide)) h.paint (s.dsignalsξ u v dξ) y).trans ?_
  rw [Ground.uncurry_j1]
  have e := congrFun Reduced.params_zero y
  exact Prod.ext rfl (Prod.ext (congrArg (fun b => b.2.1) e.symm)
    (Prod.ext rfl (zero_mul _).symm))

end Scene

theorem Shape.actedS {k} (h : Shape k s) (u) : Profile k (s.actedS u) :=
  h.smooth.setup.localS.add (h.actS _)

/-! ## Delayed terms after normalization -/

namespace Aux

-- As for the metric delay in WiringAct, expand the jet input.

theorem dot_xScan (z q j) : Delay.dot (xScan z q) j = q ⬝ᵥ Reduced.J z j := by
  have e : j = ∑ k, j.1 k • ((Pi.single k 1, 0) : Jet1 X) +
      ∑ i, ∑ k, j.2 i k • ((0, Pi.single i (Pi.single k 1)) : Jet1 X) := by
    apply Prod.ext
    · funext k
      simp [Prod.fst_sum, Pi.single_apply]
    · funext i k
      simp [Prod.snd_sum, Pi.single_apply, apply_ite]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul, dotProduct_add, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, mul_comm _ (_ ⬝ᵥ _)]
  rfl

end Aux

namespace Scene

theorem aux_readings_x (s : Scene) (u w) :
    (s.auxDelay .x u).readings w = s.setup.readX (s.J u w) :=
  funext fun _ => funext fun _ => sample_congr fun _ _ _ _ => Aux.dot_xScan ..

theorem aux_readings_c (s : Scene) (u w) :
    (s.auxDelay .c u).readings w = s.setup.readC w := by
  have e (a : X) (j : Jet1 X) : Delay.dot (a, 0) j = a ⬝ᵥ j.1 := by simp [Delay.dot]
  exact funext fun _ => funext fun _ => sample_congr fun _ _ _ _ => e ..

private theorem nx_delay (s : Scene) (hg : Reduced.Good (u.uncurry x)) (w) :
    Reduced.normX (u.uncurry x) *ᵥ ((s.auxDelay .x u).act w).uncurry x =
      (push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX (s.J u w))).uncurry x := by
  rw [Delay.act, aux_readings_x]
  unfold Ground.uncurry push
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.mulVec_smul]
  exact congrArg (_ • ·) (mv_inv hg.normX_det _)

private theorem nc_delay (h : Shape 1 s) (hg : Reduced.Good (u.uncurry x))
    (hu : DifferentiableAt ℝ u.uncurry x) (w) :
    Reduced.normC (u.uncurry x) *ᵥ ((s.auxDelay .c u).act w).uncurry x =
      (s.D u (s.raisedReturnC u w)).uncurry x := by
  obtain ⟨_, hp, ht⟩ := h.timed
  rw [Delay.act, aux_readings_c, D_point_pb, raisedReturnC_uncurry,
    ← Aux.raiseJ_j1 hu hg ((h.returnC w).cd.differentiable (by decide) x),
    ← Ground.uncurry_j1, ← Ground.uncurry_j1, returnC,
    Profile.j1_push _ h.smooth.setup.sendC ht.setup.sendC h.span_pos hp]
  unfold Ground.uncurry push
  rw [Matrix.mulVec_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.mulVec_smul, map_smul, map_smul]
  exact congrArg (_ • ·) (mv_inv hg.normC_det _)

private theorem nc_glue (h : Shape 1 s) (hg : Reduced.Good (u.uncurry x))
    (hu : ContDiffAt ℝ 1 u.uncurry x) (w : Ground X)
    {f : V 4 → G}
    (e : Reduced.normC (u.uncurry x) *ᵥ
        (Reduced.cw ((s.env u).uncurry x, j1 u.uncurry x)).resid (j2 w.uncurry x) =
      Reduced.D ((s.env u).uncurry x, j1 u.uncurry x) (j1 f x))
    (hf : ContDiffAt ℝ 1 f x)
    {g : Ground G} (he : ∀ y, g.uncurry y = f y + (s.raisedReturnC u w).uncurry y) :
    (NC u (s.aux .c u w)).uncurry x = (s.D u g).uncurry x := by
  have hr : ContDiffAt ℝ 1 (s.raisedReturnC u w).uncurry x :=
    (Reduced.sendRaise_cd hu hg).clm_apply
      ((h.returnC w).cd.contDiffAt.of_le (by decide))
  have egg : g.uncurry = f + (s.raisedReturnC u w).uncurry := funext he
  change Reduced.normC (u.uncurry x) *ᵥ (s.aux .c u w).uncurry x = _
  rw [aux_point_pb, Aux.wave, Matrix.mulVec_add, e, nc_delay h hg (hu.differentiableAt one_ne_zero),
    D_point_pb, D_point_pb, egg,
    j1_add (hf.differentiableAt one_ne_zero) (hr.differentiableAt one_ne_zero), map_add]

/-! ## Physical interpretation, nonlinear equation and propagation -/

private theorem ward_proof [ReducedAPI] {σ Λ} (h : Shape 4 s)
    (hp : (s.env u).uncurry =ᶠ[𝓝 x]
      Reduced.params (s.actedS u).uncurry σ (s.actStress (s.signals u)).uncurry Λ)
    (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u.uncurry x)
    (hg : Reduced.Good (u.uncurry x)) :
    (NE u (s.F u)).uncurry x =
      ein Λ (j2 (fun y => Reduced.phys (σ y) (u.uncurry y)) x) +
      (s.B u (s.C u)).uncurry x - (s.alloc (s.output u)).uncurry x := by
  rw [NE_point_pb, F_point_pb, Reduced.ward hp
      ((h.actedS u).cd.contDiffAt.of_le (by decide)) hσ hu hg,
    ← C_point_pb, h.stress_signals, B_point_pb,
    sub_add_eq_sub_sub, sub_neg_eq_add, add_assoc]

theorem ward_two [ReducedAPI] {c : Cyl.Ch}
    (h : Shape 4 s) (hp : s.paint = Paint.basic c.sgn)
    (hu : ContDiffAt ℝ 2 u.uncurry x) (hg : Reduced.Good (u.uncurry x)) :
    (NE u (s.F u)).uncurry x = weft c u x +
      (s.B u (s.C u)).uncurry x - (s.alloc (s.output u)).uncurry x := by
  unfold weft
  exact ward_proof h (Filter.EventuallyEq.of_eq (params_basic h hp u)) (seam_cd c) hu hg

namespace Tint

variable {σ : V 4 → ℝ} {Λ : ℝ} (h : s.Tint σ Λ u x)
include h

private theorem regS : ContDiffAt ℝ 2 (s.actedS u).uncurry x :=
  ((h.shape.actedS u).cd.contDiffAt).of_le (by decide)

private theorem regEnv : ContDiffAt ℝ 1 (s.env u).uncurry x :=
  ((h.shape.of_le (by decide)).env (k := 1) orthodox u).cd.contDiffAt

private theorem dell :
    ((s.env u).uncurry x).2.1.1 = grad σ x :=
  congrArg Prod.fst h.scale.self_of_nhds

private theorem D_phys (v) :
    (s.D u v).uncurry x =
      dvg (j1 (fun y => Reduced.phys (σ y) (u.uncurry y)) x) (j1 v.uncurry x) := by
  rw [D_point_pb]
  exact Reduced.D_phys (h.cd.differentiableAt (by decide))
    (h.smooth.differentiableAt (by decide)) h.dell _

variable [ReducedAPI]

private theorem nc_B {w : Ground X} (hw : ContDiffAt ℝ 2 w.uncurry x) :
    (NC u (s.aux .c u w)).uncurry x = (s.D u (s.B u w)).uncurry x := by
  have hu : ContDiffAt ℝ 1 u.uncurry x := h.cd.of_le (by decide)
  have e := Reduced.DB h.params (h.regS.of_le (by decide))
    (h.smooth.of_le (by decide)) hu h.good hw
  exact nc_glue (h.shape.of_le (by decide)) h.good hu w e.symm
    ((Reduced.B_cd (h.regEnv.prodMk hu) h.good).clm_apply (j1_cd hw le_rfl))
    (B_point_pb s u w)

private theorem Cward_proof :
    (NC u (s.aux .c u (s.C u))).uncurry x =
      (s.D u (NE u (s.F u) + s.alloc (s.output u))).uncurry x := by
  have e := Reduced.propagate h.params h.regS h.smooth h.cd h.good
  rw [← C_point_pb] at e
  have hu : ContDiffAt ℝ 1 u.uncurry x := h.cd.of_le (by decide)
  refine nc_glue (h.shape.of_le (by decide)) h.good hu _ e ?_ (fun y => ?_)
  · exact ((Reduced.normE_cd (n := 1) (h.cd.of_le (by decide)) h.good).matrix_mulVec
      (Reduced.form_resid_cd (h.regEnv.prodMk (j2_cd h.cd le_rfl)) h.good)).add
      ((Reduced.loadT_cd hu h.good).clm_apply
        ((h.shape.actStress _).cd.contDiffAt.of_le (by decide)))
  · change (NE u (s.F u)).uncurry y + (s.alloc (s.output u)).uncurry y = _
    rw [NE_point_pb, F_point_pb, h.shape.stress_signals, add_assoc,
      add_right_comm (-_), neg_add_cancel, zero_add]

end Tint

/-! ## Linearized Ward identity -/

namespace Desk

variable {c : Cyl.Ch} (h : s.Desk c u x)
include h

theorem ward_near : ∀ᶠ y in 𝓝 x, s.Desk c u y := by
  filter_upwards [h.cd.eventually (by decide),
    h.cd.continuousAt (Reduced.isOpen_good.mem_nhds h.good)] with y hy hy'
  exact ⟨h.shape, h.paint, hy, hy'⟩

omit h in
private theorem dC_split_aux {z : Reduced.Param × Jet1 G} (hg : Reduced.Good z.2.1)
    (b t j) :
    fderiv ℝ Reduced.C z (Reduced.pulse b t, j) =
      fderiv ℝ Reduced.C z (0, j) + b.1 := by
  rw [← Reduced.fderiv_C_pulse hg b t, ← map_add, Prod.mk_add_mk, zero_add, add_zero]

private theorem dC_split (v dξ) :
    (s.dCξ u v dξ).uncurry x =
      fderiv ℝ Reduced.C ((s.env u).uncurry x, j1 u.uncurry x) (0, j1 v.uncurry x) +
      (push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX v)).uncurry x := by
  have he := basic_pulse (h.shape.of_le (by decide)) h.paint (s.dsignalsξ u v dξ) x
  change (s.denvξ u v dξ).uncurry x = _ at he
  rw [dCξ_point_pb, Reduced.dConstraint, he]
  exact dC_split_aux h.good _ _ _

private theorem dC_split_zero (v) :
    (s.dC u v).uncurry x =
      fderiv ℝ Reduced.C ((s.env u).uncurry x, j1 u.uncurry x) (0, j1 v.uncurry x) +
      (push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX v)).uncurry x :=
  h.dC_split v 0

private theorem dC_split_state (v) :
    (s.dC u v).uncurry x =
      fderiv ℝ Reduced.C ((s.auxState u).uncurry x) (0, v.j1.uncurry x) +
      (push s.setup.span s.setup.nx s.setup.sendX (s.setup.readX v)).uncurry x := by
  rw [h.dC_split_zero, ← Ground.uncurry_j1, ← Ground.uncurry_j1]
  rfl

theorem allocator_blind (v dξ) :
    (s.dCξ u v dξ).uncurry =ᶠ[𝓝 x] (s.dC u v).uncurry :=
  h.ward_near.mono fun _ hy => (hy.dC_split _ _).trans (hy.dC_split_zero v).symm

private theorem dward_proof [ReducedAPI]
    {v : Ground G} (hv : ContDiffAt ℝ 2 v.uncurry x) (dξ)
    (hc : (s.C u).j1.uncurry x = 0) (hf : (s.F u).uncurry x = 0)
    (hz : ∀ z ∈ s.setup.sensors, (s.C u).uncurry z = 0) :
    (NE u (s.dFξ u v dξ)).uncurry x =
      dWeft c u v x + (s.B u (s.dC u v)).uncurry x -
      (s.alloc (s.setup.readA v + dξ)).uncurry x := by
  have ht := desk_tint h
  have e := Reduced.dWard ht.params (ht.regS.of_le (by decide))
    (seam_cd c) (h.cd.of_le (by decide)) h.good
    (Filter.EventuallyEq.of_eq (h.dparams v dξ))
    ((h.shape.actS _).cd.contDiffAt.of_le (by decide)) hv
  rw [Ground.uncurry_j1, C_point_pb] at hc
  rw [← F_point_pb, hf, Matrix.mulVec_zero, zero_add, hc, map_zero, zero_add,
    ← dCξ_point_pb, j1_congr (h.allocator_blind _ _)] at e
  have dz : fderiv ℝ Reduced.loadT (u.uncurry x) (v.uncurry x)
      ((s.actStress (s.signals u)).uncurry x) = 0 := by
    rw [Reduced.fderiv_loadT h.good, h.shape.pair_signals, returnC_zero s hz]
    change fderiv ℝ Reduced.sendRaise _ _ (-0) = 0
    rw [neg_zero, map_zero]
  rw [NE_point_pb, dFξ_point_pb, e, dz, zero_add,
    h.shape.stress_dsignals, B_point_pb, sub_add_eq_sub_sub, sub_neg_eq_add, add_assoc]
  unfold dWeft
  rfl

/-! ## X interpretation -/

private theorem drape_proof (w) :
    (s.J u w).uncurry x = drape c u w x := by
  rw [eq_drape_iff _ h.good, dGland, J_point_pb]
  exact Reduced.J_phys (h.cd.differentiableAt (by decide))
    ((seam_cd (n := 1) c).differentiableAt one_ne_zero) (desk_tint h).dell h.good _

variable [ReducedAPI]

omit h [ReducedAPI] in
private theorem fderiv_null {f : V 4 → X} (hf : j1 f x = 0) (v) :
    fderiv ℝ f x v = 0 := by
  have e (i) : pd i f x = 0 := congrArg (fun j => j.2 i) hf
  simp only [fderiv_apply_eq_sum_pd, e, smul_zero, Finset.sum_const_zero]

private theorem aux_x_proof
    {w : Ground X} (hw : ContDiffAt ℝ 2 w.uncurry x)
    (hc : (s.C u).j1.uncurry x = 0) :
    (NX u (s.aux .x u w)).uncurry x = (s.dC u (s.J u w)).uncurry x := by
  have ht := desk_tint h
  have e := Reduced.CJ ht.params (ht.regS.of_le (by decide)) (seam_cd c)
    (h.cd.of_le (by decide)) h.good hw
  rw [Ground.uncurry_j1, C_point_pb] at hc
  rw [fderiv_null hc, add_zero, ← J_point_pb] at e
  change Reduced.normX (u.uncurry x) *ᵥ (s.aux .x u w).uncurry x = _
  rw [aux_point_pb, Aux.wave, Matrix.mulVec_add, nx_delay s h.good, h.dC_split_zero, e]

private theorem aux_x'_proof
    {w : Ground X} (hw : ContDiffAt ℝ 2 w.uncurry x)
    (hc : (s.C u).j1.uncurry x = 0)
    (hs : ∀ y ∈ s.setup.sensors, s.Desk c u y) :
    (NX u (s.aux .x u w)).uncurry x =
      (s.dC u (Ground.curry (drape c u w))).uncurry x := by
  have e : (s.J u w).uncurry =ᶠ[𝓝 x] drape c u w :=
    h.ward_near.mono fun _ hy => hy.drape_proof w
  have r : s.setup.readX (s.J u w) = s.setup.readX (Ground.curry (drape c u w)) := by
    funext n
    apply Setup.readX_congr
    rw [Ground.uncurry_curry]
    exact fun _ hy => (hs _ hy.2).drape_proof w
  rw [h.aux_x_proof hw hc, h.dC_split_zero, h.dC_split_zero,
    j1_congr e, Ground.uncurry_curry, r]

end Desk

private theorem D_proof {c} (h : s.Desk c u x) (f) :
    (s.D u f).uncurry x = rip c u f x := by
  rw [rip, (desk_tint h).D_phys]; rfl

end Scene

open Scene

theorem makeWardAPI [ReducedAPI] : WardAPI where
  ward h := ward_proof h.shape h.params (h.smooth.of_le (by decide))
    (h.cd.of_le (by decide)) h.good
  Cward h := h.Cward_proof
  tint := desk_tint
  D_eq := D_proof
  J_eq := Desk.drape_proof
  dC_eq := Desk.dC_split_state
  dward h := h.dward_proof
  aux_c h _ hw := by rw [(desk_tint h).nc_B hw, D_proof h]
  aux_x h := h.aux_x_proof
  aux_x' h := h.aux_x'_proof

end

open _root_.Set _root_.Matrix EAlg.Reduced SmoothBranching.World
open scoped _root_.ContDiff

/-! ## Commuting variation with jets

Mixed derivatives for families depending on one real parameter;
similar to the parametric jet calculation with a curve in parameter
space in Frame/Tape. Here we can just apply the chain rule on jets.
-/

theorem cd_comp {B E F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n x y} {f : B → E} {g : E → F}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g y) (h : f x = y) :
    ContDiffAt ℝ n (g ∘ f) x := by
  subst y
  exact hg.comp x hf

section Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : V 4} {f : ℝ → V 4 → E} {q r : V 4 → E}

theorem commute_one
    (hc : ContDiffAt ℝ 2 (Function.uncurry f) (0, x))
    (h : ∀ᶠ y in 𝓝 x, Varies (fun t => f t y) (q y) (r y)) :
    Varies (fun t => j1 (f t) x) (j1 q x) (j1 r x) := by
  have e : (fun y => fderiv ℝ (Function.uncurry f) (0, y) (1, 0)) =ᶠ[𝓝 x] r := by
    have ht : Tendsto (fun y => ((0:ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h, ht.eventually (hc.eventually (by decide))] with y hy hc'
    have inV : Varies (fun t : ℝ => (t, y)) (0, y) (1, 0) :=
      ⟨rfl, (hasDerivAt_id' _).prodMk (hasDerivAt_const ..)⟩
    exact (inV.map (hc'.differentiableAt (by decide))).unique hy
  let p (t : ℝ) (y : V 4) := (t, y)
  let v (_ : V 4) : ℝ × V 4 := (1, 0)
  have hp (t) : DifferentiableAt ℝ (p t) x :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hv : DifferentiableAt ℝ v x := differentiableAt_const _
  have hi : Varies (fun t => j1 (p t) x) (j1 (p 0) x) (j1 v x) :=
    Varies.j1_line_of_eventuallyEq (hp 0) hv fun t => .of_forall fun y => by
      simp [p, v]
  have e' : f 0 =ᶠ[𝓝 x] q := h.mono fun _ hy => hy.value
  rw [← j1_congr e, ← j1_congr e']
  exact hi.j1_map (.of_forall hp) (hp 0) hv hc

theorem commute_two
    (hc : ContDiffAt ℝ 3 (Function.uncurry f) (0, x))
    (h : ∀ᶠ y in 𝓝 x, Varies (fun t => f t y) (q y) (r y)) :
    Varies (fun t => j2 (f t) x) (j2 q x) (j2 r x) := by
  have h1 : ∀ᶠ y in 𝓝 x, Varies (fun t => j1 (f t) y) (j1 q y) (j1 r y) := by
    have ht : Tendsto (fun y => ((0:ℝ), y)) (𝓝 x) (𝓝 (0, x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h.eventually_nhds, ht.eventually (hc.eventually (by decide))]
      with y hy hc'
    exact commute_one (hc'.of_le (by decide)) hy
  refine h1.self_of_nhds.prodMk (Varies.pi fun i => Varies.pi fun j => ?_)
  have hc' : ContDiffAt ℝ 2 (Function.uncurry (fun t => pd j (f t))) (0, x) := by
    have hd : ContDiffAt ℝ 2 (fun z : ℝ × V 4 => fderiv ℝ (f z.1) z.2) (0, x) := by
      refine ContDiffAt.fderiv (𝕜 := ℝ) (f := fun z : ℝ × V 4 => f z.1)
        (g := Prod.snd) (m := 2) (n := 3) ?_ contDiffAt_snd le_rfl
      have hi : ContDiffAt ℝ 3 (fun p : (ℝ × V 4) × V 4 => (p.1.1, p.2)) ((0,x),x) :=
        contDiffAt_fst.fst.prodMk contDiffAt_snd
      exact without_expected_type cd_comp hi hc rfl
    exact hd.clm_apply contDiffAt_const
  exact (commute_one (q := pd j q) (r := pd j r) hc'
    (h1.mono fun _ hy => hy.snd.apply j)).snd.apply i

end Mixed

/-! ## Switching through a portal -/

variable {i e : Setup} {u v du : Ground G} {z : V 4}

theorem dAcross_val (u du : Ground G) (z) :
    (dAcross u du).uncurry z =
      fderiv ℝ (pass z) (u.uncurry (switchF z)) (du.uncurry (switchF z)) := by
  simp only [Ground.uncurry, dAcross, tx_sp]

theorem across_val (u : Ground G) (z) :
    (across u).uncurry z = pass z (u.uncurry (switchF z)) := by
  simp only [Ground.uncurry, across, tx_sp]

structure Transition (u : Ground G) (z : V 4) : Prop where
  reg : ContDiffAt ℝ 3 u.uncurry (switchF z)
  portal : Portal z (u.uncurry (switchF z))

theorem switch_cd (z) : ContDiffAt ℝ 3 switchF z :=
  contDiff_switchF.contDiffAt.of_le (by decide)

namespace Transition

variable (h : Transition u z)
include h

theorem goodI : Good (u.uncurry (switchF z)) := h.portal.good

theorem goodE : Good ((across u).uncurry z) := by
  rw [across_val]
  exact h.portal.good_pass

theorem inner_cd :
    ContDiffAt ℝ 3 (fun y => (y, u.uncurry (switchF y))) z :=
  contDiffAt_id.prodMk (h.reg.fun_comp z (switch_cd _))

theorem near_portal : ∀ᶠ y in 𝓝 z, Portal y (u.uncurry (switchF y)) :=
  h.inner_cd.continuousAt.eventually h.portal.eventually

theorem across_cd : ContDiffAt ℝ 3 (across u).uncurry z := by
  rw [funext (across_val u)]
  exact without_expected_type cd_comp h.inner_cd (h.portal.pass_cd.of_le (by decide)) rfl

theorem across_pull :
    (fun y => mat (gland .e (across u) y)) =ᶠ[𝓝 z]
      Coord.pullback switchF (fun y => mat (gland .i u y)) := by
  filter_upwards [h.near_portal] with y hy
  rw [across_gland hy.sliced, mat_pullMat]
  rfl

end Transition

def along (u du : Ground G) (t : ℝ) : Ground G := u + t • du

theorem along_zero (u du) : along u du 0 = u := by simp [along]

namespace Transition

variable (h : Transition u z)
include h

theorem persists (hd : ContDiffAt ℝ 3 du.uncurry (switchF z)) :
    ∀ᶠ t in 𝓝 (0:ℝ), Transition (along u du t) z :=
  ((tendsto_const_nhds.prodMk_nhds
    (Varies.line (u.uncurry (switchF z)) (du.uncurry (switchF z))).tendsto).eventually
      h.portal.eventually).mono fun t ht =>
    ⟨h.reg.add (hd.const_smul t), ht⟩

theorem joint (hd : ContDiffAt ℝ 3 du.uncurry (switchF z)) :
    ContDiffAt ℝ 3 (fun p => (across (along u du p.1)).uncurry p.2) (0, z) := by
  have hs : ContDiffAt ℝ 3 (fun p : ℝ × V 4 => switchF p.2) (0, z) :=
    (switch_cd z).fun_comp _ contDiffAt_snd
  have hi := contDiffAt_snd.prodMk
    ((cd_comp hs h.reg rfl).add (contDiffAt_fst.smul (cd_comp hs hd rfl)))
  simp only [across_val]
  exact without_expected_type cd_comp hi (h.portal.pass_cd.of_le (by decide)) (by simp)

theorem across_var (hd : ContDiffAt ℝ 3 du.uncurry (switchF z)) :
    Varies (fun t => j2 (across (along u du t)).uncurry z)
      (j2 (across u).uncurry z) (j2 (dAcross u du).uncurry z) := by
  refine commute_two (h.joint hd) ?_
  filter_upwards [h.near_portal] with y hy
  have hi : ContDiffAt ℝ ∞ (fun q : G => (y, q)) (u.uncurry (switchF y)) :=
    contDiffAt_const.prodMk contDiffAt_id
  have hp : ContDiffAt ℝ ∞ (pass y) (u.uncurry (switchF y)) :=
    without_expected_type cd_comp hi hy.pass_cd rfl
  simp only [across_val, dAcross_val]
  exact (Varies.line _ _).map (hp.differentiableAt (by decide))

theorem dAcross_cd (hd : ContDiffAt ℝ 3 du.uncurry (switchF z)) :
    ContDiffAt ℝ 3 (dAcross u du).uncurry z := by
  rw [funext (dAcross_val u du)]
  have hf : ContDiffAt ℝ 3 (fun y => fderiv ℝ (pass y) (u.uncurry (switchF y))) z :=
    h.portal.pass_cd.fderiv (h.reg.fun_comp z (switch_cd z)) (by decide)
  exact hf.clm_apply (hd.fun_comp z (switch_cd z))

end Transition

theorem envBase_basic {s : Scene} {c : Cyl.Ch} (h : s.paint = Paint.basic c.sgn) :
    s.envBase.uncurry = params s.setup.localS.uncurry (seam c) 0 0 := by
  funext y
  change (s.setup.localS.j1.uncurry y, s.paint.dell.j1.uncurry y, _, _) = _
  rw [Ground.uncurry_j1, Ground.uncurry_j1, params, funext (grad_seam c), h, zero_mul]
  rfl

/-! ## Convert the residuals -/

theorem Transition.resid [ReducedAPI] (h : Transition u z)
    (hi : ContDiffAt ℝ 2 i.localS.uncurry (switchF z))
    (he : e.localS.uncurry =ᶠ[𝓝 z] pullSettings switchF i.localS.uncurry) :
    form.resid ((e.expand 0).envBase.uncurry z, (across u).j2.uncurry z) =
      passMat z (u.uncurry (switchF z)) *ᵥ
        form.resid (i.shrink.envBase.uncurry (switchF z), u.j2.uncurry (switchF z)) := by
  have eq := resid_pull (switch_cd z) h.portal.det_jac (hi.of_le (by decide)) he
    (seam_cd .i) (h.reg.of_le (by decide)) h.goodI
    (seam_cd .e) (h.across_cd.of_le (by decide)) h.goodE h.across_pull 0
  rw [across_val] at eq
  rw [Ground.uncurry_j2, Ground.uncurry_j2,
    envBase_basic (s := i.shrink) (c := .i) rfl,
    envBase_basic (s := e.expand 0) (c := .e) rfl]
  exact eq

theorem varies_resid (p : Param) {f : ℝ → Jet2 G} {q r} (hv : Varies f q r)
    (hg : Good q.1.1) :
    Varies (fun t => form.resid (p, f t)) (form.resid (p, q)) ((form.lin (p, q)).resid r) := by
  rw [lin_resid hg]
  exact ((Varies.const p).prodMk hv).map (resid_diff hg)

theorem Transition.along_j2 (h : Transition u z) (hd : ContDiffAt ℝ 3 du.uncurry (switchF z)) :
    Varies (fun t => j2 (along u du t).uncurry (switchF z))
      (j2 u.uncurry (switchF z)) (j2 du.uncurry (switchF z)) :=
  (Varies.line ..).congr (.of_forall fun t =>
    (j2_line (h.reg.of_le (by decide)) (hd.of_le (by decide)) t).symm)

public theorem makeConvertAPI [ReducedAPI] : ConvertAPI where
  pass_resid h hu := Transition.resid ⟨hu, h⟩
  pass_lin {i e z u} h hu hi he {du} hdu hf := by
    simp only [Ground.uncurry_j2] at hf ⊢
    have ht : Transition u z := ⟨hu, h⟩
    have evar := varies_resid ((e.expand 0).envBase.uncurry z) (ht.across_var hdu) ht.goodE
    have mv := ((Varies.const z).prodMk
      (Varies.line (u.uncurry (switchF z)) (du.uncurry (switchF z)))).map
      (h.passMat_cd.differentiableAt (by decide))
    have ivar := mv.mv (varies_resid (i.shrink.envBase.uncurry (switchF z))
      (ht.along_j2 hdu) ht.goodI)
    rw [hf, mulVec_zero, mulVec_zero, zero_add] at ivar
    refine evar.unique (ivar.congr ?_)
    filter_upwards [ht.persists hdu] with t ht'
    have hs := ht'.resid hi he
    rw [Ground.uncurry_j2, Ground.uncurry_j2] at hs
    exact hs.symm

/-! ## Constraint transformation through portal -/

theorem constraint_base [ReducedAPI] {s : Scene} {c : Cyl.Ch}
    (hp : s.paint = Paint.basic c.sgn)
    (hu : ContDiffAt ℝ 3 u.uncurry z) (hg : Good (u.uncurry z)) :
    constraint s.envBase.uncurry u.uncurry z =
      PDE.Ein.C s.setup.localS.uncurry (fun y => mat (gland c u y)) z := by
  rw [constraint, envBase_basic hp]
  exact C_phys rfl rfl ((seam_cd (n := 1) c).differentiableAt one_ne_zero)
    (hu.differentiableAt (by decide)) hg

theorem Transition.constraint_eq [ReducedAPI] (h : Transition u z)
    (he : e.localS.uncurry =ᶠ[𝓝 z] pullSettings switchF i.localS.uncurry) (ξ) :
    constraint (e.expand ξ).envBase.uncurry (across u).uncurry z =
      (jacmat switchF z)ᵀ *ᵥ constraint i.shrink.envBase.uncurry u.uncurry (switchF z) := by
  rw [constraint_base (s := e.expand ξ) (c := .e) rfl h.across_cd h.goodE,
      constraint_base (s := i.shrink) (c := .i) rfl h.reg h.goodI]
  refine (PDE.Ein.C_congr he h.across_pull).trans
    (C_pull ((switch_cd _).of_le (by decide)) h.portal.det_jac ?_ _)
  exact mat_isMetricAt (gland_cd .i (h.reg.of_le (by decide))) (gland_det .i h.goodI)

theorem varies_constraint {f : ℝ → X → G} {u du} (p : X → Param)
    (hv : Varies (fun t => j2 (f t) z) (j2 u z) (j2 du z))
    (hg : Good (u z)) :
    Varies (fun t => constraint p (f t) z) (constraint p u z)
      (dConstraint p u 0 du z) := by
  have hc : ContDiffAt ℝ 1 C (p z, j1 u z) := C_cd contDiffAt_id hg
  exact ((Varies.const _).prodMk hv.fst).map (hc.differentiableAt one_ne_zero)

theorem Transition.dConstraint_eq [ReducedAPI] (h : Transition u z)
    (he : e.localS.uncurry =ᶠ[𝓝 z] pullSettings switchF i.localS.uncurry)
    (hd : ContDiffAt ℝ 3 du.uncurry (switchF z)) (ξ) :
    dConstraint (e.expand ξ).envBase.uncurry (across u).uncurry 0 (dAcross u du).uncurry z =
      (jacmat switchF z)ᵀ *ᵥ
        dConstraint i.shrink.envBase.uncurry u.uncurry 0 du.uncurry (switchF z) := by
  have evar := varies_constraint (e.expand ξ).envBase.uncurry (h.across_var hd) h.goodE
  have ivar := (Varies.const (jacmat switchF z)ᵀ).mv
    (varies_constraint i.shrink.envBase.uncurry (h.along_j2 hd) h.goodI)
  rw [zero_mulVec, zero_add] at ivar
  exact evar.unique (ivar.congr
    ((h.persists hd).mono fun _ ht => (ht.constraint_eq he ξ).symm))

/-! ## Correction term -/

open SmoothBranching.PDE.Ein (symGrad feed)

theorem B_physical (p : Param) (q : G) (σ : ℝ) (j) :
    B (p,q) j = Bfun p.1.1 (phys σ q) j := by
  rw [B_apply]
  simp only [Bfun, phys, dewitt_smul (Real.exp_ne_zero _), map_smul,
    PDE.Ein.feed_smul (Real.exp_pos _)]

theorem ten_pull (S : Mat 4 4) {m} (hm : Matrix.IsSymm m) :
    ten (pull m S) = pullMat S *ᵥ ten m := by
  rw [pullMat_mulVec, mat_ten_of_isSymm hm]; rfl

def pull_cov (a : X → X) (x) := (jacmat switchF x)ᵀ *ᵥ a (switchF x)

theorem B_pull [ReducedAPI] (hz : (jacmat switchF z).det ≠ 0)
    (s) {g : G} (hg : (mat g).det ≠ 0)
    {a} (ha : ContDiffAt ℝ 1 a (switchF z)) :
    Bfun (pullS (jacmat switchF z) (hess switchF z) s)
        (pullMat (jacmat switchF z) *ᵥ g) (j1 (pull_cov a) z) =
      weigh (jacmat switchF z) *ᵥ Bfun s g (j1 a (switchF z)) := by
  have hp : symGrad (j1 (pull_cov a) z).2 -
      feed (pullS (jacmat switchF z) (hess switchF z) s)
        (mat (pullMat (jacmat switchF z) *ᵥ g)) (j1 (pull_cov a) z).1 =
      pull (symGrad (j1 a (switchF z)).2 - feed s (mat g) (j1 a (switchF z)).1)
        (jacmat switchF z) := by
    rw [mat_pullMat]
    exact correction_pull ((switch_cd z).of_le (by decide)) hz (isSymm_mat g) hg
      (ha.differentiableAt one_ne_zero) s
  rw [Bfun, Bfun, hp, ten_pull, dewitt_pullMat hz, mulVec_smul]
  exact (isSymm_symmMat _).sub (PDE.Ein.feed_symm ..)

/-! ## On the overlap -/

structure Silence (s : Scene) (c : Cyl.Ch) (u : Ground G) (z : V 4) : Prop where
  desk : s.Desk c u z
  cube : sp z ∈ cube
  off : z ∉ s.senders

namespace Silence

variable {s : Scene} {c} (h : Silence s c u z)
include h

theorem vanish {E : Type} [Zero E] {f : Ground E} (hf : footprint f ⊆ s.senders) :
    f.uncurry z = 0 :=
  (eventually_zero_of_notMem_footprint h.cube (fun he => h.off (hf he))).eq_of_nhds

theorem env_base : (s.env u).uncurry z = s.envBase.uncurry z :=
  (orthodox.env_outside u h.cube h.off).eq_of_nhds

theorem C_base :
    (s.C u).uncurry z = constraint s.envBase.uncurry u.uncurry z := by
  rw [Scene.C_point_pb, constraint, constraint, h.env_base]

theorem dC_base (v) :
    (s.dC u v).uncurry z = dConstraint s.envBase.uncurry u.uncurry 0 v.uncurry z := by
  have hd : (s.denvξ u v 0).uncurry z = 0 := h.vanish (orthodox.denvξ_subset ..)
  change (s.dCξ u v 0).uncurry z = _
  rw [Scene.dCξ_point_pb, dConstraint, dConstraint, h.env_base, hd]
  rfl

theorem B_base (a) :
    (s.B u a).uncurry z =
      Bfun (s.setup.localS.uncurry z) (gland c u z) (j1 a.uncurry z) := by
  have hz : (s.returnC a).uncurry z = 0 :=
    h.vanish ((footprint_push s.setup.sendC_subset).trans subset_union_left)
  rw [Scene.B_point_pb, Scene.raisedReturnC_uncurry]
  dsimp only
  rw [hz, map_zero, add_zero, h.env_base]
  exact B_physical _ _ _ _

theorem stress [WardAPI] :
    (NE u (s.F u)).uncurry z = weft c u z + (s.B u (s.C u)).uncurry z := by
  have hz : (s.alloc (s.output u)).uncurry z = 0 :=
    h.vanish ((footprint_push s.setup.sendA_subset).trans subset_union_left)
  rw [h.desk.ward, hz, sub_zero]

theorem C_reg : ContDiffAt ℝ 2 (s.C u).uncurry z := by
  rw [Scene.C_point_pb]
  exact C_cd (((h.desk.shape.of_le (by decide)).env (k := 2)
    orthodox u).cd.contDiffAt.prodMk (j1_cd h.desk.cd le_rfl)) h.desk.good

end Silence

theorem Compatible.overlap_pull (hc : Compatible i e) (hz : z ∈ overlap) :
    e.localS.uncurry =ᶠ[𝓝 z] pullSettings switchF i.localS.uncurry := by
  obtain ⟨ε, hε, h⟩ := hc
  have hi : Set.Icc (0.123 - ε) (0.133 + ε) ∈ 𝓝 (radF (sp z)) :=
    Icc_mem_nhds ((sub_lt_self _ hε).trans_le hz.1)
      (hz.2.trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [(continuous_radF.comp continuous_id.sp).continuousAt hi] with y hy
  exact h y hy

/-! ## Closed overlap

For the metric and its variation, closed-overlap compatibility suffices:
we may replace jets there by jets of fields satisfying the overlap condition
on a neighborhood.
-/

structure SilentLap (i e : Setup) (ξ) (u v : Ground G) : Prop where
  compat : Compatible i e
  cuff : Cuff u v
  west {z : V 4} : z ∈ westOverlap → Silence i.shrink .i u z
  east {z : V 4} : z ∈ overlap → Silence (e.expand ξ) .e v z

namespace SilentLap

variable {ξ} (h : SilentLap i e ξ u v)
include h

theorem sliced (hz : z ∈ overlap) : Sliced (switched u z) := by
  have eq := gland_switch_iff.mp (h.cuff hz)
  rw [← eq, met, sliced_decode]
  exact (h.east hz).desk.good

theorem transition (hz : z ∈ overlap) : Transition u z :=
  have hw := (h.west (switchF_overlap hz)).desk
  ⟨hw.cd, hw.good, h.sliced hz⟩

theorem across_eq : EqOn v.uncurry (across u).uncurry overlap :=
  fun _ hz => (gland_across_iff (h.sliced hz)).mp (h.cuff hz)

theorem across_j1 (hz : z ∈ overlap) :
    j1 v.uncurry z = j1 (across u).uncurry z :=
  j1_closure ((h.east hz).desk.cd.of_le (by decide))
    ((h.transition hz).across_cd.of_le (by decide)) (closure_overlap hz) h.across_eq

variable [ReducedAPI]

theorem C_lap : HemOne (i.shrink.C u) ((e.expand ξ).C v) := by
  intro z hz
  rw [(h.east hz).C_base, (h.west (switchF_overlap hz)).C_base,
    ← (h.transition hz).constraint_eq (h.compat.overlap_pull hz) ξ,
    constraint, constraint, h.across_j1 hz]

theorem dC_lap {dv : Ground G}
    (hu : ∀ z ∈ westOverlap, ContDiffAt ℝ 3 du.uncurry z)
    (hv : ∀ z ∈ overlap, ContDiffAt ℝ 3 dv.uncurry z)
    (hd : DCuff u v du dv) :
    HemOne (i.shrink.dC u du) ((e.expand ξ).dC v dv) := by
  have eq : EqOn dv.uncurry (dAcross u du).uncurry overlap := fun _ hz =>
    (dGland_dAcross_iff (h.sliced hz) (h.across_eq hz)).mp (hd hz)
  intro z hz
  have hw := switchF_overlap hz
  have ht := h.transition hz
  have hj := j1_closure ((hv _ hz).of_le (by decide))
    ((ht.dAcross_cd (hu _ hw)).of_le (by decide)) (closure_overlap hz) eq
  rw [(h.east hz).dC_base, (h.west hw).dC_base,
    ← ht.dConstraint_eq (h.compat.overlap_pull hz) (hu _ hw) ξ,
    dConstraint, dConstraint, h.across_j1 hz, hj]

theorem B_lap {a b : Ground X}
    (ha : ∀ z ∈ westOverlap, ContDiffAt ℝ 2 a.uncurry z)
    (hb : ∀ z ∈ overlap, ContDiffAt ℝ 2 b.uncurry z)
    (ab : HemOne a b) :
    Seamless (i.shrink.B u a) ((e.expand ξ).B v b) := by
  intro z hz
  have hw := switchF_overlap hz
  have hw' : ContDiffAt ℝ 1 a.uncurry (switchF z) := (ha _ hw).of_le (by decide)
  have hc : ContDiffAt ℝ 1 (pull_cov a.uncurry) z :=
    ((cd_jac.of_le (by decide)).contDiffAt.matrix_transpose).matrix_mulVec
      (hw'.fun_comp z ((switch_cd z).of_le (by decide)))
  have hj := j1_closure ((hb _ hz).of_le (by decide)) hc (closure_overlap hz)
    (fun _ hy => ab _ hy)
  dsimp only
  rw [(h.east hz).B_base, (h.west hw).B_base, hj, h.cuff hz]
  have eq : (e.expand ξ).setup.localS.uncurry z = _ :=
    (h.compat.overlap_pull hz).eq_of_nhds
  rw [eq]
  exact B_pull (h.transition hz).portal.det_jac _ (gland_det .i (h.west hw).desk.good) hw'

variable [WardAPI] [CovarianceAPI]

theorem F_lap :
    Seamless (NE u (i.shrink.F u)) (NE v ((e.expand ξ).F v)) := by
  intro z hz
  dsimp only
  have hw := switchF_overlap hz
  have hb := h.B_lap (fun _ hw => (h.west hw).C_reg)
    (fun _ he => (h.east he).C_reg) h.C_lap
  rw [(h.east hz).stress, (h.west hw).stress, mulVec_add]
  exact congrArg₂ (· + ·)
    (weft_switch (belt_overlap hz) (closure_overlap hz)
      ((h.west hw).desk.cd.of_le (by decide))
      ((h.east hz).desk.cd.of_le (by decide))
      (h.west hw).desk.good h.cuff) (hb hz)

theorem laws : LapLaws i e ξ u v :=
  ⟨h.C_lap, h.dC_lap, h.B_lap, h.F_lap⟩

end SilentLap

theorem cube_of_west (hz : z ∈ westOverlap) : sp z ∈ cube :=
  Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (norm_le_rad _).trans (hz.2.trans (by norm_num)))

theorem cube_of_overlap (hz : z ∈ overlap) : sp z ∈ cube :=
  Metric.mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact (norm_le_rad _).trans
      (((le_radF_iff (by norm_num) (by norm_num)).mp hz.1).trans (by norm_num [rflip])))

theorem tx_overlap {t x} (h : radF x ∈ Icc 0.123 0.133) : tx t x ∈ overlap := by
  change radF (sp _) ∈ Icc _ _
  rwa [sp_tx]

public theorem makeLapAPI [ReducedAPI] [WardAPI] [CovarianceAPI] [ConvertAPI] :
    LapAPI where
  laps {i e k P} hc hk ξ _ _ hl hu hv hgu hgv := by
    refine SilentLap.laws ⟨hc.compatible, hl, fun {z} hz => ?_, fun {z} hz => ?_⟩
    · refine ⟨⟨hc.west.shape.of_le hk, rfl, hu _ hz, hgu _ hz⟩, cube_of_west hz, ?_⟩
      rw [i.shrink_senders]
      intro hs
      have hp : rad (sp z) < 0.120 := hc.west.supp (.inr hs)
      exact (not_lt_of_ge hz.1) (hp.trans (by norm_num))
    · refine ⟨⟨(hc.east.shape ξ).of_le hk, rfl, hv _ hz, hgv _ hz⟩, cube_of_overlap hz, ?_⟩
      rw [e.expand_senders]
      intro hs
      have hp : 0.138 < radF (sp z) := (hc.east.supp (.inr hs)).1
      exact (not_lt_of_ge hz.2) (lt_trans (by norm_num) hp)
  pass_local {i e} hc hi {u} hu hg ht hf := by
    have po {z} (hz : z ∈ overlap) : Portal z (u.uncurry (switchF z)) :=
      ⟨hg _ (switchF_overlap hz), ht.sliced _ hz⟩
    have zero {z} (hz : z ∈ westOverlap) :
        form.resid (i.shrink.envBase.uncurry z, u.j2.uncurry z) = 0 :=
      hf _ _ hz
    constructor
    · intro t x hx
      have hz : tx t x ∈ overlap := tx_overlap hx
      have hw := switchF_overlap hz
      have eq := (po hz).pass_resid (hu _ hw) (hi _ hw) (hc.overlap_pull hz)
      rwa [zero hw, mulVec_zero, Ground.uncurry_tx, Ground.uncurry_tx] at eq
    · intro du hdu hd t x hx
      have hz : tx t x ∈ overlap := tx_overlap hx
      have hw := switchF_overlap hz
      have eq := (po hz).pass_lin (hu _ hw) (hi _ hw) (hc.overlap_pull hz) (hdu _ hw) (zero hw)
      have hd' {z} (hz : z ∈ westOverlap) :
          (form.lin (i.shrink.envBase.uncurry z, u.j2.uncurry z)).resid (du.j2.uncurry z) = 0 :=
        hd _ _ hz
      rwa [hd' hw, mulVec_zero, Ground.uncurry_tx, Ground.uncurry_tx, Ground.uncurry_tx] at eq

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Ha.makeWardAPI Stabilization.Branching.Ha.makeConvertAPI Stabilization.Branching.Ha.makeLapAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
