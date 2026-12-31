module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaNonlinear
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Module
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Nonlinear estimates for wave operators

In our estimates, states may have large derivatives even when the undifferentiated
field and environment range over a fixed compact. Here we exploit the polynomial
structure to obtain growth bounds. We also develop the pointwise algebra of
nonlinear paralinearization and its derivative, with special care with TT.

We then give general composition and paralinearization estimates including
the time variable (in WS). Then we treat the WJ operators.
* A bundle of hypotheses on base profiles is `WJ.Form.WSData`.
* `WSData.remainder` gives the high regularity nonlinear error.
* `WSData.dremainder` gives the first-variation counterpart.
* `WSData.deval_sub_op` gives a gain for rougher variations.
* `Boot.Kit.boot_form` handles the triangular bootstrap on nonlinear solutions.

Throughout we allow box differences, independently of time differences. Our
box dimension for nonlinear estimates is bounded by an ordinary number.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.FilterAll
open SmoothBranching

open Branching.WJ SmoothBranching.WJ Branching.Ground SmoothBranching.Ground Branching.Micro SmoothBranching.Micro Branching.Ultra SmoothBranching.Ultra Set Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
open scoped FastGround

variable {b : Budget}

namespace Ultra

/-! ## Projected cutoff -/

variable {E F P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem jet_of_bound [FiniteDimensional ℝ E]
    {G : E → F} (hc : ContDiff ℝ ∞ G) {x : Hy E} (hx : ‖x‖ ≲ 1) :
    AllJetAt b 1 G x :=
  ((SmoothGrowth.base hc).jet x (Budget.bound_base.mpr hx)).mono_budget b.base_le

/-- Growth for moderate inputs with absolutely bounded projection gives germ growth
above any compact in that projection. -/
theorem GermGrowth.of_projection [FiniteDimensional ℝ P]
    (L : E →L[ℝ] P) {K : Set P} (hK : IsCompact K)
    {G : E → F} (hc : ContDiff ℝ ∞ G)
    (h : ∀ x : Hy E, ‖x‖ ≲[b] 1 → ‖L x‖ ≲ 1 → AllJetAt b 1 G x) :
    GermGrowth b G (L ⁻¹' K) := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball 0
  let χ : ContDiffBump (0 : P) :=
    ⟨max r 1, max r 1 + 1, by positivity, by simp⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  refine ⟨fun x => χ (L x) • G x,⟨(hχ.comp L.contDiff).smul hc,fun x hx => ?_⟩,fun x hx => ?_⟩
  · by_cases he : ‖L x‖ ≲ 1
    · simpa only [one_mul] using
        (((AllJetAt.id hx).map L).comp_left (jet_of_bound hχ he)).smul (h x hx he)
    · have he' : Ev (χ.rOut < ‖L x‖) := by
        by_contra! hs
        exact he (bound_one_iff.mpr ⟨χ.rOut,by simpa using ev_not.mpr hs⟩)
      refine AllJetAt.zero.congr ?_
      filter_upwards [he'] with i hi
      filter_upwards [L.continuous.norm.continuousAt.eventually (lt_mem_nhds hi)] with y hy
      simp [χ.zero_of_le_dist (by simpa using hy.le)]
  · filter_upwards [L.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (hr hx))] with y hy
    have hy : dist (L y) 0 < r := hy
    simp [χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (hy.le.trans (le_max_left ..)))]

/-! ## Quadratic radial growth -/

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

def RadialQuad (G : P × E × D → F) : Prop :=
  ∀ p u d, ∃ a b c : F, ∀ r : ℝ, G (p,u,r • d) = a + r • b + (r^2) • c

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem quad_identity {G : P × E × D → F} (h : RadialQuad G)
    (p u d) {r : ℝ} (hr : r ≠ 0) :
    G (p,u,d) =
      G (p,u,0) + r • (2⁻¹ : ℝ) • (G (p,u,r⁻¹ • d) - G (p,u,(-r⁻¹) • d)) +
        r • r • ((2⁻¹ : ℝ) • (G (p,u,r⁻¹ • d) + G (p,u,(-r⁻¹) • d)) - G (p,u,0)) := by
  obtain ⟨_,_,_,he⟩ := h p u (r⁻¹ • d)
  have h0 := he 0; have h1 := he 1; have h2 := he (-1); have hx := he r
  rw [zero_smul] at h0
  rw [one_smul] at h1
  rw [smul_smul, neg_one_mul] at h2
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul] at hx
  rw [h0,h1,h2,hx]
  module

private theorem AllJetAt.csmul {a : Hy ℝ} {x : Hy E} {f : Hy (E → F)}
    (hf : AllJetAt b 1 f x) (ha : a ≲[b] 1) : AllJetAt b 1 (fun y => a • f y) x := by
  simpa only [one_mul] using hf.const_smul ha

theorem RadialQuad.jet [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ D] {G : P × E × D → F} (h : RadialQuad G)
    (hc : ContDiff ℝ ∞ G) {x : Hy (P × E × D)}
    (hx : ‖x‖ ≲[b] 1) (hp : ‖(x.1,x.2.1)‖ ≲ 1) :
    AllJetAt b 1 G x := by
  have i := AllJetAt.id hx
  obtain ⟨C,hC⟩ := bound_one_iff.mp hp
  have key (f : Hy (P × E × D → D)) (hf : AllJetAt b 1 f x)
      (hf' : Ev (‖f x‖ ≤ 1)) :
      AllJetAt b 1 (fun y => G (y.1,y.2.1,f y)) x := by
    refine (i.fst.prodMk (i.snd.fst.prodMk hf)).comp_left
      (jet_of_bound hc (bound_one_iff.mpr ⟨max C 1,?_⟩))
    filter_upwards [hf',hC] with _ hf' hx
    rw [abs_norm, Prod.norm_def] at hx
    rw [abs_norm, Prod.norm_def, Prod.norm_def]
    exact max_le ((max_le_iff.mp hx).1.trans (le_max_left ..)) (max_le
      ((max_le_iff.mp hx).2.trans (le_max_left ..)) (hf'.trans (le_max_right ..)))
  let r : Hy ℝ := ‖x.2.2‖ + 1
  have r1 : Ev (1 ≤ r) := .of_forall (le_add_of_nonneg_left (norm_nonneg _))
  have rb : r ≲[b] 1 := i.snd.snd.val.add .rfl
  have ri : r⁻¹ ≲ 1 := by
    refine Bound.of_abs_le ?_
    filter_upwards [r1] with _ hr
    have := inv_le_one_of_one_le₀ hr
    rwa [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)), abs_one]
  have sm : Ev (‖r⁻¹ • x.2.2‖ ≤ 1) := by
    filter_upwards [r1] with _ hr
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)),
      inv_mul_le_iff₀ (zero_lt_one.trans_le hr), mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have h₀ := key _ .zero (.of_forall (by simp))
  have h₁ := key _ (i.snd.snd.csmul (b.of_bound ri)) sm
  have h₂ := key _ (i.snd.snd.csmul (b.of_bound ri.neg)) (by simpa only [neg_smul, norm_neg])
  have hh := b.of_bound (Bound.const 2⁻¹)
  refine ((h₀.add (((h₁.sub h₂).csmul hh).csmul rb)).add
    (((((h₁.add h₂).csmul hh).sub h₀).csmul rb).csmul rb)).congr ?_
  filter_upwards [r1] with _ hr
  exact .of_forall fun y => quad_identity h _ _ _ (zero_lt_one.trans_le hr).ne'

theorem RadialQuad.germ [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ D] {G : P × E × D → F} (h : RadialQuad G)
    (hc : ContDiff ℝ ∞ G) {K : Set (P × E)} (hK : IsCompact K) :
    GermGrowth b G {x | (x.1,x.2.1) ∈ K} :=
  GermGrowth.of_projection ((ContinuousLinearMap.fst ℝ P _).prod
    ((ContinuousLinearMap.fst ℝ E D).comp (ContinuousLinearMap.snd ..)))
    hK hc fun _ hx hp => h.jet hc hx hp

end Ultra

namespace WJ.Form
open SmoothBranching.WJ.Form

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]

local notation "U" => (I → ℝ)
local notation "J" => (P × Jet1 U)
local notation "Z" => (P × Jet2 U)

variable {F : Form P I}

namespace Regular

variable (h : F.Regular)
include h

theorem cd_a : ContDiff ℝ ∞ F.a :=
  contDiff_iff_contDiffAt.mpr fun x => (h.smooth x).1

theorem cd_rhs : ContDiff ℝ ∞ F.rhs :=
  contDiff_iff_contDiffAt.mpr fun x => (h.smooth (x.1,x.2.1)).2 _

theorem cd_resid : ContDiff ℝ ∞ F.resid :=
  contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).resid

theorem cd_lin : ContDiff ℝ ∞ F.lin :=
  contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).lin

theorem cd_linB : ContDiff ℝ ∞ F.linB :=
  contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).linB

theorem cd_linC : ContDiff ℝ ∞ F.linC :=
  contDiff_iff_contDiffAt.mpr fun _ => (h.smooth _).linC

section Growth

variable [FiniteDimensional ℝ P]

theorem jet_a {x : Hy (P × U)} (hx : ‖x‖ ≲ 1) : AllJetAt b 1 F.a x :=
  jet_of_bound h.cd_a hx

theorem jet_rhs {x : Hy J} (hx : ‖x‖ ≲[b] 1) (hp : ‖(x.1,x.2.1)‖ ≲ 1) :
    AllJetAt b 1 F.rhs x :=
  RadialQuad.jet h.quad h.cd_rhs hx hp

theorem jet_resid {x : Hy Z} (hx : ‖x‖ ≲[b] 1) (hp : ‖(x.1,x.2.1.1)‖ ≲ 1) :
    AllJetAt b 1 F.resid x := by
  have i := AllJetAt.id hx
  have j := i.fst.prodMk i.snd.fst
  have r := j.comp_left (h.jet_rhs j.val hp)
  have a := (i.fst.prodMk i.snd.fst.fst).comp_left (h.jet_a hp)
  have g := a.bilinear (boxJetL U) i.snd.snd
  simp only [one_mul] at g
  exact (g.sub r).neg

theorem jet_linB {x : Hy J} (hx : ‖x‖ ≲[b] 1) (hp : ‖(x.1,x.2.1)‖ ≲ 1) :
    AllJetAt b 1 F.linB x := by
  classical
  refine .pi fun i => .pi fun r => .pi fun s => ?_
  have g := ((h.jet_rhs hx hp).fderiv.clm_apply_const
    (c := (0,0,Pi.single i (Pi.single s 1))) (b.of_bound (.const _)))
  simp only [one_mul] at g
  exact (g.apply r).neg

theorem jet_linC {x : Hy Z} (hx : ‖x‖ ≲[b] 1) (hp : ‖(x.1,x.2.1.1)‖ ≲ 1) :
    AllJetAt b 1 F.linC x := by
  classical
  have i := AllJetAt.id hx
  have j := i.fst.prodMk i.snd.fst
  have hr := j.comp_left (h.jet_rhs j.val hp).fderiv
  have ha := (i.fst.prodMk i.snd.fst.fst).comp_left (h.jet_a hp).fderiv
  refine .pi fun r => .pi fun s => ?_
  have g := (ha.clm_apply_const (c := (0, Pi.single s 1)) (b.of_bound (.const _))).bilinear
    (boxJetL U) i.snd.snd
  have g' := hr.clm_apply_const (c := (0, Pi.single s 1, 0)) (b.of_bound (.const _))
  simp only [one_mul] at g g'
  exact (g.sub g').apply r

theorem jet_lin {x : Hy Z} (hx : ‖x‖ ≲[b] 1) (hp : ‖(x.1,x.2.1.1)‖ ≲ 1) :
    AllJetAt b 1 F.lin x := by
  have i := AllJetAt.id hx
  have j := i.fst.prodMk i.snd.fst
  have ha := (i.fst.prodMk i.snd.fst.fst).comp_left (h.jet_a hp)
  exact ha.prodMk ((j.comp_left (h.jet_linB j.val hp)).prodMk (h.jet_linC hx hp))

open ContinuousLinearMap

variable {K : Set (P × (I → ℝ))}

theorem germ_a (hK : IsCompact K) : GermGrowth b F.a K :=
  .of_projection (.id ..) hK h.cd_a fun _ _ hp => h.jet_a hp

theorem germ_rhs (hK : IsCompact K) :
    GermGrowth b F.rhs {x | (x.1,x.2.1) ∈ K} :=
  RadialQuad.germ h.quad h.cd_rhs hK

theorem germ_linB (hK : IsCompact K) :
    GermGrowth b F.linB {x | (x.1,x.2.1) ∈ K} :=
  .of_projection ((fst ℝ P (Jet1 U)).prod ((fst ..).comp (snd ..)))
    hK h.cd_linB fun _ hx hp => h.jet_linB hx hp

theorem germ_resid (hK : IsCompact K) :
    GermGrowth b F.resid {x | (x.1,x.2.1.1) ∈ K} :=
  .of_projection ((fst ℝ P (Jet2 U)).prod (((fst ..).comp (fst ..)).comp (snd ..)))
    hK h.cd_resid fun _ hx hp => h.jet_resid hx hp

theorem germ_lin (hK : IsCompact K) :
    GermGrowth b F.lin {x | (x.1,x.2.1.1) ∈ K} :=
  .of_projection ((fst ℝ P (Jet2 U)).prod (((fst ..).comp (fst ..)).comp (snd ..)))
    hK h.cd_lin fun _ hx hp => h.jet_lin hx hp

theorem germ_linC (hK : IsCompact K) :
    GermGrowth b F.linC {x | (x.1,x.2.1.1) ∈ K} :=
  .of_projection ((fst ℝ P (Jet2 U)).prod (((fst ..).comp (fst ..)).comp (snd ..)))
    hK h.cd_linC fun _ hx hp => h.jet_linC hx hp

end Growth

/-! ## TT independence -/

theorem fderiv_resid_noTT (p : P) (j : Jet2 U) :
    fderiv ℝ F.resid (p,noTT j) = fderiv ℝ F.resid (p,j) := by
  refine DFunLike.ext _ _ ?_
  rintro ⟨q,k⟩
  rw [(h.smooth _).fderiv_resid, (h.smooth _).fderiv_resid]
  simp only [show (noTT j).1 = j.1 from rfl, boxJet_noTT, h.fderiv_a_tt, zero_smul, sub_zero]

theorem fderiv_resid_noTT_right (z) (q : P) (k : Jet2 U) :
    fderiv ℝ F.resid z (q,noTT k) = fderiv ℝ F.resid z (q,k) - k.2 0 0 := by
  rw [(h.smooth _).fderiv_resid, (h.smooth _).fderiv_resid,
    boxJet_noTT, h.tt, neg_one_smul]
  rw [show (noTT k).1 = k.1 from rfl]
  abel

theorem lin_tt (z) : (F.lin z).a 0 0 = -1 := h.tt _

open ContinuousLinearMap

theorem fderiv_lin_tt (z w) : (fderiv ℝ F.lin z w).a 0 0 = 0 := by
  let e : Mat 4 4 →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ 0 0).toContinuousLinearMap
  let L : LC I ℝ →L[ℝ] ℝ := e.comp (fst ..)
  have hl := L.hasFDerivAt.comp z ((h.cd_lin.differentiable (by decide)) z).hasFDerivAt
  rw [show L ∘ F.lin = fun _ => -1 from funext h.lin_tt] at hl
  exact DFunLike.congr_fun (hl.unique (hasFDerivAt_const _ _)) w

theorem fderiv_lin_noTT (p : P) (j : Jet2 U) (q : P) (k : Jet2 U) :
    fderiv ℝ F.lin (p,noTT j) (q,noTT k) = fderiv ℝ F.lin (p,j) (q,k) := by
  let L : Z →L[ℝ] Z := (.prodMap (.id ..) noTT.toContinuousLinearMap)
  have hd := h.cd_lin.differentiable (by decide)
  have hl := (hd _).hasFDerivAt.comp (p,j) L.hasFDerivAt
  rw [show F.lin ∘ L = F.lin from funext fun _ => h.lin_noTT ..] at hl
  exact DFunLike.congr_fun hl.fderiv.symm (q,k)

theorem lin_resid (z) (k : Jet2 U) :
    (F.lin z).resid k = fderiv ℝ F.resid z (0,k) :=
  (h.smooth _).lin_resid _

theorem fderiv_lin_resid (z w) (k : Jet2 U) :
    (fderiv ℝ F.lin z w).resid k = fderiv ℝ (fderiv ℝ F.resid) z w (0,k) := by
  let L := (LC.residL I ℝ).flip k
  let R : (Z →L[ℝ] U) →L[ℝ] U := apply ℝ U (0,k)
  have hl := L.hasFDerivAt.comp z ((h.cd_lin.differentiable (by decide)) z).hasFDerivAt
  have hr := R.hasFDerivAt.comp z
    (((h.cd_resid.fderiv_right (m := ∞) (by decide)).differentiable (by decide)) z).hasFDerivAt
  rw [show L ∘ F.lin = R ∘ fderiv ℝ F.resid from funext fun _ => h.lin_resid _ k] at hl
  exact DFunLike.congr_fun (hl.unique hr) w

end Regular

/-! ## Evaluation on spacetime fields

We distinguish the full state and the one dropping TT. Coefficients do not
see the difference; the TT term in a residual is completely explicit.
-/

def state (p : Ground P) (u : Ground U) : Ground Z :=
  fun t x => (p t x, u.j2 t x)

def stateX (p : Ground P) (u : Ground U) : Ground Z :=
  fun t x => (p t x, u.j2x t x)

def eval (F : Form P I) (p : Ground P) (u : Ground U) : Ground U :=
  fun t => F.resid ∘ state p u t

def coeff (F : Form P I) (p : Ground P) (u : Ground U) : Ground (LC I ℝ) :=
  fun t => F.lin ∘ state p u t

def jac (F : Form P I) (p : Ground P) (u : Ground U) : Ground (Z →L[ℝ] U) :=
  fun t => fderiv ℝ F.resid ∘ state p u t

def recv (F : Form P I) (p : Ground P) (u : Ground U) : Ground (P →L[ℝ] U) :=
  fun t x => (F.jac p u t x).comp (ContinuousLinearMap.inl ..)

def deval (F : Form P I) (p : Ground P) (u : Ground U)
    (dp : Ground P) (du : Ground U) : Ground U :=
  fun t x => F.jac p u t x (state dp du t x)

def dcoeff (F : Form P I) (p : Ground P) (u : Ground U)
    (dp : Ground P) (du : Ground U) : Ground (LC I ℝ) :=
  fun t x => fderiv ℝ F.lin (state p u t x) (state dp du t x)

variable (p : Ground P) (u : Ground (I → ℝ))
  (dp : Ground P) (du : Ground (I → ℝ))

open Branching.Micro.WaveChoice SmoothBranching.Micro.WaveChoice

namespace Regular

variable (h : F.Regular)
include h

theorem coeff_tt (t x) : (F.coeff p u t x).a 0 0 = -1 :=
  h.lin_tt _

theorem dcoeff_tt (t x) : (F.dcoeff p u dp du t x).a 0 0 = 0 :=
  h.fderiv_lin_tt ..

theorem deval_split :
    F.deval p u dp du =
      actual.op (F.coeff p u) du + fun t x => F.recv p u t x (dp t x) := by
  funext t x
  rw [Pi.add_apply, Pi.add_apply, op_actual]
  change fderiv ℝ F.resid (state p u t x) (dp t x, du.j2 t x) =
    (F.lin (state p u t x)).resid _ + fderiv ℝ F.resid (state p u t x) (dp t x, 0)
  rw [h.lin_resid, ← map_add, Prod.mk_add_mk, zero_add, add_zero]

theorem eval_x (t x) :
    F.eval p u t x = F.resid (stateX p u t x) + (u.j2 t x).2 0 0 :=
  (sub_eq_iff_eq_add.mp (h.resid_noTT _ _).symm)

theorem coeff_x : F.coeff p u = (fun t => F.lin ∘ stateX p u t) :=
  funext fun _ => funext fun _ => (h.lin_noTT _ _).symm

theorem jac_x : F.jac p u = (fun t => fderiv ℝ F.resid ∘ stateX p u t) :=
  funext fun _ => funext fun _ => (h.fderiv_resid_noTT _ _).symm

theorem deval_x (t x) :
    F.deval p u dp du t x =
      fderiv ℝ F.resid (stateX p u t x) (stateX dp du t x) + (du.j2 t x).2 0 0 := by
  rw [deval,h.jac_x]
  exact sub_eq_iff_eq_add.mp (h.fderiv_resid_noTT_right _ _ _).symm

theorem dcoeff_x : F.dcoeff p u dp du =
    (fun t x => fderiv ℝ F.lin (stateX p u t x) (stateX dp du t x)) :=
  funext fun _ => funext fun _ => (h.fderiv_lin_noTT ..).symm

end Regular

/-! ## Para remainder identity -/

variable [FiniteDimensional ℝ P]

/-- With J the joint coefficient, l the field-linearization coefficient, z the state
omitting TT, this term comes from
* the (high regularity) environment;
* changing paraproduct choice on the zeroth-order part. -/
def fee (c d : ParaCfg 3) (j : V 3 → Z →L[ℝ] U)
    (l : V 3 → LC I ℝ) (p : V 3 → P) (z : V 3 → Jet2 U) : V 3 → U :=
  c.phys (fun x => (j x).comp (ContinuousLinearMap.inl ..)) p +
    (c.phys (LC.residL I ℝ ∘ l) (jetPot ∘ z) -
      d.phys (LC.residL I ℝ ∘ l) (jetPot ∘ z))

variable [ParaPhysAPI]

private theorem phys_joint (c d : ParaCfg 3) (l : Ground (LC I ℝ)) (t : ℝ)
    (j : V 3 → Z →L[ℝ] U)
    (h : ∀ x k, (l t x).resid k = j x (0,k)) (x) :
    c.phys j (stateX p u t) x =
      (para c d).op l u t x + (l t x).a 0 0 • (u.j2 t x).2 0 0 +
      fee c d j (l t) (p t) (u.j2x t) x := by
  let a := fun y => (j y).comp (ContinuousLinearMap.inl ℝ P (Jet2 U))
  have hsplit := c.phys_prod j a (LC.residL I ℝ ∘ l t) (by
    intro y v
    change _ = j y (v.1,0) + (l t y).resid v.2
    rw [h, ← map_add, Prod.mk_add_mk, zero_add, add_zero]) (p t) (u.j2x t)
  have em : u.j2x t = jetMain ∘ u.j2x t + jetPot ∘ u.j2x t :=
    funext fun _ => ((jetMain_add_jetPot _).trans (noTT_noTT _)).symm
  unfold stateX
  rw [hsplit, op_slice, physAccel_apply, fee]
  conv_lhs => rw [em,map_add]
  simp only [mainT,potT,physMul, Pi.neg_apply,Pi.add_apply,Pi.sub_apply,a]
  abel

namespace Regular

variable (h : F.Regular) (c d : ParaCfg 3)
include h

omit [FiniteDimensional ℝ P] [ParaPhysAPI] in
private theorem coeff_resid_x (t x) (k : Jet2 U) :
    (F.coeff p u t x).resid k = fderiv ℝ F.resid (stateX p u t x) (0,k) := by
  rw [h.coeff_x]
  exact h.lin_resid _ _

theorem remainder_id :
    F.eval p u - (para c d).op (F.coeff p u) u =
      (fun t => c.remainder F.resid (stateX p u t)) +
      (fun t => fee c d (fderiv ℝ F.resid ∘ stateX p u t) (F.coeff p u t) (p t) (u.j2x t)) := by
  funext t x
  simp only [Pi.add_apply, Pi.sub_apply, ParaCfg.remainder]
  rw [h.eval_x, phys_joint p u c d (F.coeff p u) t _ (h.coeff_resid_x _ _ _),
    h.coeff_tt, neg_one_smul]
  simp only [Function.comp_def]
  abel

theorem dremainder_id :
    F.deval p u dp du - (para c d).op (F.coeff p u) du -
        (para c d).op (F.dcoeff p u dp du) u =
      (fun t => c.dremainder F.resid (stateX p u t) (stateX dp du t)) +
      (fun t => fee c d (fderiv ℝ F.resid ∘ stateX p u t)
        (F.coeff p u t) (dp t) (du.j2x t)) +
      (fun t => fee c d (fun x =>
          fderiv ℝ (fderiv ℝ F.resid) (stateX p u t x) (stateX dp du t x))
        (F.dcoeff p u dp du t) (p t) (u.j2x t)) := by
  funext t x
  simp only [Pi.add_apply, Pi.sub_apply, ParaCfg.dremainder]
  rw [h.deval_x, phys_joint dp du c d (F.coeff p u) t _ (h.coeff_resid_x _ _ _),
    phys_joint p u c d (F.dcoeff p u dp du) t,
    h.coeff_tt, h.dcoeff_tt, neg_one_smul, zero_smul]
  · simp only [Function.comp_def]
    abel
  · rw [h.dcoeff_x]
    exact fun _ _ => h.fderiv_lin_resid ..

end Regular
end WJ.Form

attribute [local irreducible] GBound Gauge.box

variable {R R₁ R₂ : Hy ℝ → Hy ℝ → Prop} {D : Hy Box}
  {A B : Hy ℝ} {r s t : ℝ} {j m : ℕ} {T : Hy (Set ℝ)}
  {c d : Hy (ParaCfg 3)}

/-! ## Compact range -/

namespace Ultra

theorem underspill_real (p : Hy (ℝ → Prop))
    (h : ∀ x : Hy ℝ, Near atTop x → Ev (p x)) :
    ∃ x : ℝ, Ev (p x) := by
  by_contra! he
  obtain ⟨n,hn,hbad⟩ := overspill (fun n => ¬ p n)
    (fun n => ev_not.mpr (he n))
  exact ev_not.mp hbad (h n (tendsto_natCast_atTop_atTop.comp hn))

end Ultra

namespace Ground

variable {E : Type*} [TopologicalSpace E] {X : Hy (Set (V 3))}

/-- Values on box vertices lie in one fixed compact, on a given region. -/
def BoxCompactOn (D : Hy Box) (T : Hy (Set ℝ)) (X : Hy (Set (V 3)))
    (u : HC (Ground E)) : Prop :=
  ∃ K : Set E, IsCompact K ∧ Ev (D.At (∀ y ∈ T, ∀ x ∈ X, u y x ∈ K))

def BoxCompact (D : Hy Box) (T : Hy (Set ℝ)) (u : HC (Ground E)) : Prop :=
  ∃ K : Set E, IsCompact K ∧ Ev (D.At (∀ y ∈ T, ∀ x, u y x ∈ K))

variable {G : Type*} [TopologicalSpace G] {u : HC (Ground E)} {v : HC (Ground G)}

theorem BoxCompactOn.prod (hu : BoxCompactOn D T X u) (hv : BoxCompactOn D T X v) :
    BoxCompactOn D T X (fun y x => (u y x,v y x)) :=
  let ⟨_,hK,hu⟩ := hu; let ⟨_,hL,hv⟩ := hv
  ⟨_,hK.prod hL,filter_all _i => fun _ k _ hy _ hx => ⟨(¡hu) k _ hy _ hx,(¡hv) k _ hy _ hx⟩⟩

theorem BoxCompact.prod (hu : BoxCompact D T u) (hv : BoxCompact D T v) :
    BoxCompact D T (fun y x => (u y x,v y x)) :=
  let ⟨_,hK,hu⟩ := hu; let ⟨_,hL,hv⟩ := hv
  ⟨_,hK.prod hL,filter_all _i => fun _ k _ hy _ => ⟨(¡hu) k _ hy _,(¡hv) k _ hy _⟩⟩

theorem BoxCompactOn.univ (hu : BoxCompactOn D T Set.univ u) : BoxCompact D T u :=
  let ⟨_,hK,hu⟩ := hu
  ⟨_,hK,filter_all _i => fun _ k _ hy _ => (¡hu) k _ hy _ (mem_univ _)⟩

theorem BoxCompact.onSpace (hu : BoxCompact D T u) : BoxCompactOn D T X u :=
  let ⟨_,hK,hu⟩ := hu
  ⟨_,hK,filter_all _i => fun _ k _ hy _ _ => (¡hu) k _ hy _⟩

variable {F : Type*} [NormedAddCommGroup F] [ProperSpace F] {w : HC (Ground F)}

theorem BoxCompactOn.of_bound (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ D.axes) →
    ∀ y : Hy ℝ, Ev (y ∈ T) → ∀ x : Hy (V 3), Ev (x ∈ X) → ‖vertex s w y x‖ ≲ 1) :
    BoxCompactOn D T X w := by
  suffices ∃ C, Ev (D.At (∀ y ∈ T, ∀ x ∈ X, w y x ∈ Metric.closedBall 0 C)) by
    obtain ⟨C,hC⟩ := this
    exact ⟨_,isCompact_closedBall 0 C,hC⟩
  refine underspill_real _ fun C hC => ev_at.mpr fun s hs => ev_forall.mpr fun y =>
    ev_imp.mpr fun hy => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨c,hc⟩ := bound_one_iff.mp (h s hs y hy x hx)
  filter_upwards [hc,near_atTop.mp hC c] with _ hc hC
  simpa [vertex] using hc.trans hC

theorem BoxCompact.of_bound (h : ∀ s : Hy (Finset ℕ), Ev (s ⊆ D.axes) →
    ∀ y : Hy ℝ, Ev (y ∈ T) → ∀ x : Hy (V 3), ‖vertex s w y x‖ ≲ 1) :
    BoxCompact D T w :=
  (BoxCompactOn.of_bound fun s hs y hy x _ => h s hs y hy x).univ

end Ground

/-! ## General spacetime estimates -/

open SmoothBranching.Micro.ParaCfg SmoothBranching.Micro.WaveChoice Branching.Micro.WaveChoice

namespace Ultra

theorem Box.merge_dim {D D' : Hy Box} (h : Ev (D.dim ≤ j)) (h' : Ev (D'.dim ≤ m)) :
    Ev ((D.merge D').dim ≤ j + m) :=
  filter_all _i => (Finset.card_union_le ..).trans (Nat.add_le_add ¡h ¡h')

namespace GBound
open SmoothBranching.Ultra.GBound

section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {u v : HC (Ground E)} {g : E → G} {S : Set E}

theorem box_ws_comp_germ_tame [MoserAPI]
    (hu : u ≲g[b, (WS r j T).box D] 1)
    (hu' : u ≲g[b, (WS s j T).box D] A)
    (hr : 5/2 < r) (hs : r ≤ s) (hA : 1 ≲[b] A)
    (hD : Ev (D.dim ≤ m)) (hg : GermGrowth b g S)
    (hS : Ev (D.At (∀ y ∈ T, ∀ x, u y x ∈ S))) :
    (fun y x => g (u y x)) ≲g[b, (WS s j T).box D] A :=
  (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hy =>
    (hu.flatten (torGauge_evValid _) hd hk ht hy).box_tor_comp_germ
      (hu'.flatten (torGauge_evValid _) hd hk ht hy) (by norm_num; linarith) hs hA
      (Box.merge_dim hD hk) hg
      (filter_all _i => fun _ _ => Box.crop_at ¡hS _ (Box.crop_at ¡hy))

theorem box_ws_comp_germ [MoserAPI]
    (hu : u ≲g[b, (WS s j T).box D] 1) (hs : 5/2 < s)
    (hD : Ev (D.dim ≤ m)) (hg : GermGrowth b g S)
    (hS : Ev (D.At (∀ y ∈ T, ∀ x, u y x ∈ S))) :
    (fun y x => g (u y x)) ≲g[b, (WS s j T).box D] 1 :=
  hu.box_ws_comp_germ_tame hu hs le_rfl .rfl hD hg hS

theorem box_ws_remainder [ParaNonlinearAPI]
    (hu : u ≲g[b, (WS r j T).box D] 1)
    (hu' : u ≲g[b, (WS s j T).box D] A)
    (hr : NonlinearGain 3 r s t) (hA : 1 ≲[b] A) (hc : SmallCfg b c)
    (hD : Ev (D.dim ≤ m)) (hg : GermGrowth b g S)
    (hS : Ev (D.At (∀ y ∈ T, ∀ x, u y x ∈ S))) :
    (fun y => c.remainder g (u y)) ≲g[b, (WS t j T).box D] A :=
  (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hy =>
    (hu.flatten (torGauge_evValid _) hd hk ht hy).box_remainder
      (hu'.flatten (torGauge_evValid _) hd hk ht hy) hr hA hc (Box.merge_dim hD hk) hg
      (filter_all _i => fun _ _ => Box.crop_at ¡hS _ (Box.crop_at ¡hy))

variable [GRel R b] {a : HC (Ground (E →L[ℝ] G))}

theorem box_ws_dremainder [ParaNonlinearAPI] [ParaPhysAPI]
    (hu : u ≲g[b, (WS s j T).box D] 1)
    (hv : GBound R ((WS s j T).box D) v A)
    (hs : NonlinearGain 3 s s t) (hc : SmallCfg b c)
    (hD : Ev (D.dim ≤ m)) (hg : GermGrowth b g S)
    (hS : Ev (D.At (∀ y ∈ T, ∀ x, u y x ∈ S))) :
    GBound R ((WS t j T).box D) (fun y => c.dremainder g (u y) (v y)) A :=
  (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hy =>
    (hu.flatten (torGauge_evValid _) hd hk ht hy).box_dremainder
      (hv.flatten (torGauge_evValid _) hd hk ht hy) hs hc (Box.merge_dim hD hk) hg
      (filter_all _i => fun _ _ => Box.crop_at ¡hS _ (Box.crop_at ¡hy))

theorem box_ws_clm_apply_right [TorBoxAPI]
    (ha : a ≲g[b, (WS r j T).box D] 1)
    (hu : GBound R ((WS s j T).box D) u A)
    (h : SobProd 3 r s t) (hD : b.PowClosed D.dim) :
    GBound R ((WS t j T).box D) (fun y x => a y x (u y x)) A := by
  simpa only [mul_one] using! hu.box_ws_bilin ha (ContinuousLinearMap.apply ℝ G) h.symm hD

variable [ParaPhysAPI]

theorem box_ws_phys
    (ha : GBound R₁ ((WS r j T).box D) a A)
    (hu : GBound R₂ ((WS s j T).box D) u B)
    (hr : 6 ≤ r) (hs : 5 ≤ s) (hc : SmallCfg b c)
    (hD : b.PowClosed D.dim) (hf : Fuse R₁ R₂ R) :
    GBound R ((WS s j T).box D) (fun y => c.phys (a y) (u y)) (A*B) :=
  ha.fuse hu hf fun {_ _} ha hu =>
    (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hy =>
      (ha.flatten (torGauge_evValid _) hd hk ht hy).box_phys
        (hu.flatten (torGauge_evValid _) hd hk ht hy) (hD.merge_box hk)
        (by norm_num; exact hr) (by norm_num; exact hs) hc

theorem box_ws_change_phys
    (ha : GBound R₁ ((WS r j T).box D) a A)
    (hu : GBound R₂ ((WS s j T).box D) u B)
    (hr : 6 ≤ r) (hs : 5 ≤ s) (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hcd : Ev (c.stencil = d.stencil)) (t : ℝ)
    (hD : b.PowClosed D.dim) (hf : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D)
      (fun y => c.phys (a y) (u y) - d.phys (a y) (u y)) (A*B) :=
  ha.fuse hu hf fun {_ _} ha hu =>
    (torGauge_evValid _).flatten_iff.mpr fun _ hd' hk _ ht hy =>
      (ha.flatten (torGauge_evValid _) hd' hk ht hy).box_change_phys
        (hu.flatten (torGauge_evValid _) hd' hk ht hy) (hD.merge_box hk)
        (by norm_num; exact hr) (by norm_num; exact hs) hc hd hcd t

theorem box_ws_small_sub_phys
    (ha : GBound R₁ ((WS r j T).box D) a A)
    (hu : GBound R₂ ((WS s j T).box D) u B)
    (hg : ParaGain 3 r s t 0) (hs : 5 ≤ s) (hc : SmallCfg b c)
    (hD : b.PowClosed D.dim) (hf : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D)
      (fun y => (fun x => a y x (u y x)) - c.phys (a y) (u y)) (A*B) :=
  ha.fuse hu hf fun {_ _} ha hu =>
    (torGauge_evValid _).flatten_iff.mpr fun _ hd hk _ ht hy =>
      (ha.flatten (torGauge_evValid _) hd hk ht hy).box_small_sub_phys
        (hu.flatten (torGauge_evValid _) hd hk ht hy) (hD.merge_box hk)
        hg (by norm_num; exact hs) hc

end

/-- Useful for a variation of coefficients, with TT zero. -/
theorem box_ws_op_para_zero_tt [GRel R b] [WaveRegAPI]
    {I K : Type} [Fintype I] [NormedRing K]
    [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    {l : HC (Ground (LC I K))} {u : HC (Ground (I → K))}
    (hl : GBound R₁ ((WS 6 j T).box D) l A)
    (hu : GBound R₂ ((WS s j T).box D) u.j2x B)
    (hn : Ev (D.At (∀ y ∈ T, ∀ x, (l y x).a 0 0 = 0)))
    (hs : 5 ≤ s) (hc : SmallCfg b c) (hd : SmallCfg b d)
    (hD : b.PowClosed D.dim) (hf : Fuse R₁ R₂ R) :
    GBound R ((WS s j T).box D) ((para c d).op l u) (A*B) := by
  refine ((WS_evValid.box D).neg (hl.box_ws_physAccel_para hu hs hc hd hD hf)).box_ws_congr ?_
  filter_upwards [hn] with _ hn _ k y hy
  funext x
  rw [op_slice,hn k y hy,zero_smul,neg_zero,zero_sub]
  rfl

end GBound
end Ultra

/-! ## WJ profiles -/

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype I] {F : Form P I}

namespace WJ.Form
open SmoothBranching.WJ.Form

/-- Profile in a box. The state without TT has regularity WS(s,j);
the undifferentiated field and environment have absolutely bounded range. -/
structure WSData (F : Form P I) (b : Budget) (D : Hy Box) (s : ℝ) (j : ℕ) (T : Hy (Set ℝ))
    (p : HC (Ground P)) (u : HC (Ground (I → ℝ))) : Prop where
  regular : F.Regular
  order : 5/2 < s
  dim : ∃ m, Ev (D.dim ≤ m)
  env : p ≲g[b, (WS s j T).box D] 1
  jet : u.j2x ≲g[b, (WS s j T).box D] 1
  compact : BoxCompact D T (fun y x => (p y x, u y x))

namespace WSData

variable {p dp : HC (Ground P)} {u du : HC (Ground (I → ℝ))}
  (h : F.WSData b D s j T p u)

include h

theorem powClosed : b.PowClosed D.dim :=
  let ⟨_,hd⟩ := h.dim; (.of_le (.const _) hd)

theorem high : ((3 : ℕ) : ℝ) / 2 < s := by norm_num; linarith [h.order]

theorem prod : SobProd 3 s s s := .self h.high

theorem lower (hr : 5/2 < r) (hs : r ≤ s) {i : ℕ} (hi : i ≤ j) :
    F.WSData b D r i T p u :=
  ⟨h.regular,hr,h.dim,h.env.box_ws_of_le hs hi,h.jet.box_ws_of_le hs hi,h.compact⟩

theorem restrict {T' : Hy (Set ℝ)} (he : Ev (T' ⊆ T)) : F.WSData b D s j T' p u :=
  let ⟨_,hK,hc⟩ := h.compact
  ⟨h.regular,h.order,h.dim,h.env.box_ws_mono he,h.jet.box_ws_mono he,
    _,hK,filter_all _i => fun _ k _ hy => (¡hc) k _ ((¡he) hy)⟩

theorem stateX : Form.stateX p u ≲g[b, (WS s j T).box D] 1 :=
  h.env.box_ws_prod h.jet

local notation "U" => (I → ℝ)
local notation "Z" => (P × Jet2 U)

variable [FiniteDimensional ℝ P] [MoserAPI]

theorem comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Z → E}
    (hg : ∀ {K : Set (P × U)}, IsCompact K → GermGrowth b g {z | (z.1,z.2.1.1) ∈ K}) :
    (fun y => g ∘ Form.stateX p u y) ≲g[b, (WS s j T).box D] 1 :=
  let ⟨_,hd⟩ := h.dim
  let ⟨_,hK,hc⟩ := h.compact
  h.stateX.box_ws_comp_germ h.order hd (hg hK) hc

theorem residX :
    (fun y => F.resid ∘ Form.stateX p u y) ≲g[b, (WS s j T).box D] 1 :=
  h.comp h.regular.germ_resid

theorem eval (hu : u.j2 ≲g[b, (WS s j T).box D] 1) :
    F.eval p u ≲g[b, (WS s j T).box D] 1 :=
  let ⟨_,hd⟩ := h.dim
  let ⟨_,hK,hc⟩ := h.compact
  (h.env.box_ws_prod hu).box_ws_comp_germ h.order hd (h.regular.germ_resid hK) hc

theorem coeff : F.coeff p u ≲g[b, (WS s j T).box D] 1 :=
  (h.comp h.regular.germ_lin).box_congr (.of_forall fun _ => (h.regular.coeff_x ..).symm)

theorem jacX :
    (fun y => fderiv ℝ F.resid ∘ Form.stateX p u y) ≲g[b, (WS s j T).box D] 1 :=
  h.comp fun hK => (h.regular.germ_resid hK).fderiv

theorem jac : F.jac p u ≲g[b, (WS s j T).box D] 1 :=
  h.jacX.box_congr (.of_forall fun _ => (h.regular.jac_x ..).symm)

theorem recv : F.recv p u ≲g[b, (WS s j T).box D] 1 :=
  h.jac.box_ws_clm ((ContinuousLinearMap.compL ℝ P Z U).flip (.inl ..))

variable [TorBoxAPI] [GRel R b]

theorem deval (hdp : GBound R ((WS r j T).box D) dp A)
    (hz : GBound R ((WS r j T).box D) du.j2 A) (hg : SobProd 3 s r t) :
    GBound R ((WS t j T).box D) (F.deval p u dp du) A :=
  h.jac.box_ws_clm_apply_right (hdp.box_ws_prod hz) hg h.powClosed

theorem dcomp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Z → E}
    (hg : ∀ {K : Set (P × U)}, IsCompact K → GermGrowth b g {z | (z.1,z.2.1.1) ∈ K})
    (hdp : GBound R ((WS r j T).box D) dp A)
    (hz : GBound R ((WS r j T).box D) du.j2x A)
    (hst : SobProd 3 s r t) :
    GBound R ((WS t j T).box D)
      (fun y x => fderiv ℝ g (Form.stateX p u y x) (Form.stateX dp du y x)) A :=
  (h.comp fun hK => (hg hK).fderiv).box_ws_clm_apply_right
    (hdp.box_ws_prod hz) hst h.powClosed

theorem dcoeff (hdp : GBound R ((WS r j T).box D) dp A)
    (hz : GBound R ((WS r j T).box D) du.j2x A) (hg : SobProd 3 s r t) :
    GBound R ((WS t j T).box D) (F.dcoeff p u dp du) A :=
  (h.dcomp h.regular.germ_lin hdp hz hg).box_congr
    (.of_forall fun _ => (h.regular.dcoeff_x ..).symm)

/-! ### Gain for the variation minus frozen para -/

variable [WaveRegAPI]

theorem deval_sub_op_qual
    (hdp : GBound R ((WS t j T).box D) dp A)
    (hz : GBound R ((WS r j T).box D) du.j2x A)
    (hq : Ev (D.At (∀ y ∈ T, (torGauge (sob 5)).mem (du.j2x y))))
    (hg : ParaGain 3 s r t 0)
    (hc : SmallCfg b c) (hd : SmallCfg b d) :
    GBound R ((WS t j T).box D)
      (F.deval p u dp du - (para c d).op (F.coeff p u) du) A := by
  have hs := h.order
  have ht := hg.output
  have hv := h.recv.box_ws_clm_apply_right hdp
    (SobProd.self_right h.high (by linarith) (by simpa using hg.top)) h.powClosed
  have ho := h.coeff.box_ws_op_diff_qual hz hq hg hc hd h.powClosed .right
  simp only [one_mul] at ho
  refine ((WS_evValid.box D).sub hv ho).box_congr (.of_forall fun _ => ?_)
  dsimp only [Pi.sub_apply]
  rw [h.regular.deval_split]
  abel

/-- A variation may be rougher than the base. Subtracting the frozen para
operator leaves an error that can reach base regularity, due to the gain
for the true-minus-para difference. -/
theorem deval_sub_op
    (hdp : GBound R ((WS t j T).box D) dp A)
    (hz : GBound R ((WS r j T).box D) du.j2x A)
    (hr : 5 ≤ r) (hg : ParaGain 3 s r t 0)
    (hc : SmallCfg b c) (hd : SmallCfg b d) :
    GBound R ((WS t j T).box D)
      (F.deval p u dp du - (para c d).op (F.coeff p u) du) A :=
  h.deval_sub_op_qual hdp hz (hz.box_ws_of_le hr le_rfl).box_ws_qual hg hc hd

end WSData

/-! ### Full nonlinear gain -/

local notation "U" => (I → ℝ)
local notation "Z" => (P × Jet2 U)

variable [FiniteDimensional ℝ P] [ParaPhysAPI]
  {p dp : HC (Ground P)} {u du : HC (Ground (I → ℝ))}

private theorem fee_bound [GRel R b] [GRel R₁ b] [GRel R₂ b]
    {g : HC (Ground (Z →L[ℝ] U))} {l : HC (Ground (LC I ℝ))}
    {z : HC (Ground (Jet2 U))}
    (hg : GBound R₁ ((WS s j T).box D) g A)
    (hl : GBound R₁ ((WS s j T).box D) l A)
    (hp : GBound R₂ ((WS t j T).box D) p B)
    (hz : GBound R₂ ((WS s j T).box D) z B)
    (hn : NonlinearGain 3 s s t)
    (hc : SmallCfg b c) (hd : SmallCfg b d)
    (he : Ev (c.stencil = d.stencil)) (hD : b.PowClosed D.dim)
    (hf : Fuse R₁ R₂ R) :
    GBound R ((WS t j T).box D) (fun y => fee c d (g y) (l y) (p y) (z y)) (A*B) := by
  have hs : 6 ≤ s := by have := hn.low; norm_num at this; exact this
  have hs' : 5 ≤ s := by linarith
  have h₁ := (hg.box_ws_clm ((ContinuousLinearMap.compL ℝ P Z U).flip (.inl ..))).box_ws_phys
    hp hs (hs'.trans hn.output) hc hD hf
  have h₂ := (hl.box_ws_clm (LC.residL I ℝ)).box_ws_change_phys
    (hz.box_ws_clm jetPot.toContinuousLinearMap) hs hs' hc hd he t hD hf
  exact ((WS_evValid.box D).add h₁ h₂).congr (.of_forall rfl)

namespace WSData

variable [ParaNonlinearAPI] [MoserAPI]

/-- Regularity gain for the nonlinear error. The coefficient is computed at
the full state, but estimates need only the state without TT. -/
theorem remainder (h : F.WSData b D s j T p u)
    (hp : p ≲g[b, (WS t j T).box D] 1)
    (hn : NonlinearGain 3 s s t)
    (hc : SmallCfg b c) (hd : SmallCfg b d)
    (he : Ev (c.stencil = d.stencil)) :
    (F.eval p u - (para c d).op (F.coeff p u) u) ≲g[b, (WS t j T).box D] 1 := by
  obtain ⟨_,hD⟩ := h.dim
  obtain ⟨_,hK,hK'⟩ := h.compact
  have h₁ := h.stateX.box_ws_remainder h.stateX hn .rfl hc hD (h.regular.germ_resid hK) hK'
  have h₂ := fee_bound h.jacX h.coeff hp h.jet hn hc hd he h.powClosed (.bound b)
  simp only [mul_one] at h₂
  exact ((WS_evValid.box D).add h₁ h₂).box_congr
    (.of_forall fun _ => (h.regular.remainder_id ..).symm)

variable [TorBoxAPI] [GRel R b]

/-- Gain on the variation of nonlinear error. Both para terms are
needed here to reach regularity beyond both inputs. -/
theorem dremainder (h : F.WSData b D s j T p u)
    (hp : p ≲g[b, (WS t j T).box D] 1)
    (hdp : GBound R ((WS t j T).box D) dp A)
    (hz : GBound R ((WS s j T).box D) du.j2x A)
    (hn : NonlinearGain 3 s s t)
    (hc : SmallCfg b c) (hd : SmallCfg b d)
    (he : Ev (c.stencil = d.stencil)) :
    GBound R ((WS t j T).box D)
      (F.deval p u dp du - (para c d).op (F.coeff p u) du -
        (para c d).op (F.dcoeff p u dp du) u) A := by
  obtain ⟨_,hD⟩ := h.dim
  obtain ⟨_,hK,hK'⟩ := h.compact
  have hdp' := hdp.box_ws_of_le hn.output le_rfl
  have hdv : GBound R ((WS s j T).box D) (Form.stateX dp du) A :=
    hdp'.box_ws_prod hz
  have h₁ := h.stateX.box_ws_dremainder hdv hn hc hD (h.regular.germ_resid hK) hK'
  have h₂ := fee_bound h.jacX h.coeff hdp hz hn hc hd he h.powClosed .right
  have h₃ := fee_bound
    (h.dcomp (fun hK => (h.regular.germ_resid hK).fderiv) hdp' hz h.prod)
    (h.dcoeff hdp' hz h.prod) hp h.jet hn hc hd he h.powClosed .left
  simp only [one_mul] at h₂
  simp only [mul_one] at h₃
  exact ((WS_evValid.box D).add ((WS_evValid.box D).add h₁ h₂) h₃).box_congr
    (.of_forall fun _ => (h.regular.dremainder_id ..).symm)

end WSData
end WJ.Form

/-! ## Nonlinear boot -/

namespace Ground.Boot

variable [RegAPI] [MoserAPI] [FiniteDimensional ℝ P]
  {p : HC (Ground P)} {u : HC (Ground (I → ℝ))} {O : Hy (Set (V 3))}

/-- Bootstrap a nonlinear solution. The environment, as well as the
forcing, may become progressively more regular. Need control on `p`
globally in space; on the forcing only in the chamber (by representatives). -/
theorem Kit.boot_form (hu : Kit b.Bound D s j T O 1 u)
    (h : F.Regular)
    (hD : Ev (D.dim ≤ m))
    (hc : BoxCompact D T (fun y x => (p y x, u y x)))
    (hp : ∀ i ≤ j, u ≲g[b, (Tri s (i+1) T).box D] 1 →
      p ≲g[b, (WS (s-i-2) i T).box D] 1)
    (he : Charge b.Bound D s j T O 1 u (F.eval p u)) :
    u ≲g[b, (Tri s (j+2) T).box D] 1 := by
  refine hu.boot fun i hi hu' => ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hi
  have hx : F.WSData b D (s-i-2) i T p u :=
    ⟨h,by linarith [hu.order], ⟨_,hD⟩, hp i hi hu',
      (hu'.box_tri_j2x hu.cd hu.span).box_tri_ws (by linarith) le_rfl, hc⟩
  refine ((he i hi hu').sub (rep hx.residX)).congr ?_
  filter_upwards [hu.cd] with _ hu _ k y hy x _
  change F.eval p u y x - (F.resid _) = _
  rw [h.eval_x, add_sub_cancel_left, (hu k).hess_tt hy]

end Ground.Boot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
