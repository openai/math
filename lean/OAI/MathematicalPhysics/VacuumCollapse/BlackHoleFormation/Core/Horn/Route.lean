module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonParameter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From a classical spherical HJ solution to an invariant sheet (and back)

This supplies the bridge for an a priori *scalar* estimate in conjunction with
*ray-based* continuation. Here the spatial gap covector always evaluates to
one on the outward radial vector. We work on the positive-facing branch.

We need to lift sufficiently smooth graphs in the closedness part of
continuation as well as to start. Main steps:

* Give an off-axis formula for the gap differential at arbitrary radius,
  in terms of trial jets at the angular label (not necessarily unit).
  This lets us identify our scalar HJ equation unambiguously with vanishing
  defect on the graph, where the defect is the Cartesian HJ operator on
  the gap. The entire off-unit equation matters: when differentiating
  the scalar equation we will need the freedom of *all* ambient directions.
* The usual Hessian symmetry calculation gives the force law, with error
  the spatial gradient of the defect (`Bichar.force_defect`). On shell
  this gradient is proportional to the gap normal by a short projection
  argument. Choose an integrating factor to cancel the error, giving
  actual momentum transport. Here the trajectories are obtained by
  solving an angular ODE; they lie in the graph and follow the generating
  velocity thanks to vanishing defect.
* Conclude global ray invariance of the normalized lift of the graph.
* Extract the scalar equation conversely (only direction needed in
  *opening up* the continuation) using conormality of a valid sheet.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Bichar Toll SmoothBranching.World
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
sb_fix_matrix

section
@[expose] public section

def jet (u : Base → ℝ) (q : Base) : Jet := (u q, fderiv ℝ u q)

/-- Lift to projective phase space. -/
def roof (u : Base → ℝ) : Sheet :=
  ⟨fun q => (u q, angle (normal (angle q.2) (jet u (q.1, angle q.2))))⟩

def Smooth (k : ℕ∞ω) (u : Base → ℝ) : Prop :=
  ∀ ⦃q : Base⦄, q.2 ≠ 0 → ContDiffAt ℝ k u q

structure Front (u : Base → ℝ) : Prop where
  pos (q) : 0 < u q
  can (t x) : u (t, angle x) = u (t,x)
  cd : Smooth 3 u

structure Solves (g : Met) (μ : ℝ) (u : Base → ℝ) : Prop extends Front u where
  scale : 0 < μ
  reg (t x) : Regular g ((roof u).pt t x)
  eqn ⦃q : Base⦄ (hx : q.2 ≠ 0) :
    fderiv ℝ u q (μ⁻¹,0) = ham g μ (q, jet u q)

end

open SmoothBranching.RadGraph (base)
open SmoothBranching.Graph (place)
variable {u : Base → ℝ} {g : Met} {μ : ℝ} {q : Base}

private lemma angle_ne (x : V 3) : angle x ≠ 0 :=
  rad_pos_iff.mp (by simp)

public lemma unit_ne {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (by rw [hx]; exact zero_lt_one)

private lemma dot_ext3 {v w : V 3} (h : ∀ x, v ⬝ᵥ x = w ⬝ᵥ x) : v = w := by
  funext i
  simpa using h (Pi.single i 1)

public lemma roof_period {P : ℝ} (hp : Function.Periodic u (P, 0)) :
    (roof u).shift P = roof u := by
  have a t x : u (t+P,x) = u (t,x) := by simpa using hp (t,x)
  have d t x : fderiv ℝ u (t+P,x) = fderiv ℝ u (t,x) := by
    rw [show ((t+P,x) : Base) = (t,x)+(P,0) by simp, ← fderiv_comp_add_right, funext hp]
  apply Sheet.ext
  funext q
  simp only [Sheet.shift, roof, jet, a, d]

namespace Front
variable (F : Front u)
include F

private lemma canRoof : (roof u).Canonical := by
  intro t x
  simp only [roof, angle_angle]
  rw [F.can t x]

public lemma gap_formula (hx : q.2 ≠ 0) {r : ℝ} (hr : 0 < r) (τ : ℝ) (v : V 3) :
    fderiv ℝ (roof u).gap (place q r) (tx τ v) =
      normal q.2 (r, fderiv ℝ u q) ⬝ᵥ v - τ * fderiv ℝ u q (1,0) := by
  let R := rad q.2
  let b (z : V 4) := ((base z).1, R • (base z).2)
  have gap : (roof u).gap = (fun z => rad (sp z)) - u ∘ b := by
    funext z
    change rad _ - u ((base z).1, angle (sp z)) =
      rad _ - u ((base z).1, R • angle (sp z))
    conv_rhs => rw [← F.can, angle_smul (rad_pos_iff.mpr hx), angle_angle]
  have bp : b (place q r) = q := by
    simp only [b, R, RadGraph.base, Graph.place_time, Graph.angle_place q hr,
      rad_smul_angle, Prod.mk.eta]
  have ne := Graph.place_ne q hr
  have a := (RadGraph.cd_base ne).differentiableAt_one.hasFDerivAt
  have s : HasFDerivAt u (fderiv ℝ u q) (b (place q r)) :=
    bp.symm ▸ ((F.cd hx).differentiableAt (by decide)).hasFDerivAt
  have d := s.comp (place q r) (f := b) (a.fst.prodMk (a.snd.const_smul R))
  have rd : DifferentiableAt ℝ (fun z => rad (sp z)) (place q r) :=
    (differentiableAt_rad ne).comp _ (spCLM 3).differentiableAt
  rw [gap, (rd.hasFDerivAt.sub d).fderiv]
  change fderiv ℝ _ _ _ - fderiv ℝ u q ((fderiv ℝ base _ (tx τ v)).1,
    R • (fderiv ℝ base _ (tx τ v)).2) = _
  rw [Graph.fderiv_base_place q hr, Graph.fderiv_rad_place q hr, normal_dot]
  simp only [Graph.turn, tx_zero, sp_tx, smul_smul, div_eq_mul_inv, R]
  rw [show ∀ a : ℝ, ∀ w : V 3, ((τ, a • w) : Base) =
      a • (0,w) + τ • (1,0) by simp, map_add, sub_add_eq_sub_sub, map_smul, map_smul]
  rfl

end Front

/-! Spatial gradient and unscaled HJ defect everywhere (not just on the graph). -/

private def N (u : Base → ℝ) (z : V 4) := sp (grad (roof u).gap z)

private def defect (g : Met) (u : Base → ℝ) := Bichar.defect g (roof u).gap

private def gen (g : Met) (u : Base → ℝ) (z : V 4) :=
  tx 1 (Bichar.vel (g z) (N u z))

private lemma spgrad (f : V 4 → ℝ) (z : V 4) (w : V 3) :
    sp (grad f z) ⬝ᵥ w = fderiv ℝ f z (tx 0 w) := by
  rw [← grad_dot, dot_tx, mul_zero, zero_add]

private lemma N_dot (z : V 4) (w : V 3) :
    N u z ⬝ᵥ w = fderiv ℝ (roof u).gap z (tx 0 w) :=
  spgrad _ _ _

private lemma deriv_split (z w : V 4) :
    fderiv ℝ (roof u).gap z w =
      w 0 * fderiv ℝ (roof u).gap z (tx 1 0) + N u z ⬝ᵥ sp w := by
  rw [N_dot, ← smul_eq_mul, ← map_smul, ← map_add, ← tx_smul, ← tx_add,
    mul_one, add_zero, smul_zero, zero_add, tx_sp]

private lemma defect_eq (z : V 4) :
    defect g u z = fderiv ℝ (roof u).gap z (tx 1 0) + Bichar.ham (g z) (N u z) := by
  rw [← grad_dot, dot_tx, dotProduct_zero, add_zero, mul_one]
  rfl

namespace Front
variable (F : Front u)
include F

private lemma Npt (hx : q.2 ≠ 0) :
    N u ((roof u).pt q.1 q.2) = normal q.2 (jet u q) := by
  refine dot_ext3 fun w => ?_
  change N u (place q (u q)) ⬝ᵥ w = _
  rw [N_dot, F.gap_formula hx (F.pos q), zero_mul, sub_zero]
  rfl

private lemma pitch (t x) :
    let n := N u ((roof u).pt t x)
    n ⬝ᵥ angle x = 1 ∧ n ≠ 0 ∧ (roof u).p t x = angle n := by
  have e : (roof u).pt t x = (roof u).pt t (angle x) := by
    rw [Sheet.pt, Sheet.pt, F.canRoof.phase]
  rw [e, show N u _ = _ from F.Npt (q := (t,angle x)) (angle_ne _)]
  exact ⟨by simpa using normal_radial (angle x) (jet u (t,angle x)), normal_ne _ _, rfl⟩

private lemma facing (t x) :
    (roof u).facing t x = (rad (N u ((roof u).pt t x)))⁻¹ := by
  obtain ⟨a,b,c⟩ := F.pitch t x
  rw [Sheet.facing, c, angle_eq_dir b, dir, smul_dotProduct, a, smul_eq_mul, mul_one]

public lemma face (t x) : 0 < (roof u).facing t x := by
  rw [F.facing]
  exact inv_pos.mpr (rad_pos_iff.mpr (F.pitch t x).2.1)

private lemma p_eq (t x) :
    (roof u).p t x = (roof u).facing t x • N u ((roof u).pt t x) := by
  obtain ⟨-,b,c⟩ := F.pitch t x
  rw [F.facing, c, angle_eq_dir b]
  rfl

public lemma p_normal (hx : q.2 ≠ 0) :
    (roof u).p q.1 q.2 = (roof u).facing q.1 q.2 • normal q.2 (jet u q) := by
  rw [F.p_eq, F.Npt hx]

public lemma radGraph : (roof u).radGraph.Reg 3 univ :=
  ⟨fun {_ _} _ _ => F.pos _, fun {_ _} _ hx => F.cd (unit_ne hx)⟩

private lemma gap_pt (t x) : (roof u).gap ((roof u).pt t x) = 0 := by
  have e : (roof u).pt t x = (roof u).pt t (angle x) := by
    rw [Sheet.pt, Sheet.pt, F.canRoof.phase]
  rw [e, (roof u).pt_eq _ (rad_angle _)]
  exact F.radGraph.gap_pt (mem_univ _) (rad_angle _)

private lemma eqn_iff (hx : q.2 ≠ 0) (hp : 0 < μ) :
    fderiv ℝ u q (μ⁻¹,0) = ham g μ (q, jet u q) ↔ defect g u ((roof u).pt q.1 q.2) = 0 := by
  rw [defect_eq, F.Npt hx]
  change _ ↔ fderiv ℝ _ (place q (u q)) _ + _ = _
  rw [F.gap_formula hx (F.pos q), dotProduct_zero, zero_sub, one_mul,
    neg_add_eq_zero, show ((μ⁻¹,0) : Base) = μ⁻¹ • (1,0) by simp,
    map_smul, smul_eq_mul, ham, div_eq_inv_mul,
    mul_right_inj' (inv_ne_zero hp.ne')]
  rfl

end Front

/-! Work at an arbitrary spacetime point on the graph. -/

private structure Touch (g : Met) (u : Base → ℝ) (z : V 4) : Prop where
  gap : (roof u).gap z = 0
  cd : ContDiffAt ℝ 2 (roof u).gap z
  off : sp z ≠ 0
  reg : Regular g z
  ne : N u z ≠ 0
  null : defect g u z = 0

variable {z : V 4}

private lemma Solves.touch (S : Solves g μ u) (h : (roof u).gap z = 0) :
    Touch g u z := by
  have e : (roof u).pt (base z).1 (base z).2 = z :=
    ((roof u).pt_eq _ (rad_angle _)).trans (RadGraph.proj_eq h)
  have hx : (base z).2 ≠ 0 := angle_ne _
  refine ⟨h, (S.radGraph.cd_gap_zero (mem_univ _) h).of_le (by decide),
    S.radGraph.sp_ne (mem_univ _) h, ?_, ?_, ?_⟩ <;> rw [← e]
  · exact S.reg ..
  · exact (S.pitch ..).2.1
  · exact (S.eqn_iff hx S.scale).mp (S.eqn hx)

private lemma Solves.conormal (S : Solves g μ u) (t x v) :
    (roof u).cov g t x ⬝ᵥ v =
    (roof u).facing t x * fderiv ℝ (roof u).gap ((roof u).pt t x) v := by
  let y := (roof u).pt t x
  have d : _ = -Bichar.ham (g y) (N u y) :=
    eq_neg_of_add_eq_zero_left ((defect_eq y).symm.trans (S.touch (S.gap_pt t x)).null)
  change tx (-Bichar.ham (g y) ((roof u).p t x)) ((roof u).p t x) ⬝ᵥ v = _
  rw [deriv_split, d, dotProduct_comm, dot_tx, S.p_eq, ham_smul _ _ (S.face t x).le,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (sp v)]
  ring

namespace Touch
variable (h : Touch g u z)
include h

private lemma cdG : ContDiffAt ℝ 1 (grad (roof u).gap) z :=
  h.cd.grad (by decide)

private lemma cdN : ContDiffAt ℝ 1 (N u) z := h.cdG.sp

private lemma cdPair : ContDiffAt ℝ 1 (fun y => (g y, N u y)) z :=
  (h.reg.cd.of_le (by decide)).prodMk h.cdN

private lemma cdDefect : ContDiffAt ℝ 1 (defect g u) z := by
  have a := Bichar.cd_ham (n := 1) h.reg.sliced h.ne
  have b := a.comp z (f := fun y => (g y, N u y)) h.cdPair
  exact (contDiffAt_pi.mp h.cdG 0).add b

private lemma cdGen : ContDiffAt ℝ 1 (gen g u) z := by
  have a := Bichar.cd_vel (n := 1) h.reg.sliced h.ne
  have b := a.comp z (f := fun y => (g y, N u y)) h.cdPair
  exact contDiffAt_const.tx b

private lemma tangent : fderiv ℝ (roof u).gap z (gen g u z) = 0 := by
  rw [deriv_split, gen, tx_zero, one_mul, sp_tx, dot_vel h.reg.sliced h.ne,
    ← defect_eq, h.null]

private def link (g : Met) (u : Base → ℝ) (z : V 4) : ℝ :=
  fderiv ℝ (defect g u) z (tx 0 (base z).2)

private lemma axis : ContDiffAt ℝ 1 (fun y => tx 0 (base y).2) z :=
  contDiffAt_const.tx (RadGraph.cd_base h.off).snd

private lemma cLink : ContinuousAt (link g u) z :=
  (h.cdDefect.fderiv_right (by decide : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.clm_apply
    h.axis.continuousAt

private lemma proportional (s : Solves g μ u) (w : V 4) :
    fderiv ℝ (defect g u) z w = fderiv ℝ (roof u).gap z w * link g u z := by
  let P := (roof u).radGraph.proj
  have ep : P = fun y => y - (roof u).gap y • tx 0 (base y).2 :=
    funext fun y => (eq_sub_iff_add_eq.mpr (add_comm .. |>.trans (sub_eq_iff_eq_add.mp
      ((roof u).radGraph.sub_proj y)).symm))
  have pd := (hasFDerivAt_id z).sub
    ((h.cd.differentiableAt (by decide)).hasFDerivAt.smul h.axis.differentiableAt_one.hasFDerivAt)
  have b : HasFDerivAt (defect g u) (fderiv ℝ (defect g u) z) (P z) := by
    rw [show P z = z from RadGraph.proj_eq h.gap]
    exact h.cdDefect.differentiableAt_one.hasFDerivAt
  have e := b.comp z (by rw [ep]; exact pd)
  rw [show defect g u ∘ P = fun _ => 0 from funext fun y =>
    (s.touch (s.radGraph.gap_proj (mem_univ _))).null] at e
  have eq := DFunLike.congr_fun (e.unique (hasFDerivAt_const _ _)) w
  simpa [h.gap, sub_eq_zero, link] using eq

private lemma force_link (s : Solves g μ u) :
    fderiv ℝ (N u) z (gen g u z) =
      force g z (N u z) + link g u z • N u z := by
  refine (force_defect h.reg h.cd h.ne).trans (congrArg (force g z (N u z) + ·) ?_)
  change sp (grad (defect g u) z) = _
  refine dot_ext3 fun w => ?_
  rw [spgrad, h.proportional s, smul_dotProduct, N_dot, smul_eq_mul, mul_comm]

end Touch

namespace Solves

/-! Construct curves in the graph with generator velocity. -/

private def chart (u : Base → ℝ) := (roof u).radGraph.pt

private def baseV (g : Met) (u : Base → ℝ) (q : Base) :=
  fderiv ℝ base (chart u q) (gen g u (chart u q))

variable (s : Solves g μ u)
include s

private lemma ch_gap (hx : rad q.2 = 1) : (roof u).gap (chart u q) = 0 :=
  s.radGraph.gap_pt (mem_univ _) hx

private lemma ch_cd (hx : rad q.2 = 1) : ContDiffAt ℝ 1 (chart u) q :=
  (s.radGraph.cd_pt (mem_univ _) hx).of_le (by decide)

private lemma ch_base (hx : rad q.2 = 1) : base (chart u q) = q :=
  s.radGraph.base_pt (mem_univ _) hx

private lemma ch_push (hx : rad q.2 = 1) :
    fderiv ℝ (chart u) q (baseV g u q) = gen g u (chart u q) := by
  have h := s.touch (s.ch_gap hx)
  have a := RadGraph.fderiv_pt_base h.off h.gap (h.cd.differentiableAt (by decide))
    (by rw [s.ch_base hx]; exact (s.ch_cd hx).differentiableAt_one) h.tangent
  rw [s.ch_base hx] at a
  exact a

private lemma vform (hx : rad q.2 = 1) :
    baseV g u q = (1, Graph.turn q.2 (u q) (gen g u (place q (u q)))) := by
  have e : chart u q = place q (u q) := (Graph.place_pt (roof u).radGraph hx).symm
  rw [baseV, e, Graph.fderiv_base_place _ (s.pos q)]
  rfl

private lemma cdV (hx : rad q.2 = 1) : ContDiffAt ℝ 1 (baseV g u) q := by
  have h := s.touch (s.ch_gap hx)
  exact ((((RadGraph.cd_base (k := 2) h.off).fderiv_right (by decide)).comp q
    (s.ch_cd hx)).clm_apply (h.cdGen.comp q (s.ch_cd hx)))

private lemma good : SphereField.Good (fun q => (baseV g u q).2) 1 univ where
  cd _ hx := (s.cdV hx).snd
  tangent {t x} _ hx := by
    rw [s.vform hx]
    simpa only [angle_eq hx] using Graph.turn_tangent x _ _
  one_le := le_rfl
  le_infty := by decide
  interval := isPreconnected_univ
  zero_mem := mem_univ _

private lemma trajectory (a : ℝ) (x : V 3) :
    ∃ Z : ℝ → V 4, Z a = (roof u).pt a x ∧
      ∀ t, Z t 0 = t ∧ (roof u).gap (Z t) = 0 ∧ HasDerivAt Z (gen g u (Z t)) t := by
  let q (t : ℝ) := (t, (odeC (fun p => (baseV g u p).2)).flow a (angle x) t)
  refine ⟨chart u ∘ q, ?_, fun t => ?_⟩
  · have e : q a = (a, angle x) := Prod.ext rfl (Evolution.flow_self ..)
    rw [Function.comp_apply, e, chart, ← (roof u).pt_eq _ (rad_angle _),
      Sheet.pt, s.canRoof.phase]
    rfl
  · have hx : rad (q t).2 = 1 :=
      s.good.rad_flow (mem_univ a) (mem_univ t) (rad_angle x)
    have d : HasDerivAt q (baseV g u (q t)) t := by
      refine ((hasDerivAt_id' t).prodMk (s.good.hasDerivAt_flow
        (mem_univ a) (mem_univ t) (rad_angle x))).congr_deriv (Prod.ext ?_ rfl)
      rw [s.vform hx]
    refine ⟨rfl, s.ch_gap hx, ?_⟩
    rw [Function.comp_apply, ← s.ch_push hx]
    exact (s.ch_cd hx).differentiableAt_one.hasFDerivAt.comp_hasDerivAt t d

private lemma invariant (a : ℝ) (x : V 3) (b : ℝ) :
    Lives g a ((roof u).phase a x) b ∧
    pRay g a ((roof u).phase a x) b = (roof u).phase b ((roof u).step g a x b) := by
  obtain ⟨Z, Za, h⟩ := s.trajectory a x
  have T t := s.touch (h t).2.1
  have dz t := (h t).2.2
  have tz t : tx t (sp (Z t)) = Z t := by
    simpa only [(h t).1] using tx_sp (Z t)
  let c := Touch.link g u ∘ Z
  have cc : Continuous c :=
    continuous_iff_continuousAt.mpr fun t => (T t).cLink.comp (dz t).continuousAt
  let r (t : ℝ) := (roof u).facing a x * Real.exp (-(∫ y in a..t, c y))
  have rp t : 0 < r t := mul_pos (s.face a x) (Real.exp_pos _)
  have rd t : HasDerivAt r (-(r t * c t)) t := by
    rw [← mul_neg, show r t = _ * _ from rfl, mul_assoc]
    exact (cc.integral_hasStrictDerivAt a t).hasDerivAt.neg.exp.const_mul _
  let e t := rescale (r t) (sp (Z t), N u (Z t))
  have ea : e a = (roof u).phase a x := by
    simp only [e, Za, r, intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one]
    exact Prod.ext ((roof u).sp_pt a x) (s.p_eq a x).symm
  have sol : (rays g).Sol e (uIcc a b) := by
    intro t _
    refine ⟨⟨?_, smul_ne_zero (rp t).ne' (T t).ne⟩, HasDerivAt.hasDerivWithinAt ?_⟩
    · change Regular g (tx t (sp (Z t)))
      rw [tz]
      exact (T t).reg
    · have dn : HasDerivAt (N u ∘ Z) (force g (Z t) (N u (Z t)) + c t • N u (Z t)) t :=
        ((T t).cdN.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (dz t)).congr_deriv
          ((T t).force_link s)
      have d := (dz t).sp.prodMk ((rd t).smul dn)
      simp only [smul_add, smul_smul, neg_smul, Function.comp_apply, add_neg_cancel_right,
        gen, sp_tx] at d
      change HasDerivAt e (field g (t,rescale (r t) _)) t
      rw [field_rescale (rp t), field]
      simp only [tz]
      exact d
  obtain ⟨live, endpt⟩ := Bichar.follows sol ea
  refine ⟨live, ?_⟩
  rw [Sheet.step, pRay, endpt]
  change normed (rescale (r b) _) = _
  rw [normed_rescale (rp b)]
  let y := angle (sp (Z b))
  have ey : (roof u).pt b y = Z b := by
    rw [(roof u).pt_eq _ (rad_angle _)]
    have p := RadGraph.proj_eq (T b).gap
    rwa [RadGraph.proj, RadGraph.base, (h b).1] at p
  change _ = (roof u).phase b y
  exact Prod.ext (by simp [← ey]) (by
    change dir (N u (Z b)) = (roof u).p b y
    rw [(s.pitch b y).2.2, ey, angle_eq_dir (T b).ne])

private lemma regRoof : (roof u).Reg 2 := by
  intro t x hx
  let q : Base := (t,x)
  let θ : Base → V 3 := fun y => angle y.2
  let b : Base → Base := fun y => (y.1, θ y)
  have a : ContDiffAt ℝ 2 θ q :=
    (contDiffAt_angle (unit_ne hx)).comp q contDiffAt_snd
  have U := s.cd (q := b q) (angle_ne _)
  have j : ContDiffAt ℝ 2 (jet u) (b q) :=
    (U.of_le (by decide)).prodMk (U.fderiv_right (by decide))
  have n : ContDiffAt ℝ 2 (fun y => normal (θ y) (jet u (b y))) q :=
    (cd_normal (a := jet u (b q)) (angle_ne _) (s.pos (b q)).ne').comp q
      (f := fun y => (θ y, jet u (b y)))
      (a.prodMk (j.comp q (contDiffAt_fst.prodMk a)))
  exact ((s.cd (q := q) (unit_ne hx)).of_le (by decide)).prodMk
    ((contDiffAt_angle (normal_ne _ _)).comp q (f := fun y => normal (θ y) (jet u (b y))) n)

public lemma valid : (roof u).Valid g where
  canonical := s.canRoof
  pos _ _ := s.pos _
  unit _ _ := rad_angle _
  facing_ne t x := (s.face t x).ne'
  reg := s.regRoof
  conormal := s.conormal
  lives t x a := (s.invariant t x a).1
  invariant t x a := (s.invariant t x a).2

end Solves

/-! Conversely, extract the scalar HJ equation on a sufficiently smooth sheet. -/

private def height (h : Sheet) (q : Base) := (h.state q).1

variable {h : Sheet}

private lemma smooth_height (hc : h.Canonical) {k : ℕ∞ω} (hr : h.Reg k) :
    Smooth k (height h) := by
  intro q hx
  have e : h.state = h.state ∘ fun y => (y.1, angle y.2) := funext fun y => (hc y.1 y.2).symm
  have a : ContDiffAt ℝ k h.state q := by
    rw [e]
    exact (hr q.1 (rad_angle q.2)).comp q (contDiffAt_fst.prodMk
      ((contDiffAt_angle hx).comp q contDiffAt_snd))
  exact a.fst

private lemma per_height {P} (hp : h.shift P = h) : Function.Periodic (height h) (P,0) := by
  intro q
  rw [show q + (P, 0) = (q.1 + P,q.2) by cases q; simp]
  exact congrArg (fun w => (Sheet.state w q).1) hp

private lemma solves_height (hp : 0 < μ) (hv : h.Valid g)
    (face : ∀ t x, 0 < h.facing t x) (hi : h.Reg 3) :
    Solves g μ (height h) := by
  have f : Front (height h) :=
    ⟨fun _ => hv.pos .., fun t x => congrArg Prod.fst (hv.canonical t x),
      smooth_height hv.canonical hi⟩
  refine ⟨f, hp, fun t x => (hv.lives t x t).start.1, fun {q} hx => (f.eqn_iff hx hp).mpr ?_⟩
  let y := h.pt q.1 q.2
  let p := h.p q.1 q.2
  let c := h.facing q.1 q.2
  have e τ v : -Bichar.ham (g y) p * τ + p ⬝ᵥ v = c * fderiv ℝ h.gap y (tx τ v) := by
    have a := hv.conormal q.1 q.2 (tx τ v)
    rw [Sheet.cov, Bichar.cov, dot_tx, sp_wav] at a
    exact a
  have ep : p = c • N (height h) y := by
    refine dot_ext3 fun v => ?_
    have a := e 0 v
    rw [mul_zero, zero_add] at a
    rw [smul_dotProduct, N_dot, a]
    rfl
  have a := e 1 0
  rw [dotProduct_zero, add_zero, mul_one, ep, ham_smul _ _ (face ..).le, ← mul_neg] at a
  rw [defect_eq]
  exact eq_neg_iff_add_eq_zero.mp (mul_left_cancel₀ (face ..).ne' a).symm

end

/-!
# Continuation from a closed scalar estimate with no extremizer

This step is fairly independent of the estimate we will in fact use. We
go from 1 to 0 along a metric path, solving the scalar equation while
maintaining weighted bounds through order four.

Trick: if we have strict bunching using only *lower-order* bounds (i.e., the
part of the system of estimates only concerning low derivatives), then
thanks to ray-based local persistence we can afford loss of the fourth
derivative in compactness. The limit automatically upgrades to high
regularity, and the fourth bound passes by mean value. This also means
that to exclude equality we may freely differentiate!

A detail in compactness: fourth-order bound passes *even before*
upgrade with Lean's iterated derivative convention (fourth derivative
zero if the third fails to be differentiable). We get this by passing a
Lipschitz estimate for the third derivative in small neighborhoods.
Our continuation predicate only asks for C³ and the bounds through order
four. These already force high regularity, giving strict inequalities
which can then persist to nearby parameters.
-/

open Function (Periodic)
open SmoothBranching.Graph (place)

@[expose] public section

def offset (R : ℝ) (u : Base → ℝ) : Base → ℝ := fun q => u q - R

def Bounds (B : ℕ → V 3 → ℝ) (R : ℝ) (u : Base → ℝ) (m : ℕ) : Prop :=
  ∀ ⦃q : Base⦄, rad q.2 = 1 →
    ∀ k ≤ m, ‖iteratedFDeriv ℝ k (offset R u) q‖ ≤ B k q.2

structure Route (G : ℝ → Met) (μ R P : ℝ) (J : ℕ) (B : ℕ → V 3 → ℝ) : Prop where
  period : 0 < P
  large : 4 ≤ J
  pos (x) : rad x = 1 → ∀ k ≤ 4, 0 < B k x
  small (x) : rad x = 1 → B 0 x < R
  cont (k) : Continuous (B k)
  trial : Solves (G 1) μ (fun _ => R)
  shifts (s) : Bichar.shift P (G s) = G s
  regular {s} (hs : s ∈ Icc 0 1) (q : Base) {r} : |r-R| ≤ B 0 (angle q.2) →
    ContDiffAt ℝ (J+5 : ℕ) (fun v => G v.1 v.2) (s, place q r) ∧
    ∀ᶠ v in 𝓝 (s, place q r), Sliced (G v.1 v.2)
  strict {s u} : s ∈ Icc 0 1 → Solves (G s) μ u →
    Periodic u (P,0) → Bounds B R u 2 → (roof u).Strict (G s) 1 (J+5)
  exclude {s u} : s ∈ Icc 0 1 → Solves (G s) μ u →
    Smooth 6 u → Periodic u (P,0) → Bounds B R u 4 →
    ∀ ⦃q : Base⦄, rad q.2 = 1 →
      ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (offset R u) q‖ < B k q.2

end

variable {u : Base → ℝ} {B : ℕ → V 3 → ℝ} {R : ℝ} {q : Base} {m : ℕ}

public lemma Bounds.radius (h : Bounds B R u m)
    (can : ∀ t x, u (t,angle x) = u (t,x)) (q : Base) :
    |u q - R| ≤ B 0 (angle q.2) := by
  have a := h (q := (q.1, angle q.2)) (rad_angle _) 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, offset, can] at a

public lemma Bounds.mono (h : Bounds B R u m) {n : ℕ} (hn : n ≤ m) :
    Bounds B R u n := fun _ hx _ hi => h hx _ (hi.trans hn)

public lemma cd_offset {k : ℕ∞ω} (h : ContDiffAt ℝ k u q) (R) :
    ContDiffAt ℝ k (offset R u) q := h.sub contDiffAt_const

public lemma d_offset (R u q) : fderiv ℝ (offset R u) q = fderiv ℝ u q :=
  fderiv_sub_const _

/-! Extend bounds off the unit sphere by homogeneity. -/

private def res (x : V 3) : Base →L[ℝ] Base :=
  (ContinuousLinearMap.fst ..).prod ((rad x)⁻¹ • ContinuousLinearMap.snd ..)

private def extB (B : ℕ → V 3 → ℝ) (k : ℕ) (q : Base) : ℝ :=
  B k (angle q.2) * ‖res q.2‖^k

private lemma c_extB (hx : q.2 ≠ 0) {k} (hc : Continuous (B k)) :
    ContinuousAt (extB B k) q := by
  have cr : ContinuousAt res q.2 :=
    (ContinuousLinearMap.prodL ℝ).continuous.continuousAt.comp
      (f := fun x => (ContinuousLinearMap.fst ℝ ℝ (V 3),
        (rad x)⁻¹ • ContinuousLinearMap.snd ℝ ℝ (V 3)))
      (continuousAt_const.prodMk
        ((continuous_rad.continuousAt.inv₀ (rad_eq_zero.not.mpr hx)).smul continuousAt_const))
  have a := hc.continuousAt.comp (contDiffAt_angle (k := 0) hx).continuousAt
  exact (a.mul (cr.norm.pow k)).comp continuousAt_snd

private lemma extB_unit (hx : rad q.2 = 1) (k) : extB B k q = B k q.2 := by
  have e : res q.2 = ContinuousLinearMap.id .. := by
    rw [res, hx, inv_one, one_smul]
    rfl
  rw [extB, angle_eq hx, e, ContinuousLinearMap.norm_id, one_pow, mul_one]

private lemma Bounds.extendsOff (h : Bounds B R u m) (f : Front u) (c : Smooth m u)
    (hx : q.2 ≠ 0) {k} (hk : k ≤ m) :
    ‖iteratedFDeriv ℝ k (offset R u) q‖ ≤ extB B k q := by
  have eq : res q.2 q = (q.1, angle q.2) := by rw [angle_eq_dir hx]; rfl
  have off : offset R u = fun y => offset R u (res q.2 y) := by
    funext y
    change u (y.1,y.2) - R = u (y.1,(rad q.2)⁻¹ • y.2) - R
    conv_rhs => rw [← f.can, angle_smul (inv_pos.mpr (rad_pos_iff.mpr hx)), f.can]
  rw [off, iteratedFDeriv_comp_clm]
  · refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, eq]
    exact mul_le_mul_of_nonneg_right (h (rad_angle _) k hk) (pow_nonneg (norm_nonneg _) _)
  · rw [eq]
    exact (cd_offset (c (angle_ne _)) _).of_le (Nat.cast_le.mpr hk)

/-! ## Closedness of fourth-order bounds -/

private lemma limit_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : Ultrafilter ℕ) (f : ℕ → Base → Y) (g : Base → Y) (K : Base → ℝ)
    (hx : q.2 ≠ 0) (c : ContinuousAt K q)
    (t : ∀ y : Base, y.2 ≠ 0 → Tendsto (fun i => f i y) p (𝓝 (g y)))
    (d : ∀ i (y : Base), y.2 ≠ 0 → DifferentiableAt ℝ (f i) y)
    (b : ∀ i (y : Base), y.2 ≠ 0 → ‖fderiv ℝ (f i) y‖ ≤ K y) :
    ‖fderiv ℝ g q‖ ≤ K q := by
  refine le_of_forall_gt_imp_ge_of_dense fun C hC => norm_fderiv_le_of_lip' _
    (((norm_nonneg _).trans (b 0 q hx)).trans hC.le) ?_
  obtain ⟨r, hr, sub⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_snd.eventually_ne hx).and (c.eventually (eventually_lt_nhds hC)))
  filter_upwards [Metric.ball_mem_nhds q hr] with y hy
  refine le_of_tendsto ((t y (sub hy).1).sub (t q hx)).norm (.of_forall fun i => ?_)
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => d i z (sub hz).1)
    (fun z hz => (b i z (sub hz).1).trans (sub hz).2.le) (Metric.mem_ball_self hr) hy

private lemma freeze {Y : Type} {p : Filter ℕ} {l : Filter Y} {F : ℕ × Base → Y}
    (t : Tendsto F (p ×ˢ 𝓝 q) l) : Tendsto (fun i => F (i,q)) p l :=
  t.comp (tendsto_id.prodMk tendsto_const_nhds)

private lemma compactness (c : ∀ k, Continuous (B k)) (p : Ultrafilter ℕ)
    (f : ℕ → Base → ℝ) (fr : ∀ i, Front (f i)) (hi : ∀ i, Smooth 4 (f i))
    (bd : ∀ i, Bounds B R (f i) 4) :
    ∃ u : Base → ℝ, Bounds B R u 4 ∧
      (∀ q, Tendsto (fun i => f i q) p (𝓝 (u q))) ∧ Smooth 3 u ∧
      ∀ q : Base, q.2 ≠ 0 → Tendsto (fun i => fderiv ℝ (f i) q) p (𝓝 (fderiv ℝ u q)) := by
  let F := fun i => offset R (f i)
  let v (q : Base) := limUnder (p : Filter ℕ) (fun i => F i q)
  have t (q : Base) (hx : q.2 ≠ 0) : TendsCAt 3 p F v q := by
    obtain ⟨K, hK⟩ := ((finite_Iic 4).image (fun k => extB B k q)).bddAbove
    have be : ∀ᶠ y in 𝓝 q, ∀ k ∈ Iic 4, extB B k y < K + 1 :=
      (eventually_all_finite (finite_Iic 4)).mpr fun k hk =>
        (c_extB hx (c k)).eventually (eventually_lt_nhds
          (lt_add_of_le_of_pos (hK (mem_image_of_mem _ hk)) zero_lt_one))
    apply TendsCAt.ascoli (k := 3) (B := K+1)
    filter_upwards [tendsto_snd.eventually ((continuousAt_snd.eventually_ne hx).and be)]
      with y hy
    exact ⟨cd_offset (hi y.1 hy.1) _, jnorm_le_iff.mpr fun k hk =>
      ((bd _).extendsOff (fr _) (hi _) hy.1 hk).trans (hy.2 k hk).le⟩
  let u := fun q => v q + R
  have vu : offset R u = v := funext fun _ => add_sub_cancel_right ..
  have j (k : ℕ) (hk : k ≤ 3) (q : Base) (hx : q.2 ≠ 0) :
      Tendsto (fun i => iteratedFDeriv ℝ k (F i) q) p (𝓝 (iteratedFDeriv ℝ k v q)) :=
    freeze ((t q hx).tendsto_jet k (by exact_mod_cast hk))
  refine ⟨u, ?_, ?_, fun q hx => (t q hx).contDiffAt.add contDiffAt_const, ?_⟩
  · intro q hx k hk
    rw [vu]
    rcases hk.lt_or_eq with lt | rfl
    · exact le_of_tendsto (j k (Nat.le_of_lt_succ lt) q (unit_ne hx)).norm
        (.of_forall fun i => bd i hx k hk)
    · rw [show 4 = 3+1 from rfl, ← norm_fderiv_iteratedFDeriv, ← extB_unit (B := B) hx]
      refine limit_bound p _ _ _ (unit_ne hx) (c_extB (unit_ne hx) (c _))
        (j _ le_rfl) (fun i y hy => ?_) (fun i y hy => ?_)
      · exact (cd_offset (hi i hy) _).differentiableAt_iteratedFDeriv (by decide)
      · rw [norm_fderiv_iteratedFDeriv]
        exact (bd i).extendsOff (fr i) (hi i) hy hk
  · rintro ⟨s,x⟩
    have a := (t (s,angle x) (angle_ne _)).tendsto_apply tendsto_const_nhds
    dsimp only [v,F,offset] at a
    simp_rw [fun i => (fr i).can s x] at a
    simpa only [u,v,F,offset, sub_add_cancel] using a.add_const R
  · intro q hx
    have a := ((t q hx).fderiv_right (m := 0) (by decide)).tendsto_apply tendsto_const_nhds
    simpa only [← vu, F, d_offset] using a

/-! ## Propagate pointwise strict inequalities by compactness -/

private def slack (B : ℕ → V 3 → ℝ) (R : ℝ) (h : Sheet) (q : Base) : Prop :=
  0 < h.facing q.1 q.2 ∧
    ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (offset R (height h)) q‖ < B k q.2

variable {h : Sheet} {P : ℝ}

private lemma slack_period (hp : h.shift P = h) :
    Periodic (slack B R h) (P,0) := by
  intro y
  have u : Periodic (offset R (height h)) (P,0) :=
    fun x => congrArg (· - R) (per_height hp x)
  have e (k : ℕ) : iteratedFDeriv ℝ k (offset R (height h)) (y + (P,0)) =
      iteratedFDeriv ℝ k (offset R (height h)) y := by
    rw [← iteratedFDeriv_comp_add_right, funext u]
  simp_rw [slack, e, Prod.fst_add, Prod.snd_add, add_zero]
  rw [show h.facing (y.1 + P) y.2 = (h.shift P).facing y.1 y.2 from rfl, hp]

/-- Fundamental angles and times suffice to extract new solutions with bounds. -/
public lemma all_time {Z : Base → Prop} (hp : Periodic Z (P,0)) (p : 0 < P)
    (hp' : ∀ q ∈ Icc 0 P ×ˢ {x | rad x = 1}, Z q) (hx : rad q.2 = 1) : Z q := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico p q.1 0
  rw [← hp.zsmul (-m) q]
  apply hp'
  simpa [hx] using Ico_subset_Icc_self hm

private lemma slack_near {H : ℝ → Sheet} {s} (c : ∀ k, Continuous (B k))
    (hx : q.2 ≠ 0) (hs : slack B R (H s) q)
    (cd : ContDiffAt ℝ 4 (fun z => (H z.1).state z.2) (s,q)) :
    ∀ᶠ z in 𝓝 (s,q), slack B R (H z.1) z.2 := by
  have a : ContDiffAt ℝ 4 (fun z => (H z.1).facing z.2.1 z.2.2) (s,q) :=
    cd.snd.dotProduct ((contDiffAt_angle hx).comp (s,q)
      (f := fun z => z.2.2) contDiffAt_snd.snd)
  have b : ContDiffAt ℝ 4 (fun z => offset R (height (H z.1)) z.2) (s,q) :=
    cd.fst.sub contDiffAt_const
  have t : TendsCAt 4 (𝓝 s) (fun y => offset R (height (H y)))
      (offset R (height (H s))) q :=
    ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen b.tendsCAt
  refine (a.continuousAt.eventually (eventually_gt_nhds hs.1)).and ?_
  apply (eventually_all_finite (finite_Iic 4)).mpr
  intro k (hk : k ≤ 4)
  have d : ContinuousAt (fun z => iteratedFDeriv ℝ k (offset R (height (H z.1))) z.2) (s,q) := by
    rw [ContinuousAt, nhds_prod_eq]
    exact t.tendsto_jet k (by exact_mod_cast hk)
  exact d.norm.eventually_lt ((c k).continuousAt.comp continuousAt_snd.snd) (hs.2 _ hk)

private lemma solved {μ : ℝ} {g : Met} (hm : 0 < μ) (p : 0 < P)
    (hv : h.Valid g) (hp : h.shift P = h) (hi : h.Reg 3)
    (hs : ∀ q ∈ Icc 0 P ×ˢ {x | rad x = 1}, slack B R h q) :
    Solves g μ (height h) ∧ Periodic (height h) (P,0) ∧ Bounds B R (height h) 4 := by
  have a q (hx : rad q.2 = 1) : slack B R h q := all_time (slack_period hp) p hs hx
  refine ⟨solves_height hm hv (fun t x => ?_) hi, per_height hp,
    fun _ hx k hk => ((a _ hx).2 k hk).le⟩
  have b := (a (t,angle x) (rad_angle _)).1
  simpa only [Sheet.facing, Sheet.p, angle_angle, hv.canonical t x] using b

/-! ## Persistence at a solution -/

namespace Route
variable {G : ℝ → Met} {μ : ℝ} {J : ℕ} (r : Route G μ R P J B) {s : ℝ}
include r

private lemma six : 6 ≤ ((J+2 : ℕ) : ℕ∞ω) := by
  exact_mod_cast Nat.add_le_add_right r.large 2

private def Can (_r : Route G μ R P J B) (s : ℝ) : Prop :=
  ∃ u, Solves (G s) μ u ∧ Periodic u (P,0) ∧ Bounds B R u 4

private lemma open_upgrade [Sheet.ParameterAPI] (hs : s ∈ Icc 0 1)
    (S : Solves (G s) μ u) (hp : Periodic u (P,0)) (bd : Bounds B R u 4) :
    (roof u).Reg (J+2 : ℕ) ∧ Smooth 6 u ∧ ∀ᶠ y in 𝓝 s, r.Can y := by
  let H y := (roof u).persist (G y)
  have per : (roof u).Periodic (G s) P := ⟨r.period, r.shifts _, roof_period hp⟩
  obtain ⟨δ, _, succ⟩ := Sheet.persist_family (k := J+2)
    (Nat.le_add_left ..) (abs_one (α := ℝ)) S.valid per
    (r.strict hs S hp (bd.mono (by decide))) (.of_forall r.shifts)
    (fun t x _ => r.regular hs (t,x) (bd.radius S.can _))
  have e : H s = roof u := S.valid.persist
  have hi : (roof u).Reg (J+2 : ℕ) := e ▸ succ.self_of_nhds.1.reg
  have sm : Smooth 6 u := smooth_height S.valid.canonical (hi.of_le r.six)
  have sd : ∀ᶠ y in 𝓝 s, ∀ q ∈ Icc 0 P ×ˢ {x | rad x = 1}, slack B R (H y) q := by
    apply (isCompact_Icc.prod (isCompact_rad_eq 1)).eventually_forall_of_forall_eventually
    intro q hq
    refine slack_near r.cont (unit_ne hq.2) ?_
      ((succ.self_of_nhds.2 q.1 q.2 hq.2).of_le (le_trans (by decide) r.six))
    rw [e]
    exact ⟨S.face .., r.exclude hs S sm hp bd hq.2⟩
  refine ⟨hi, sm, ?_⟩
  filter_upwards [succ, sd] with y hy hs
  exact ⟨_, solved S.scale r.period hy.1.valid hy.1.periodic.sheet
    (hy.1.reg.of_le (le_trans (by decide) r.six)) hs⟩

omit r in
private lemma jointHam {q : Base} (hx : q.2 ≠ 0) {j : Jet} (hj : j.1 ≠ 0)
    (c : ContinuousAt (fun v => G v.1 v.2) (s, place q j.1))
    (sl : Sliced (G s (place q j.1))) :
    ContinuousAt (fun v : ℝ × Jet => ham (G v.1) μ (q,v.2)) (s,j) := by
  have a : ContinuousAt (fun v => G v.1 (place q v.2.1)) (s,j) :=
    c.comp (x := (s,j)) (f := fun v : ℝ × Jet => (v.1, place q v.2.1)) (continuousAt_fst.prodMk
      ((Graph.place_cd (k := 0) hx _).continuousAt.comp (x := (s,j))
          (f := fun v : ℝ × Jet => (q,v.2.1))
        (continuousAt_const.prodMk continuousAt_snd.fst)))
  have b : ContinuousAt (fun v => normal q.2 v.2) (s,j) :=
    (cd_normal (k := 0) hx hj).continuousAt.comp (x := (s,j)) (f := fun v : ℝ × Jet => (q.2,v.2))
      (continuousAt_const.prodMk continuousAt_snd)
  have h := Bichar.cd_ham (n := 0) sl (normal_ne q.2 j)
  exact (h.continuousAt.comp (x := (s,j))
    (f := fun v : ℝ × Jet => (G v.1 (place q v.2.1), normal q.2 v.2))
    (a.prodMk b)).div_const μ

private lemma closed [Sheet.ParameterAPI] {a : ℕ → ℝ}
    (ha : ∀ i, a i ∈ Icc 0 1) (ts : Tendsto a atTop (𝓝 s)) (w : ∀ i, r.Can (a i)) :
    r.Can s := by
  have hs := isClosed_Icc.mem_of_tendsto ts (.of_forall ha)
  choose U S hp bd using w
  have hi i := (r.open_upgrade (ha i) (S i) (hp i) (bd i)).2.1
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨v,b,t,c,d⟩ := compactness r.cont p U (fun i => (S i).toFront)
    (fun i _ hx => (hi i hx).of_le (by decide)) bd
  have can τ x : v (τ, angle x) = v (τ,x) :=
    tendsto_nhds_unique_of_eventuallyEq (t _) (t _) (.of_forall fun i => (S i).can ..)
  have pos q : 0 < v q := by
    simpa using (neg_le_abs _).trans_lt ((b.radius can q).trans_lt (r.small _ (rad_angle _)))
  have near q := r.regular hs q (b.radius can q)
  have reg q : Regular (G s) (place q (v q)) := by
    refine ⟨?_, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (near q).2⟩
    refine (((near q).1.of_le ?_).comp _ (f := fun z => (s,z))
      (contDiffAt_const.prodMk contDiffAt_id))
    exact_mod_cast (show 2 ≤ J+5 by omega)
  refine ⟨v, ⟨⟨pos, can, c⟩, r.trial.scale, fun τ x => reg (τ,x), ?_⟩,
    (fun q => tendsto_nhds_unique_of_eventuallyEq (t _) (t _) (.of_forall fun i => hp i q)), b⟩
  intro q hx
  have tj : Tendsto (fun i => (a i, jet (U i) q)) p (𝓝 (s, jet v q)) :=
    (ts.mono_left (Ultrafilter.of_le _)).prodMk_nhds ((t q).prodMk_nhds (d q hx))
  have tg := (jointHam (μ := μ) (G := G) (j := jet v q) hx (pos q).ne'
    (near q).1.continuousAt (reg q).sliced).tendsto.comp tj
  have td := ((ContinuousLinearMap.apply ℝ ℝ ((μ⁻¹,0) : Base)).continuous.tendsto
    (fderiv ℝ v q)).comp (d q hx)
  exact tendsto_nhds_unique_of_eventuallyEq
    td tg (.of_forall fun i => (S i).eqn hx)

/-- Continue to the target metric. -/
public theorem finish [Sheet.ParameterAPI] :
    ∃ u, Solves (G 0) μ u ∧ Periodic u (P,0) ∧ Bounds B R u 4 ∧
      (roof u).Reg (J+2 : ℕ) := by
  let I := Icc (0:ℝ) 1
  let W : Set I := {s | r.Can s}
  have cl : IsClopen W := by
    refine ⟨isSeqClosed_iff_isClosed.mp ?_, isOpen_iff_mem_nhds.mpr ?_⟩
    · intro a s ha ts
      exact r.closed (fun i => (a i).property) (continuous_subtype_val.continuousAt.tendsto.comp ts) ha
    · rintro y ⟨u,S,hp,bd⟩
      exact continuous_subtype_val.continuousAt.eventually
        (r.open_upgrade y.property S hp bd).2.2
  have ne : W.Nonempty := by
    refine ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, _, r.trial, fun _ => rfl, ?_⟩
    intro q hx k hk
    rw [show offset R (fun _ => R) = 0 from funext fun _ => sub_self _,
      iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact (r.pos _ hx k hk).le
  have : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h0 : (0:ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  obtain ⟨u,S,hp,bd⟩ : (⟨0,h0⟩ : I) ∈ W := by rw [cl.eq_univ ne]; trivial
  exact ⟨u,S,hp,bd,(r.open_upgrade h0 S hp bd).1⟩

end Route

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Horn
