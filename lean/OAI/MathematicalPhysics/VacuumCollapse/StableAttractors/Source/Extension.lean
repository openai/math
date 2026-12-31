module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

-- internal

/-!
# Extension of frame charts

Existence of `Pose.Extension`. After preliminaries on the open set of
valid poses, we prove a germ isotopy extension lemma (for linear
homotopies), smoothly in parameters. We apply it separately to the
angular and vertical coordinate changes, then compose. The diagonal
positivity ensures both homotopies stay nonsingular.

Used and API re-exported (names without `_aux`) in `PoseAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

open scoped Accelerate FastAdditive

set_option autoImplicit false
noncomputable section

open Cyl Filter Topology Set

variable {c : Config}

namespace Pose

public theorem eventually_axes {z : Pose c} {a : ℝ}
    (hz : ∀ i j, j ≠ i → |z.axes j i| < a * z.axes i i) :
    ∀ᶠ w in 𝓝 z, ∀ i j, j ≠ i → |w.axes j i| < a * w.axes i i := /-impl-/ by
  have ca (i j) : ContinuousAt (fun w : Pose c => w.axes i j) z :=
    (continuousAt_pi.mp (continuousAt_pi.mp (Pose.smooth_axes z).continuousAt i) j)
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun h =>
    (ca j i).abs.eventually_lt (continuousAt_const.mul (ca i i)) (hz i j h)

public theorem isOpen_valid_aux : IsOpen {z : Pose c | z.Valid} := /-impl-/ by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  change z.Valid at hz
  have c₁ : ContinuousAt (fun w : Pose c => ‖w.model focus - focus‖) z :=
    (((smooth_model z focus).left.continuousAt).sub continuousAt_const).norm
  have c₂ : ContinuousAt Pose.slope z := (continuous_apply _).continuousAt
  filter_upwards [c₁.eventually (gt_mem_nhds hz.near), c₂.eventually (lt_mem_nhds hz.pos),
    eventually_axes hz.axes] using fun _ a b c => ⟨a, b, c⟩

public theorem axes_facts {A : Mat 2} (ha : ∀ i j, j ≠ i → |A j i| < 0.2 * A i i) :
    (∀ i, 0 < A i i) ∧ 0 < A.det := /-impl-/ by
  have hp (i) : 0 < A i i := by
    obtain ⟨j, hj⟩ := exists_ne i
    linarith only [ha i j hj, abs_nonneg (A j i)]
  have h (i j) (hne : j ≠ i) : |A j i| < A i i := by linarith only [ha i j hne, hp i]
  refine ⟨hp, ?_⟩
  rw [Mat.det, Matrix.det_fin_two, sub_pos]
  apply (le_abs_self _).trans_lt
  rw [abs_mul, mul_comm]
  exact mul_lt_mul'' (h 0 1 (by decide)) (h 1 0 (by decide)) (abs_nonneg _) (abs_nonneg _)

namespace Valid
variable {z : Pose c} (hz : z.Valid)
include hz

public theorem eventually_aux : ∀ᶠ w in 𝓝 z, w.Valid :=
  isOpen_valid_aux.mem_nhds hz

public theorem axes_pos_aux (i : Fin 2) : 0 < z.axes i i := (axes_facts hz.axes).1 i
public theorem axes_det_aux : 0 < z.axes.det := (axes_facts hz.axes).2

end Valid
end Pose

-- begin internal

namespace Extending
open scoped Est

/-! ## General isotopy lemma -/

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cutoff on the open set U ∪ V, one near U\V, zero near V\U. -/
theorem cutoff [FiniteDimensional ℝ P] {U V : Set P}
    (hu : IsOpen U) (hv : IsOpen V) :
    ∃ χ : P → ℝ, ∀ x ∈ U ∪ V, CAt ⊤ χ x ∧
      (x ∉ U → ∀ᶠ y in 𝓝 x, χ y = 0) ∧ (x ∉ V → ∀ᶠ y in 𝓝 x, χ y = 1) := by
  obtain ⟨a, rfl, ha, ra⟩ := hu.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, rfl, hb, rb⟩ := hv.exists_contDiff_support_eq (n := ⊤)
  let f x := (3 * a x) / (a x + b x) - 1
  refine ⟨Real.smoothTransition ∘ f, fun x hx => ?_⟩
  have ax : 0 ≤ a x := (ra ⟨x, rfl⟩).1
  have bx : 0 ≤ b x := (rb ⟨x, rfl⟩).1
  have pos : 0 < a x + b x := hx.elim
    (fun h => add_pos_of_pos_of_nonneg (lt_of_le_of_ne ax (Ne.symm h)) bx)
    (fun h => add_pos_of_nonneg_of_pos ax (lt_of_le_of_ne bx (Ne.symm h)))
  have hf : CAt ⊤ f x :=
    (((contDiffAt_const.mul ha.contDiffAt).div
      (ha.contDiffAt.add hb.contDiffAt) pos.ne').sub contDiffAt_const)
  refine ⟨Real.smoothTransition.contDiff.contDiffAt.comp _ hf, ?_, ?_⟩
  · intro h
    have hz : a x = 0 := not_ne_iff.mp h
    have lt : f x < 0 := by simp [f, hz]
    exact (hf.continuousAt.eventually (gt_mem_nhds lt)).mono fun _ hy =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  · intro h
    have hz : b x = 0 := not_ne_iff.mp h
    have lt : 1 < f x := by
      dsimp only [f]
      rw [lt_sub_iff_add_lt, lt_div_iff₀ pos]
      linarith only [pos, hz]
    exact (hf.continuousAt.eventually (lt_mem_nhds lt)).mono fun _ hy =>
      Real.smoothTransition.one_of_one_le (le_of_lt hy)

/-- The linear isotopy for an endpoint map f. -/
def iso (f : P × E → E) (q : (P × ℝ) × E) : E :=
  q.2 + q.1.2 • (f (q.1.1, q.2) - q.2)

/-- Data for extending an isotopy germ. Parameter domain D; want equality
of germs for parameters in S, and support in W × ball(0, r). -/
structure Can (f : P × E → E) (D S W : Set P) (r : ℝ) : Prop where
  closed : IsClosed S
  openW : IsOpen W
  smooth : ∀ q, CAt ⊤ f q
  ok : ∀ p ∈ D ∩ S, p ∈ W ∧ ‖f (p, 0)‖ < r ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (fderiv ℝ (fun x => iso f ((p, t), x)) 0)
  openD : IsOpen D

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
variable {f : P × E → E} {D S W : Set P} {r : ℝ}

/-- Extend the true velocity in a neighborhood of the moving origin.
Compose with the minimum-norm inverse, cut off on the region of smoothness. -/
theorem velocity (hf : Can f D S W r) :
    ∃ v : (P × ℝ) × E → E,
      (∀ p ∈ D, ∀ t x, CAt ⊤ v ((p, t), x)) ∧
      (∀ p ∈ D, ∀ t x, (p ∉ W ∨ r ≤ ‖x‖) → v ((p, t), x) = 0) ∧
      (∀ p ∈ D ∩ S, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q in 𝓝 ((p, t), 0),
        v (q.1, iso f q) = f (q.1.1, q.2) - q.2) := by
  let i := paramInv (iso f) 0
  let G := {q : (P × ℝ) × E | q.1.1 ∈ S ∧ q.1.2 ∈ Icc (0 : ℝ) 1 ∧
      q.2 = iso f (q.1, 0)}
  let U := interior {q | q.1.1 ∈ W ∧ ‖q.2‖ < r ∧ CAt ⊤ i q}
  have hi (q) : CAt ⊤ (iso f) q := by
    unfold iso
    est [hf.smooth]
  have ci : Continuous (iso f) := continuous_iff_continuousAt.mpr fun q => (hi q).continuousAt
  have hinv p (hp : p ∈ D ∩ S) t (ht : t ∈ Icc (0 : ℝ) 1) :=
    paramInv_spec (.of_forall hi) le_top ((hf.ok p hp).2.2 t ht)
  have hc : IsClosed G := (hf.closed.preimage continuous_fst.fst).inter
    ((isClosed_Icc.preimage continuous_fst.snd).inter
      (isClosed_eq continuous_snd (ci.comp (continuous_fst.prodMk continuous_const))))
  have cov : ∀ q, q.1.1 ∈ D → q ∈ U ∪ Gᶜ := by
    rintro ⟨⟨p, t⟩, x⟩ hp
    by_cases g : ((p, t), x) ∈ G
    · left
      obtain ⟨ps, ht, hx⟩ := g
      change x = iso f ((p, t), 0) at hx
      subst x
      obtain ⟨pw, pf, -⟩ := hf.ok p ⟨hp, ps⟩
      have lt : ‖iso f ((p, t), 0)‖ < r := by
        simpa [iso, norm_smul, abs_of_nonneg ht.1] using lt_of_le_of_lt
          (mul_le_of_le_one_left (norm_nonneg _) ht.2) pf
      exact mem_interior_iff_mem_nhds.mpr
        ((continuousAt_fst.fst.eventually (hf.openW.mem_nhds pw)).and
          ((continuousAt_snd.norm.eventually (gt_mem_nhds lt)).and
            ((hinv p ⟨hp, ps⟩ t ht).2.mono fun _ h => h.1)))
    · exact .inr g
  obtain ⟨χ, hχ⟩ := cutoff (U := U) isOpen_interior hc.isOpen_compl
  refine ⟨fun q => χ q • (f (q.1.1, i q) - i q), ?_, ?_, ?_⟩
  · intro p hp t x
    obtain ⟨c, e, -⟩ := hχ _ (cov ((p, t), x) hp)
    by_cases h : ((p, t), x) ∈ U
    · have h' := (interior_subset h).2.2
      est [hf.smooth]
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [e h] with q hq
      simp [hq]
  · intro p hp t x e
    have no : ((p, t), x) ∉ U := by
      intro h
      obtain ⟨pw, lt, -⟩ := interior_subset h
      exact e.elim (· pw) (not_le.mpr lt)
    have zero := ((hχ _ (cov _ hp)).2.1 no).self_of_nhds
    simp [zero]
  · intro p hp t ht
    have one := (hχ _ (cov ((p, t), iso f ((p, t), 0)) hp.1)).2.2 (not_not.mpr ⟨hp.2, ht, rfl⟩)
    filter_upwards [(continuousAt_fst.prodMk ci.continuousAt).eventually one,
      (hinv p hp t ht).1] with q oq eq
    simp [oq, i, eq]

open Ode

/-- Global extension by diffeomorphisms. -/
structure Ext (f : P × E → E) (D S W : Set P) (r : ℝ) (F : P × ℝ × E → E) : Prop where
  smooth : ∀ p ∈ D, ∀ t x, CAt ⊤ F (p, t, x)
  inverse : ∃ G : P × ℝ × E → E, (∀ p ∈ D, ∀ t x, CAt ⊤ G (p, t, x)) ∧
    ∀ p ∈ D, ∀ t x, G (p, t, F (p, t, x)) = x ∧ F (p, t, G (p, t, x)) = x
  zero : ∀ p ∈ D, ∀ x, F (p, 0, x) = x
  fixed : ∀ p ∈ D, ∀ t x, (p ∉ W ∨ r ≤ ‖x‖) → F (p, t, x) = x
  germ : ∀ p ∈ D ∩ S, ∀ᶠ q in 𝓝 (p, 0), F (q.1, 1, q.2) = f q

theorem extend (hf : Can f D S W r) : ∃ F, Ext f D S W r F := by
  obtain ⟨v, vs, vz, vg⟩ := velocity hf
  let w p t x := v ((p, t), x)
  have ws p (hp : p ∈ D) t x :
      CAt ⊤ (fun q => w q.1 q.2.1 q.2.2) (p, t, x) := by
    unfold w
    est [vs p hp]
  have reg p (hp : p ∈ D) t x : Regular (w p) t x :=
    regular_of_contDiffAt (ws p hp t x).right (by decide)
  have fl p (hp : p ∈ D) s t x : Flows (w p) s t x := by
    obtain ⟨B, hb⟩ := (isCompact_uIcc (a := s) (b := t) |>.prod
      (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
      (f := Function.uncurry (w p))
      (fun q _ => (reg p hp q.1 q.2).continuousAt.continuousWithinAt)
    have bnd u (hu : u ∈ uIcc s t) y : ‖w p u y‖ ≤ max B 0 := by
      rcases le_total ‖y‖ r with h | h
      · exact (hb (u, y) ⟨hu, mem_closedBall_zero_iff.mpr h⟩).trans (le_max_left ..)
      · simp [w, vz p hp u y (.inr h)]
    exact (flows_continue isClosed_univ (fun q _ => reg p hp q.1 q.2)
      (mem_univ (s, x)) (fun u hu _ _ => ⟨bnd u hu _, .of_forall (fun _ => trivial)⟩)).1
  let F : P × ℝ × ℝ × E → E := fun q => flow (w q.1) q.2.1 q.2.2.1 q.2.2.2
  have sm p (hp : p ∈ D) s t x : CAt ⊤ F (p, s, t, x) :=
    (joint_flow_param (v := fun _ : Unit => w) (p := ()) le_top (fl p hp s t x)
      (fun u _ => joint_const_param (ws p hp u _))).1.contDiffAt
  refine ⟨(fun q => F (q.1, 0, q.2)), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp t x
    est [sm p hp]
  · exact ⟨(fun q => F (q.1, q.2.1, 0, q.2.2)), fun p hp t x => by est [sm p hp],
      fun p hp t x => ⟨(fl p hp 0 t x).flow_symm, (fl p hp t 0 x).flow_symm⟩⟩
  · exact fun _ _ _ => flow_self
  · intro p hp t x e
    have sol : Sol (w p) (fun _ => x) (uIcc 0 t) := fun u _ =>
      ⟨reg p hp u x, show HasDerivWithinAt _ (v ((p, u), x)) _ _ from
        (vz p hp u x e).symm ▸ hasDerivWithinAt_const ..⟩
    exact sol.flow_eq
  · intro p hp
    have germ : ∀ᶠ q in 𝓝 (p, 0), ∀ t ∈ Icc (0 : ℝ) 1,
        w q.1 t (iso f ((q.1, t), q.2)) = f q - q.2 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t ht
      have hc : ContinuousAt (fun z => ((z.1.1, z.2), z.1.2)) ((p, (0 : E)), t) :=
        (continuousAt_fst.fst.prodMk continuousAt_snd).prodMk continuousAt_fst.snd
      exact hc.eventually (vg p hp t ht)
    filter_upwards [germ, continuousAt_fst.eventually (hf.openD.mem_nhds hp.1)] with q e hq
    have sol : Sol (w q.1) (fun t => iso f ((q.1, t), q.2)) (uIcc 0 1) := by
      intro t ht
      refine ⟨reg _ hq t _, ?_⟩
      rw [e _ (by simpa using ht)]
      exact (hasDerivAt_affine q.2 (f q - q.2) t).hasDerivWithinAt
    simpa [iso] using! sol.flow_eq

/-! ## Application to poses

First extend angular maps by isotopy; then adjust the vertical coordinate
by the same lemma in dimension one, regarding the new angular coordinates as
additional parameters. The angular isotopy can be evaluated at a variable
time (smooth cutoff in the vertical coordinate), decoupling it from vertical
outside the cutoff transition region. -/

def Dpose (c : Config) := {z : Pose c | z.Valid}

variable {z : Pose c}

theorem det_combo (hz : z.Valid) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < Mat.det ((1-t) • Mat.one 2 + t • z.axes) := by
  rcases ht.1.eq_or_lt with rfl | h
  · simp
  refine (Pose.axes_facts fun i j hne => ?_).2
  simp only [Pi.add_apply, Pi.smul_apply, Mat.one, hne, ↓reduceIte, smul_eq_mul, mul_zero,
    zero_add, abs_mul, abs_of_pos h, mul_one]
  linarith only [mul_lt_mul_of_pos_left (hz.axes i j hne) h, ht.2]

theorem near (hz : z.Valid) : ‖z.graph 0‖ < 0.03 ∧ ‖z.angular 0‖ < 0.03 := by
  have h := hz.near.trans (show (0.011 : ℝ) < 0.03 by norm_num)
  simpa [Pose.model, here, X.norm_cons, max_lt_iff] using h

theorem angular : Can (Function.uncurry Pose.angular) (Dpose c) univ univ 0.04 := by
  refine ⟨isClosed_univ, isOpen_univ, fun q => Pose.smooth_angular q.1 q.2, ?_,
    Pose.isOpen_valid_aux⟩
  intro z hz
  refine ⟨trivial, (near hz.1).2.trans (by norm_num), fun t ht => ?_⟩
  have ha : CAt ⊤ z.angular 0 := (Pose.smooth_angular z 0).right
  have da := (ha.diff le_top).hasFDerivAt
  have db := (hasFDerivAt_id (0 : X 2)).add
    ((da.sub (hasFDerivAt_id _)).const_smul t)
  change Function.Injective (fderiv ℝ (id + t • (z.angular - id)) 0)
  rw [db.fderiv]
  have eq (x) : Mat.mv ((1-t) • Mat.one 2 + t • z.axes) x =
      x + t • (fderiv ℝ z.angular 0 x - x) := by
    rw [Mat.add_mv, Mat.smul_mv, Mat.smul_mv, Mat.one_mv, Pose.axes, jac_mv]
    rw [sub_smul, one_smul, smul_sub]
    abel
  intro x y e
  apply Mat.mv_injective (det_combo hz.1 ht).ne'
  rw [eq, eq]
  exact e

def verticalMap (q : (Pose c × X 2) × ℝ) : ℝ :=
  q.1.1.slope * q.2 + Function.uncurry Pose.graph
    (q.1.1, q.1.2 - Function.uncurry Pose.angular (q.1.1, 0))

theorem vertical :
    Can verticalMap (Prod.fst ⁻¹' Dpose c) {q | q.2 = q.1.angular 0}
      {q | ‖q.2‖ < 0.04} 0.03 := by
  have a : Continuous (fun p : Pose c × X 2 => p.1.angular 0) :=
    (continuous_iff_continuousAt.mpr (fun z => (Pose.smooth_angular z 0).left.continuousAt)).comp
      continuous_fst
  refine ⟨isClosed_eq continuous_snd a,
    isOpen_lt continuous_snd.norm continuous_const, ?_, ?_,
    Pose.isOpen_valid_aux.preimage continuous_fst⟩
  · intro q
    unfold verticalMap Pose.slope
    est [@Pose.smooth_graph, @Pose.smooth_angular]
  · rintro ⟨z, y⟩ ⟨hz, hy⟩
    change z.Valid at hz
    change y = z.angular 0 at hy
    subst y
    refine ⟨(near hz).2.trans (by norm_num), ?_, fun t ht => ?_⟩
    · simpa [verticalMap, Function.uncurry] using (near hz).1
    · have id' := hasDerivAt_id' (0 : ℝ)
      have dv := (id'.const_mul z.slope).add_const (z.graph (z.angular 0 - z.angular 0))
      have d : HasDerivAt (fun x => iso verticalMap (((z, z.angular 0), t), x)) _ 0 :=
        id'.add ((dv.sub id').const_mul t)
      have pos : 0 < 1 + t * (z.slope * 1 - 1) := by
        rcases ht.1.eq_or_lt with rfl | h
        · simp
        linarith only [mul_pos h hz.pos, ht.2]
      rw [d.hasFDerivAt.fderiv]
      exact fun x y e => mul_right_cancel₀ pos.ne' e

omit [FiniteDimensional ℝ P] in
theorem vert_d {f : P × ℝ → ℝ} {V : P × ℝ × ℝ → ℝ}
    (hv : Ext f D S W 0.03 V) {p} (hp : p ∈ D) (x : ℝ) :
    ∃ d > 0, HasDerivAt (fun y => V (p, 1, y)) d x := by
  obtain ⟨G, gs, gi⟩ := hv.inverse
  let v y := V (p, 1, y)
  let g y := G (p, 1, y)
  have dv : Differentiable ℝ v := fun y =>
    (hv.smooth p hp 1 y).right.right.diff le_top
  have dg : Differentiable ℝ g := fun y =>
    (gs p hp 1 y).right.right.diff le_top
  have left : Function.LeftInverse g v := fun y => (gi p hp 1 y).1
  have ne : deriv v x ≠ 0 := by
    intro e
    have h := (dg _).hasDerivAt.comp x (dv x).hasDerivAt
    rw [left.id, e, mul_zero] at h
    exact one_ne_zero ((hasDerivAt_id x).unique h)
  rcases dv.continuous.strictMono_of_inj left.injective with h | h
  · exact ⟨_, lt_of_le_of_ne h.monotone.deriv_nonneg ne.symm, (dv x).hasDerivAt⟩
  · have lt : V (p, 1, 2) < V (p, 1, 1) := h (by norm_num)
    rw [hv.fixed p hp 1 2 (.inr (by norm_num)), hv.fixed p hp 1 1 (.inr (by norm_num))] at lt
    norm_num at lt

/-! ## Assembling the chart

`a` (vertical), `b` (angular) denote coordinates relative to the focus.
The formula:

* Apply angular extension `A` at time χ(a), producing `Y`, then
* apply vertical extension `V` at time 1 with parameters (pose, `Y`).

On `|a| < 0.03` we have χ(a) = 1, so there `Y` is independent of `a`.
-/

def a (x : X 3) := (x - focus) 0
def b (x : X 3) := X.tail (x - focus)

theorem a_here (v : ℝ) (θ : X 2) : a (here v θ) = v := by simp [a, here]
theorem b_here (v : ℝ) (θ : X 2) : b (here v θ) = θ := by simp [b, here]
theorem here_ab (x : X 3) : here (a x) (b x) = x := by
  rw [here, a, b, X.cons_tail, add_sub_cancel]

theorem smooth_a (x) : CAt ⊤ a x := by unfold a; est
theorem smooth_b (x) : CAt ⊤ b x := by unfold b; est

theorem deriv_here (v : ℝ) (θ : X 2) :
    HasDerivAt (fun u => here u θ) (axis (X 3) 0) v :=
  (X.hasDerivAt_time v θ).const_add focus

abbrev AngleMap (c : Config) := Pose c × ℝ × X 2 → X 2
abbrev VertMap (c : Config) := (Pose c × X 2) × ℝ × ℝ → ℝ

def Y (A : AngleMap c) (χ : ℝ → ℝ) (z : Pose c) (x : X 3) :=
  A (z, χ (a x), b x)

def forward (A : AngleMap c) (V : VertMap c) (χ : ℝ → ℝ)
    (z : Pose c) (x : X 3) : X 3 :=
  let y := Y A χ z x
  here (V ((z, y), 1, a x)) y

def reverse (B : AngleMap c) (U : VertMap c) (χ : ℝ → ℝ)
    (z : Pose c) (x : X 3) : X 3 :=
  let u := U ((z, b x), 1, a x)
  here u (B (z, χ u, b x))

section
open Extensions
variable {A : AngleMap c} {V : VertMap c} {χ : ℝ → ℝ}
  (ha : Ext (Function.uncurry Pose.angular) (Dpose c) univ univ 0.04 A)
  (hv : Ext verticalMap (Prod.fst ⁻¹' Dpose c) {q | q.2 = q.1.angular 0}
    {q | ‖q.2‖ < 0.04} 0.03 V)
  (hc : ∀ u, CAt ⊤ χ u) (hi : ∀ u, |u| < 0.03 → χ u = 1)
  (ho : ∀ u, 0.04 ≤ |u| → χ u = 0)
  (hz : z ∈ Dpose c)

include ha hv hc hz

omit hv in
theorem smooth_Y (x : X 3) : CAt ⊤ (fun q => Y A χ q.1 q.2) (z, x) := by
  unfold Y
  est [ha.smooth z hz, smooth_a, smooth_b]

theorem smooth_forward (x : X 3) : CAt ⊤ (Function.uncurry (forward A V χ)) (z, x) := by
  unfold Function.uncurry forward here
  dsimp only
  est [smooth_Y ha hc hz x, smooth_a, hv.smooth (z, Y A χ z x) hz]

theorem diff_forward (x : X 3) : DifferentiableAt ℝ (forward A V χ z) x :=
  (smooth_forward ha hv hc hz x).right.diff le_top

theorem diffeo :
    (∀ x, Mat.det (jac (forward A V χ z) x) ≠ 0) ∧
      Function.Bijective (forward A V χ z) := by
  obtain ⟨B, bs, bi⟩ := ha.inverse
  obtain ⟨U, us, ui⟩ := hv.inverse
  have left : Function.LeftInverse (reverse B U χ z) (forward A V χ z) := by
    intro x
    simp only [reverse, forward, a_here, b_here, Y]
    rw [(ui (z, _) hz _ _).1, (bi _ hz _ _).1, here_ab]
  have right : Function.RightInverse (reverse B U χ z) (forward A V χ z) := by
    intro x
    simp only [forward, Y, reverse, a_here, b_here]
    rw [(bi _ hz _ _).2, (ui (z, _) hz _ _).2, here_ab]
  refine ⟨fun x => ?_, left.injective, right.surjective⟩
  have sr (y) : CAt ⊤ (reverse B U χ z) y := by
    unfold reverse here
    dsimp only
    est [smooth_a, smooth_b, us (z, b y) hz, bs z hz]
  have e := jac_comp ((sr _).diff le_top) (diff_forward ha hv hc hz x)
  rw [left.id, jac_id] at e
  exact Mat.det_ne_of_left_inv e.symm

include hi

theorem model :
    ∀ᶠ q in 𝓝 (z, focus), forward A V χ q.1 q.2 = q.1.model q.2 := by
  have ca : ContinuousAt (fun q => a q.2) (z, focus) :=
    (smooth_a _).continuousAt.comp continuousAt_snd
  have ang : ∀ᶠ q in 𝓝 (z, focus), Y A χ q.1 q.2 = q.1.angular (b q.2) := by
    have sb' : ContinuousAt (fun q => b q.2) (z, focus) :=
      (smooth_b _).continuousAt.comp continuousAt_snd
    have tb := (continuousAt_fst.prodMk sb').tendsto
    simp only [b, sub_self, X.tail_zero] at tb
    have lt : |a focus| < 0.03 := by norm_num [a]
    filter_upwards [ca.abs.eventually (gt_mem_nhds lt), tb.eventually (ha.germ z ⟨hz, trivial⟩)]
      with q h e
    rw [Y, hi _ h]
    exact e
  have t : Tendsto (fun q => ((q.1, Y A χ q.1 q.2), a q.2))
      (𝓝 (z, focus)) (𝓝 ((z, z.angular 0), 0)) := by
    have h := ((continuousAt_fst.prodMk (smooth_Y ha hc hz focus).continuousAt).prodMk ca).tendsto
    simpa [ang.self_of_nhds, a, b] using h
  filter_upwards [ang, t.eventually (hv.germ _ ⟨hz, rfl⟩)] with q h e
  dsimp only [verticalMap] at e
  dsimp only [forward]
  rw [e, h]
  rfl

theorem vertical_pd (x : X 3) (hx : |a x| < 0.03) :
    0 < pd 0 (forward A V χ z) x 0 ∧ X.tail (pd 0 (forward A V χ z) x) = 0 := by
  let y := A (z, 1, b x)
  obtain ⟨d, pos, dv⟩ := vert_d hv (p := (z, y)) hz (a x)
  have d₁ : HasDerivAt (fun u => forward A V χ z (here u (b x)))
      (pd 0 (forward A V χ z) x) (a x) :=
    (diff_forward ha hv hc hz x).along_path (deriv_here _ _) (here_ab x)
  have eq : pd 0 (forward A V χ z) x = d • axis (X 3) 0 := by
    refine d₁.unique (((deriv_here _ y).scomp _ dv).congr_of_eventuallyEq ?_)
    filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hx)] with u hu
    simp only [forward, Y, a_here, b_here, hi u hu, Function.comp_apply, y]
  rw [eq]
  rw [← X.cons_one_zero, ← X.cons_smul]
  simpa using pos

omit hi hc
include ho

theorem support (x : X 3) (hx : 0.04 ≤ ‖x - focus‖) : forward A V χ z x = x := by
  have h : 0.04 ≤ ‖a x‖ ∨ 0.04 ≤ ‖b x‖ := by
    rw [← le_max_iff, ← X.norm_cons, a, b, X.cons_tail]
    exact hx
  dsimp only [forward, Y]
  rcases h with h | h
  · rw [ho _ h, ha.zero _ hz, hv.fixed (z, _) hz 1 _
      (.inr (le_trans (by norm_num) h)), here_ab]
  · rw [ha.fixed _ hz _ _ (.inr h), hv.fixed (z, b x) hz 1 _ (.inl (not_lt_of_ge h)), here_ab]

end

theorem exists_extension : ∃ F, Pose.Extension (c := c) F := by
  obtain ⟨A, ha⟩ := extend (angular (c := c))
  obtain ⟨V, hv⟩ := extend (vertical (c := c))
  obtain ⟨χ, h⟩ := cutoff (U := {u : ℝ | |u| < 0.04}) (V := {u | 0.03 < |u|})
    (isOpen_lt continuous_abs continuous_const) (isOpen_lt continuous_const continuous_abs)
  have cov (u : ℝ) : |u| < 0.04 ∨ 0.03 < |u| :=
    lt_or_ge |u| 0.04 |>.imp_right (lt_of_lt_of_le (by norm_num))
  have hc u := (h u (cov u)).1
  have hi u (hu : |u| < 0.03) : χ u = 1 :=
    ((h u (cov u)).2.2 (not_lt_of_ge hu.le)).self_of_nhds
  have ho u (hu : 0.04 ≤ |u|) : χ u = 0 :=
    ((h u (cov u)).2.1 (not_lt_of_ge hu)).self_of_nhds
  refine ⟨forward A V χ, fun _ => model ha hv hc hi, fun _ => smooth_forward ha hv hc,
    fun _ hz => (diffeo ha hv hc hz).1, fun _ hz => (diffeo ha hv hc hz).2,
    fun _ => support ha hv ho, ?_, fun _ => vertical_pd ha hv hc hi⟩
  intro z hz x hx
  dsimp only [forward]
  rw [hv.fixed (z, _) hz 1 (a x) (.inr hx)]
  simp [here, a]

end Extending

-- end internal

namespace Pose

public theorem extension_aux : Extension (fwd (c := c)) := /-impl-/
  Classical.epsilon_spec Extending.exists_extension

end Pose

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
