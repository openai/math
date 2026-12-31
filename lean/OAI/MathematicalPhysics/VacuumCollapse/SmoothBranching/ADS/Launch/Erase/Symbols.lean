module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Convergence of the dust system

This includes:

* the normal-coordinate estimate against the dangerous null covector;
* the limiting wave symbols in squashed coordinates;
* the coframe connection terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

-- Avoid costly delta during instance unification

attribute [local irreducible] Matrix.det

attribute [local irreducible] warp slope openUp

open Ultra Matrix
open scoped Real

open scoped Price Tips

open Energy

private lemma eta_x (x : X) :
    eta 4 *ᵥ x = -(χ x • minus x + u x • clk) := by
  rw [eta_act, minus, smul_sub, polar_eq, u, χ]
  module

private lemma shoot {x : X} (hx : 0 < χ x) (b : ℝ) {G : M4} (hd : G.det ≠ 0) :
    (b • G⁻¹ - eta 4) *ᵥ minus x =
      (χ x)⁻¹ • (G⁻¹ *ᵥ (G *ᵥ x - b • (eta 4 *ᵥ x)) - u x • ((b • G⁻¹ - eta 4) *ᵥ clk)) := by
  have e : G⁻¹ *ᵥ (G *ᵥ x - b • (eta 4 *ᵥ x)) = -((b • G⁻¹ - eta 4) *ᵥ eta 4 *ᵥ x) := by
    rw [mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec,
      sub_mulVec, mulVec_mulVec x (eta _), eta_mul_eta, one_mulVec, smul_mulVec, mulVec_smul,
      neg_sub]
  rw [e, eta_x, mulVec_neg, neg_neg, mulVec_add, mulVec_smul, mulVec_smul, add_sub_cancel_right,
    inv_smul_smul₀ hx.ne']

variable [Request] [Design] [Scene] [Sparse]

namespace Test
variable (t : Test)

/-- Covector with a potentially large minus component. -/
def Thin (ξ : Hy (Field → X)) : Prop :=
  ∃ a : Hy (Field → ℝ), Paid t.spot (ch * cg)⁻¹ a ∧
    Paid t.spot cs⁻¹ (fun z => ξ z - a z • minus (t.x z))

def Ydot (ξ : Hy (Field → X)) : Hy (Field → ℝ) :=
  fun z => Y t.p.k (t.x z) ⬝ᵥ ξ z

structure Simple (ξ : Hy (Field → X)) : Prop where
  thin : t.Thin ξ
  dot : Paid t.spot 1 (t.Ydot ξ)

def frontForm : Hy (Field → X) := fun z => dU t.p.k (t.x z)
def tailForm : Hy (Field → X) := fun z => dv (t.x z)

lemma y_front : Paid t.spot (ch ^ 2) (t.Ydot t.frontForm) :=
  t.same t.spot.ex_h.paid.sq (.of_forall fun _ a _ => Y_dU a.here _)

lemma y_tail : Paid t.spot 1 (t.Ydot t.tailForm) :=
  t.same (Paid.std 1) (.of_forall fun _ a _ => Y_dv a.here _)

lemma simple_front : t.Simple t.frontForm :=
  ⟨⟨_, t.gap.inv.paid.up, Paid.zero.every (.of_forall fun _ => sub_self _)⟩, t.y_front.up⟩

lemma simple_tail : t.Simple t.tailForm :=
  ⟨⟨_, Paid.zero, t.dv_cost.up.every (.of_forall fun _ => by rw [zero_smul, sub_zero]; rfl)⟩,
   t.y_tail⟩

variable {v : Hy (Field → X)}

lemma y_short (hv : Paid t.spot 1 v) :
    Paid t.spot 1 (fun z => (h * v z 0 + radial (t.x z) (v z)) / 2) :=
  (((t.spot.ex_h.paid.mul (hv.idx 0)).add (t.radial_cost hv)).div t.two).up

lemma simple_D (hv : Paid t.spot 1 v) : t.Simple (t.D v) := by
  refine ⟨?_, t.same (t.y_short hv) (.of_forall fun _ a _ => Y_coframe a.here ..)⟩
  have a := ((hv.idx 0).div (t.two.mul t.spot.ex_h)).mul t.gap.inv.paid
  have b := (t.two.mul t.spot.ex_L).inv.paid.smul ((t.radial_cost hv).smul t.plus_cost)
  have c := t.size_cost.inv.paid.smul (t.tan_cost hv)
  refine ⟨_, a.up, (b.add c).up.every (.of_forall fun _ => ?_)⟩
  simp only [D]
  rw [coframe_apply, mul_smul, add_assoc, add_sub_cancel_left]

variable {t}

lemma Thin.paid (hv : t.Thin v) : Paid t.spot (ch * cg)⁻¹ v := by
  obtain ⟨_, a, d⟩ := hv
  exact (d.add (a.smul t.minus_cost)).up.every (.of_forall fun _ => (sub_add_cancel ..).symm)

variable (t)

def err (b : Hy (Field → ℝ)) : Hy (Field → M4) :=
  fun z => b z • t.inv z - eta 4

def markAt (ξ v w : Hy (Field → X)) : Hy (Field → ℝ) :=
  fun z => mark t.p.k (t.x z) (t.inv z) (ξ z) (v z) (w z)

end Test

namespace Input
variable {t : Test} {b : Hy (Field → ℝ)} (w : Input t b)
include w

lemma err : Paid t.spot cr (t.err b) :=
  ((w.near_one.smul w.inv).add w.metric.inv.diff).up.every (.of_forall fun _ => by
    rw [sub_smul, one_smul]
    exact (sub_add_sub_cancel ..).symm)

lemma err_symm : Ev (∀ᶠ z in 𝓝 t.point, (t.err b z).IsSymm) :=
  w.symm.mono fun h => h.mono fun z a => (a.inv.smul (b z)).sub (isSymm_eta _)

lemma defect : Paid t.spot ca (fun z =>
    t.metric z *ᵥ t.x z - b z • (eta 4 *ᵥ t.x z)) := by
  have a : Paid t.spot ca (fun z => t.metric z - t.p.flat (t.x z)) :=
    (t.metric_cost.addSame w.blend.diff.up).every (.of_forall fun _ => (sub_add_sub_cancel ..).symm)
  exact ((a.mv t.x_cost).add w.normal).up.every (.of_forall fun _ => by
    rw [sub_mulVec, sub_add_sub_cancel])

lemma shoot_cost :
    Paid t.spot (cg / cR^3) (fun z => t.err b z *ᵥ minus (t.x z)) := by
  have d := (w.inv.mv w.defect).sub (t.u_cost.smul (w.err.mv (Paid.std clk)))
  refine (t.radius.inv.paid.smul d).up.congr ?_
  filter_upwards [w.metric.nonsing, t.near] with i h a
  exact (h.and a).mono fun _ hz => shoot hz.2.1.here _ hz.1

variable {ξ ζ v s : Hy (Field → X)}

lemma err_thin (h : t.Thin ξ) :
    Paid t.spot (cr / cs) (fun z => t.err b z *ᵥ ξ z) := by
  obtain ⟨_, a, d⟩ := h
  exact ((w.err.mv d).add (a.smul w.shoot_cost)).up.every (.of_forall fun _ => by
    rw [mulVec_sub, mulVec_smul, sub_add_cancel])

lemma defect_form (h : t.Thin ξ) (d : t.Thin ζ) :
    Paid t.spot cr (fun z =>
      weight t.p.k (t.x z) * (ζ z ⬝ᵥ t.err b z *ᵥ ξ z)) := by
  obtain ⟨_, a, e⟩ := d
  have u := (e.dot (w.err_thin h)).add (a.mul (h.paid.dot w.shoot_cost))
  refine (t.weight_cost.paid.mul u).up.congr (w.err_symm.mono fun y => y.mono fun z hz => ?_)
  dsimp only
  rw [sub_dotProduct, smul_dotProduct, swap hz _ (minus _), smul_eq_mul, sub_add_cancel]

lemma defect_mark (h : t.Simple ξ) (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot cr (fun z =>
      mark t.p.k (t.x z) (t.err b z) (ξ z) (v z) (s z)) :=
  have a := t.simple_D hv
  have d := t.simple_D hs
  have p := h.dot.mul (w.defect_form a.thin d.thin)
  have q := d.dot.mul (w.defect_form a.thin h.thin)
  have r := a.dot.mul (w.defect_form d.thin h.thin)
  ((p.subSame q).subSame r).up.every (.of_forall fun _ => mark_apply ..)

lemma factor : Paid t.spot 1 b :=
  (w.near_one.up.addSame (Paid.std (1 : ℝ))).every
    (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma divide {f : Hy (Field → ℝ)} (h : Paid t.spot ch (fun z => b z * f z)) :
    Paid t.spot ch f := by
  have hb := w.factor.post (contDiffAt_id.inv one_ne_zero) w.near_one.near
  refine (hb.mul h).up.congr ?_
  have e := w.near_one.near.eventually (eventually_ne_nhds one_ne_zero)
  filter_upwards [(w.factor.jets 0).cd, e] with i c d
  exact (c.continuousAt.eventually (eventually_ne_nhds d)).mono fun _ a =>
    (inv_mul_cancel_left₀ a _).symm

lemma transfer {goal : Hy (Field → ℝ)} (h : t.Simple ξ)
    (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) (hg : Paid t.spot 1 goal)
    (he : Paid t.spot ch (fun z =>
      mark t.p.k (t.x z) (eta 4) (ξ z) (v z) (s z) - goal z)) :
    Paid t.spot ch (fun z => t.markAt ξ v s z - goal z) := by
  have e := (he.add (w.defect_mark h hv hs)).sub (w.near_one.mul hg)
  refine w.divide (e.up.every (.of_forall fun _ => ?_))
  simp only [Test.markAt, Test.err]
  rw [mul_sub, mark_split, sub_mul, one_mul]
  abel

lemma front_mark (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot ch (fun z => t.markAt t.frontForm v s z -
      radial (t.x z) (v z) * radial (t.x z) (s z)) := by
  have a := (t.radial_cost hv).mul (t.radial_cost hs)
  apply w.transfer t.simple_front hv hs a.up
  refine t.same (t.spot.ex_h.paid.sq.mul (hv.dot (t.tan_cost hs))).up
    (.of_forall fun _ h _ => ?_)
  simp only [Test.frontForm, mark_front h.here, add_sub_cancel_left]

lemma tail_mark (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot ch (fun z => t.markAt t.tailForm v s z -
      (v z ⬝ᵥ s z - radial (t.x z) (v z) * radial (t.x z) (s z))) :=
  w.transfer t.simple_tail hv hs
    ((hv.dot hs).subSame ((t.radial_cost hv).mul (t.radial_cost hs))).up
    (t.same Paid.zero (.of_forall fun _ h _ => sub_eq_zero.mpr (mark_tail h.here ..)))

lemma front_plain (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot 1 (t.markAt t.frontForm v s) :=
  ((w.front_mark hv hs).add ((t.radial_cost hv).mul (t.radial_cost hs))).up.every
    (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma tail_plain (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot 1 (t.markAt t.tailForm v s) :=
  ((w.tail_mark hv hs).add
    ((hv.dot hs).subSame ((t.radial_cost hv).mul (t.radial_cost hs)))).up.every
    (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma front_drag (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot ch (t.markAt t.frontForm v (fun z => dragged (t.x z) (s z))) :=
  have d : Paid t.spot 1 (fun z => dragged (t.x z) (s z)) :=
    (((hs.idx 0).smul (Paid.std clk)).add ((t.tan_cost hs).scale (2 : ℝ)⁻¹)).up
  t.same (w.front_mark hv d) (.of_forall fun _ h _ => by
    rw [radial_dragged h.here, mul_zero, sub_zero])

end Input

namespace Test
variable (t : Test) {s : Hy (Field → X)}

lemma slide_cost :
    Paid t.spot cs⁻¹ (fun z => slide t.p.k (t.x z)) :=
  (((t.two.mul t.spot.ex_L).inv.paid.smul t.plus_cost).sub
    (t.size_cost.inv.paid.smul t.axis_cost)).up

lemma curvature_cost (hs : Paid t.spot 1 s) :
    Paid t.spot (ch * cg)⁻¹ (fun z => curvature t.p.k (t.x z) (s z)) :=
  have a := ((hs.idx 0).div (t.two.mul t.spot.ex_h)).neg.mul t.gap.inv.paid
  have r := t.radial_cost hs
  ((a.add ((t.two.mul t.spot.ex_L).inv.paid.mul r)).sub (t.size_cost.inv.paid.mul r)).up

lemma bend_cost (hs : Paid t.spot 1 s) :
    Paid t.spot (cr * ch * cg)⁻¹ (fun z => bend t.p.k (t.x z) (s z)) :=
  have a := t.tan_cost hs
  (((t.curvature_cost hs).smul t.axis_jac).add (t.radius.inv.paid.smul
    ((a.dyad t.slide_cost).add (t.slide_cost.dyad a)))).up

end Test

namespace Input
variable {t : Test} {b : Hy (Field → ℝ)} (w : Input t b)
include w

lemma connection_term {v s : Hy (Field → X)}
    (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) :
    Paid t.spot ch (fun z => op (weight t.p.k (t.x z)) (t.inv z) (Y t.p.k (t.x z))
      (t.D v z) (connection (coframe t.p.k) (t.x z) (s z))) :=
  have f := t.tilt_cost.neg.mul (w.front_drag hv hs)
  have a := (t.gap.paid.div t.two).mul (w.front_plain hv (t.tan_cost hs))
  have c := ((t.size_cost.paid.sub t.spot.ex_L.paid).div t.two).mul
    (w.tail_plain hv (t.tan_cost hs))
  have d := (w.inv.via (trace₂ (F := ℝ))).ev (t.bend_cost hs).rows
  have e := t.weight_cost.paid.mul ((t.y_short hv).mul d)
  t.same (((f.sub (t.radius.inv.paid.mul (a.add c))).sub e).up)
    (.of_forall fun _ h _ => op_connection h.here ..)

lemma source_term (q : Pair) :
    Paid t.spot ch (fun z => source (weight t.p.k (t.x z)) (t.inv z) (Y t.p.k (t.x z))
      (coframe t.p.k (t.x z)) (connection (coframe t.p.k) (t.x z) (speed q z.2))
      (t.p.rig.waveRHS (t.x z) z.2 q)) :=
  Paid.pi fun i =>
    have v : Paid t.spot 1 (fun _ => unit i) := Paid.std _
    have a := (t.weight_cost.paid.neg.mul (t.simple_D v).dot).mul (w.wave_rhs q)
    a.up.subSame (w.connection_term v (t.v.via (speed q)))

lemma f : Paid t.spot ch t.p.raw.f := by
  unfold Program.raw
  refine Paid.via (Paid.pair (Paid.pi ?_) (Paid.pair (Paid.pi w.source_term)
    (t.gap.paid.smul w.repay).up)) assemble
  exact fun q => (t.spot.ex_h.paid.mul (t.simple_D (t.v.via (speed q))).dot).up

end Input

section
omit [Request] [Design] [Scene] [Sparse]
variable (p : Setup) (x : X) (v : State)

lemma principal_add (ξ ζ : X) :
    p.principal x v (ξ + ζ) = p.principal x v ξ + p.principal x v ζ := by
  simp only [Setup.principal, dotProduct_add, mul_add, ← map_add]
  refine congrArg blocks (Prod.ext rfl (Prod.ext ?_ rfl))
  exact ext fun i j => symbol_add ..

lemma principal_smul (a : ℝ) (ξ : X) :
    p.principal x v (a • ξ) = a • p.principal x v ξ := by
  simp only [Setup.principal, dotProduct_smul, mul_smul_comm, ← map_smul]
  refine congrArg blocks (Prod.ext rfl (Prod.ext ?_ rfl))
  exact ext fun i j => symbol_smul ..

lemma unit_radial (i) : radial x (unit i) = axis x i := by
  rw [radial, unit, dotProduct_single, mul_one]

lemma unit_dot (i j) : unit i ⬝ᵥ unit j = (1 : M4) i j := by
  rw [unit, unit, single_dotProduct, one_mul, Pi.single_apply, Matrix.one_apply]

end

namespace Test
variable (t : Test)

def matrixAt (ξ : Hy (Field → X)) : Hy (Field → Big) :=
  fun z => t.p.rig.principal (t.x z) z.2 (ξ z)

def blockAt (ξ : Hy (Field → X)) : Hy (Field → M4) :=
  fun z => .of fun i j => t.markAt ξ (fun _ => Energy.unit i) (fun _ => Energy.unit j) z

def rayAt (ξ : Hy (Field → X)) : Hy (Field → X) :=
  fun z i => Δ t.p.k (t.x z) * (ray i (t.x z) ⬝ᵥ ξ z)

lemma ray_first :
    Paid t.spot ch (fun z => t.rayAt t.frontForm z - 1) := by
  refine Paid.pi fun i => t.same
    ((t.spot.ex_h.paid.mul ((Paid.std (perturb i)).dot t.minus_cost)).up)
    (.of_forall fun _ h _ => ?_)
  simp only [Pi.sub_apply, rayAt, frontForm, ray_front h.here, Pi.one_apply,
    add_sub_cancel_left]

lemma ray_last : Paid t.spot ch (t.rayAt t.tailForm) := by
  refine Paid.pi fun i => ?_
  have a := t.spot.ex_h.paid.mul ((Paid.std (perturb i)).dot t.plus_cost)
  refine t.same ((t.gap.paid.mul (t.spot.ex_L.inv.paid.mul a)).up) (.of_forall fun _ h _ => ?_)
  simp only [rayAt, tailForm, ray_tail h.here]

omit [Sparse] in
lemma matrix_eq (ξ) : Ev (∀ z, t.matrixAt ξ z =
    blocks (t.Ydot ξ z, t.blockAt ξ z, t.rayAt ξ z)) := .of_forall fun _ => rfl

lemma projector_germ : Ev (∀ᶠ z in 𝓝 t.point, projector z.1 = projector (t.x z)) :=
  t.axis_eq.mono fun a => a.mono fun z e => by simp only [projector, line, e]

end Test

namespace Input
variable {t : Test} {b : Hy (Field → ℝ)} (w : Input t b)
include w

lemma front_block :
    Paid t.spot ch (fun z => t.blockAt t.frontForm z - line (t.x z)) := by
  refine Paid.mat fun i j => ?_
  refine (w.front_mark (Paid.std (unit i)) (Paid.std (unit j))).every (.of_forall fun _ => ?_)
  rw [unit_radial, unit_radial]
  rfl

lemma tail_block :
    Paid t.spot ch (fun z => t.blockAt t.tailForm z - (1 - line (t.x z))) := by
  refine Paid.mat fun i j => ?_
  refine (w.tail_mark (Paid.std (unit i)) (Paid.std (unit j))).every (.of_forall fun _ => ?_)
  rw [unit_dot, unit_radial, unit_radial]
  rfl

lemma front_symbol :
    Paid t.spot ch (fun z => t.matrixAt t.frontForm z - projector z.1) := by
  refine ((t.y_front.up.pair (w.front_block.pair t.ray_first)).via blocks).congr ?_
  filter_upwards [t.matrix_eq t.frontForm, t.projector_germ] with i m e
  filter_upwards [e] with z hz
  rw [m, hz, projector, ← map_sub]
  exact congrArg blocks (Prod.ext (sub_zero _) rfl)

lemma tail_symbol :
    Paid t.spot ch (fun z => t.matrixAt t.tailForm z - (1 - projector z.1)) := by
  refine (((Paid.zero (F := ℝ)).pair (w.tail_block.pair t.ray_last)).via blocks).congr ?_
  filter_upwards [t.matrix_eq t.tailForm, t.projector_germ, t.near] with i m e d
  filter_upwards [e, d] with z hz h
  rw [m, hz, projector, ← blocks_one, ← map_sub, ← map_sub]
  simp only [Prod.mk_sub_mk, sub_self, sub_zero, Test.Ydot, Test.tailForm, Y_dv h.1.here]

lemma tan_mark {v s : Hy (Field → X)}
    (hv : Paid t.spot 1 v) (hs : Paid t.spot 1 s) (a : X) :
    Paid t.spot (cr * ch) (t.markAt (fun z => tan (t.x z) a) v s) := by
  have d := t.tan_cost (Paid.std a)
  have f := t.weight_cost.paid.mul (d.dot (w.inv.mv (t.coframe_cost hv)))
  have g := t.weight_cost.paid.mul (d.dot (w.inv.mv (t.coframe_cost hs)))
  refine t.same ((((t.simple_D hs).dot.mul f).neg.sub ((t.simple_D hv).dot.mul g)).up)
    (.of_forall fun _ h _ => ?_)
  simp only [Test.markAt, mark_apply, Y_tan h.here, zero_mul, zero_sub]
  rfl

lemma tan_symbol (a : X) : Paid t.spot (cr * ch) (t.matrixAt (fun z => tan (t.x z) a)) := by
  have d := t.tan_cost (Paid.std a)
  let ξ : Hy (Field → X) := fun z => tan (t.x z) a
  have r : Paid t.spot (cr * ch) (t.rayAt ξ) :=
    Paid.pi fun i => (t.gap.paid.mul ((t.ray_cost i).dot d)).up
  have y : Paid t.spot (cr * ch) (t.Ydot ξ) :=
    t.same Paid.zero (.of_forall fun _ h _ => Y_tan h.here ..)
  have f : Paid t.spot (cr * ch) (t.blockAt ξ) :=
    Paid.mat fun i j => w.tan_mark (Paid.std (unit i)) (Paid.std (unit j)) a
  exact (y.pair (f.pair r)).via blocks

lemma A : Paid t.spot ch (fun z => t.p.raw.A z - model.A z) := by
  refine Paid.pi fun i => ?_
  change Paid _ _ (fun z => t.p.rig.principal (t.x z) z.2
    (row (forward t.p.k) (t.x z) i) - model.A z i)
  cases i using Fin.cases with
  | zero =>
    refine t.same (w.front_symbol.addSame w.tail_symbol) (.of_forall fun z h _ => ?_)
    rw [time_row _ h.here, principal_add, model_time, sub_add_sub_comm, add_sub_cancel]
    rfl
  | succ j =>
    have a := (t.n_cost.idx j).smul w.front_symbol
    have b := t.row_factor.smul (w.tan_symbol (unit j.succ))
    refine t.same (a.add b).up (.of_forall fun z h _ => ?_)
    rw [space_row _ h.here, principal_add, principal_smul, principal_smul,
      model_space, ← h.dir, add_sub_right_comm, smul_sub]
    rfl

end Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Erase
