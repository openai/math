module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.ReplayingStackOnRecognizedSolution
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.PullPush
import OAI.Tactic.TinyLinarith.SmallLinearGoals
import OAI.Analysis.AsymptoticField.MatrixNorm

/-!
# Replay estimates

Paper III RF.r, RF.e3, RF.m1.

* Defect return does not cost time derivatives. Integrate by parts,
  using bounds for the push and both deformations as well as for their
  commutators with the material time derivative.
  If measured at node wavelength, this return is actually a contraction.
* Given crude output of stack stability (bounds on velocity and
  deformation variation in each cell), bound the velocity at leaf
  in terms of the recovered root velocity. Sum displacement increments
  in the twin motion.
* Comparison at root: the early price of vorticity; the final price
  of pressure error. The interface is `Buffered`.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open DifferentialLayer FirstVariation Matrix

/-! ## Single-cell return cost for a defect -/

namespace DifferentialLayer.Cell

open Gauge

variable {A : Type} [NormedCommRing A]
  {c : DifferentialLayer.Cell A} {r g : Gauge A} {p gap : ℝ}

/-- Bound together with time commutator bound, for operators on vector fields. -/
private structure ComCost (c : DifferentialLayer.Cell A) (g : Gauge A)
    (P : DifferentialLayer.Vec A → DifferentialLayer.Vec A) (e : ℝ) : Prop where
  sub (x y) : P (x - y) = P x - P y
  cost : g.vec.Cost g.vec P e
  comm : g.vec.Cost g.vec (fun x => P (c.dt ∘ x) - c.dt ∘ P x) e

namespace ComCost

variable {P Q : DifferentialLayer.Vec A → DifferentialLayer.Vec A} {a b : ℝ}

private theorem comp (h : ComCost c g P a) (k : ComCost c g Q b) :
    ComCost c g (P ∘ Q) (b + a) where
  sub x y := by simp only [Function.comp_apply, k.sub, h.sub]
  cost _ _ hx := (h.cost (k.cost hx)).mono (add_assoc ..).le
  comm x r hx := by
    have hp := h.cost (k.comm hx)
    rw [h.sub] at hp
    exact (hp.trans (h.comm (k.cost hx))).mono (add_assoc ..).le

variable [Algebra ℚ A] [IsUltrametricDist A]

private theorem parts (h : ComCost c g P a) (l : c.Good r p gap) (m : c.ModuleGood r g p gap) :
    g.vec.Cost g.vec (fun x => c.prim ∘ P (c.dt ∘ x)) (a + p) := by
  intro x r hx
  rw [← add_assoc]
  have hp := m.bound_prim.vec (h.comm hx)
  dsimp only at hp
  rw [DifferentialLayer.post_sub] at hp
  refine hp.of_sub ?_
  have he : c.prim ∘ c.dt ∘ P x = P x - c.init ∘ P x :=
    funext fun i => l.prim_dt (P x i)
  rw [he]
  exact ((h.cost hx).mono (le_add_of_nonneg_right l.nn)).sub (m.bound_init.vec (h.cost hx))

omit [Algebra ℚ A] [IsUltrametricDist A] in
private theorem transpose (l : Product r g g) {M} (hm : r.mat3.B M a)
    (hd : r.mat3.B (M.map c.dt) a) : ComCost c g (Mᵀ *ᵥ ·) a where
  sub := mulVec_sub _
  cost _ _ hx := (l.mulVec hm.transpose hx).mono (add_comm ..).le
  comm _ _ hx := by
    dsimp only
    rw [DifferentialLayer.der_mulVec, sub_add_cancel_right]
    exact ((l.mulVec hd.transpose hx).mono (add_comm ..).le).neg

private theorem push (l : c.Good r p gap) (m : c.ModuleGood r g p gap)
    {v} (t : c.Shift v) (hp : g.Cost g (c.push (c.h v)) p)
    (hv : r.vec.B v p) :
    ComCost c g (c.push (c.h v) ∘ ·) (3*p) where
  sub x y := funext fun _ => t.push_sub _ _
  cost := hp.vec.mono (by tiny_linarith only [l.nn])
  comm x r hx i := by
    simp only [Pi.sub_apply, Function.comp_apply, t.dt_push, sub_sub_cancel]
    exact g.sum_bound fun j _ =>
      (m.bound_d j (hp (m.mul (hv j) (hx i)))).mono (by tiny_linarith)

end ComCost

variable [Algebra ℚ A] [IsUltrametricDist A] [CompleteSpace A]

/-- Module estimate, by pushing pure variations. -/
private theorem Good.push_bound (l : c.Good r p gap) (m : c.ModuleGood r g p gap)
    (large : 100*p < gap) {v} (hv : r.vec.B v p) :
    g.Cost g (c.push (c.h v)) p := by
  have hd : (r.dual g).vec.B (both v 0) p := fun i => ⟨hv i, g.zero⟩
  have t := (l.dual m).transfer large hd
  have w : (Cell.DualShift c) v (both v 0) := ⟨rfl, l.transfer large hv, t⟩
  intro x a hx
  have y := (l.dual m).bound_push large hd (x := both 0 x) ⟨r.zero, hx⟩
  rw [w.push_pure rfl] at y
  exact y.2

theorem Good.source_bound (l : c.Good r p gap) (m : c.ModuleGood r g p gap)
    (large : 100*p < gap) {v} (hv : r.vec.B v p)
    {Y} (hy : r.defo.B (c.deform Y) p) (hc : r.defo.B (c.deform (c.lift Y v)) p) :
    g.vec.Cost g.vec (c.source Y v) (7*p) := by
  have pair : Product r g g := m.product
  dsimp only [Cell.deform] at hy hc
  have tf : ComCost c g ((DifferentialLayer.jacobian c.d Y)ᵀ *ᵥ ·) p := by
    apply ComCost.transpose pair hy.1
    rw [DifferentialLayer.jacobian_map _ l.dt_d]
    exact hy.2
  have ti : ComCost c g ((DifferentialLayer.jacobian c.d (c.lift Y v)).adjugateᵀ *ᵥ ·) (p + p) := by
    apply ComCost.transpose pair (l.product.adjugate hc.1)
    rw [DifferentialLayer.der_adjugate, DifferentialLayer.jacobian_map _ l.dt_d]
    exact l.product.ladj hc.1 hc.2
  have t := l.transfer large hv
  have comm := tf.comp ((ComCost.push l m t (Good.push_bound l m large hv) hv).comp ti)
  intro x r hx
  exact ((m.bound_avg.vec (m.bound_init.vec hx)).mono (by tiny_linarith only [l.nn])).add
    ((comm.parts l m hx).mono (by tiny_linarith))

end DifferentialLayer.Cell

/-! ## Return cost through the stack; recovering a bound at leaf -/

namespace DifferentialLayer.Replay

variable {A : Type} {J : ℕ}
  [NormedCommRing A] [Algebra ℚ A] [IsUltrametricDist A]

/-- In addition to replay hypotheses:

* the nominal deformations are bounded in the ring gauge `r`;
* we measure variations in `g`, which respects the module action of `r`.
-/
structure Priced (b : Replay A J) (r g : Gauge A) (p gap : ℝ) : Prop
    extends valid : b.Good r p gap where
  bound_F (j) : r.defo.B (b.f j) p
  prices (i) : (b.s.cell i).ModuleGood r g p gap

namespace Priced
variable {b : Replay A J} {r g : Gauge A} {p gap : ℝ} (h : b.Priced r g p gap)
  (i : Fin (J+1))

include h

theorem product : Gauge.Product r g g := (h.prices 0).product

theorem nn : 0 ≤ p := (h.cell 0).nn
theorem pos : 0 < gap := (h.cell 0).pos

theorem bound_prim : g.Cost g b.s.prim p := by
  rw [← h.prim 0]; exact (h.prices 0).bound_prim

section Defect

variable {τ : ℝ}

private theorem scale_smaller (hc : g.vec.B (b.s.ei i.succ • b.d i.succ) τ) :
    g.vec.B (b.freq i • b.d i.succ) (-gap + τ) := by
  have he := h.product.smul_vec (h.gapLen i) hc
  rwa [Stack.ratio, mul_smul,
    Stack.Structure.ell_ei_smul h.valid.toGood.toStructure] at he

variable [CompleteSpace A]

/-- The defect stays tiny even in (ever changing) node units. -/
theorem scaled_d_bound
    (hf : g.vec.B (b.s.ei (Fin.last _) • b.defect) τ) (j) :
    g.vec.B (b.s.ei j • b.d j) τ := by
  induction j using Fin.reverseInduction with
  | last => rwa [d_last]
  | cast i ih =>
    rw [← freq, h.d_equation]
    refine (Cell.Good.source_bound (h.cell i) (h.prices i) h.large (h.bound_v i) ?_ ?_
      (h.scale_smaller i ih)).mono (by tiny_linarith only [h.large, h.nn])
    · rw [h.deform_input]; exact h.bound_F _
    · rw [h.deform_child]; exact h.bound_F _

theorem d_bound (hf : g.vec.B (b.s.ei (Fin.last _) • b.defect) τ) (j) :
    g.vec.B (b.d j) τ := by
  rw [← (Stack.Structure.ell_ei_smul h.valid.toGood.toStructure) j (b.d j)]
  exact (h.product.smul_vec (h.coarse j) (h.scaled_d_bound hf j)).mono
    (by tiny_linarith only [h.pos])

/-- Thus we recover very nearly the desired pulse in the cell equations. -/
theorem m_bound (hf : g.vec.B (b.s.ei (Fin.last _) • b.defect) τ) :
    g.vec.B (var (b.m i) - b.kick i) τ := by
  rw [var_m, add_sub_cancel_left]
  exact (h.scale_smaller i (h.scaled_d_bound hf _)).mono (by tiny_linarith only [h.pos])

end Defect

section Tail

variable {τ : ℝ}

private def pair (b : Replay A J) (j : Fin (J+2)) :=
  (var (b.Y j), var ((Stack.dual b.s).velocity (b.Y j)))

private theorem pair_eq (j) :
    pair b j =
      ((b.f j).1 *ᵥ (b.s.prim ∘ b.a j),
        (b.f j).2 *ᵥ (b.s.prim ∘ b.a j) + (b.f j).1 *ᵥ b.a j) :=
  Prod.ext rfl (Cell.Laws.var_velocity_twin
    (Stack.Structure.physical_laws h.valid.toGood.toStructure) _ _)

local notation "gg" => Gauge.prod (Gauge.vec g) (Gauge.vec g)

private theorem pair_bound {j} (ha : g.vec.B (b.a j) τ) :
    (gg).B (pair b j) (τ + 2*p) := by
  have hf := h.bound_F j
  have he := h.bound_prim.vec ha
  have cost : p + (τ + p) ≤ τ + 2*p := by tiny_linarith
  rw [h.pair_eq]
  exact ⟨(h.product.mulVec hf.1 he).mono cost,
    ((h.product.mulVec hf.2 he).mono cost).add
      ((h.product.mulVec hf.1 ha).mono (by tiny_linarith only [h.nn]))⟩

private theorem invert_bound {j x} (hx : g.vec.B ((b.f j).1 *ᵥ x) τ) :
    g.vec.B x (p + p + τ) := by
  have he := h.product.mulVec ((h.cell 0).product.adjugate (h.bound_F j).1) hx
  have hv : (b.f j).1.det = 1 := h.vol _
  rwa [adj_mulVec_cancel hv] at he

private theorem a_bound {j} (hp : (gg).B (pair b j) (τ + 2*p)) : g.vec.B (b.a j) (τ + 7*p) := by
  rw [h.pair_eq] at hp
  have hx := h.product.mulVec (h.bound_F j).2 (h.invert_bound hp.1)
  refine (h.invert_bound (j := j) (τ := τ + 5*p) ?_).mono (by tiny_linarith)
  simpa only [add_sub_cancel_left] using (hp.2.mono
    (show τ + 2*p ≤ τ + 5*p by tiny_linarith only [h.nn])).sub (hx.mono (by tiny_linarith))

private theorem unscale {x y : DifferentialLayer.Vec (Tgt A)}
    (hx : g.vec.B (var ((Stack.dual b.s).ei i.castSucc • x - (Stack.dual b.s).ei i.castSucc • y))
      (100*p + τ)) :
    g.vec.B (var x - var y) τ := by
  have he : var ((Stack.dual b.s).ei i.castSucc • x - (Stack.dual b.s).ei i.castSucc • y) =
      b.s.ei i.castSucc • (var x - var y) := by
    ext; simp [mul_sub]
  rw [he] at hx
  rw [← (Stack.Structure.ell_ei_smul h.valid.toGood.toStructure) i.castSucc (var x - var y)]
  exact (h.product.smul_vec (h.coarse _) hx).mono (by tiny_linarith only [h.large])

section
variable [CompleteSpace A]

/-- In physical units, control increments from the slot variables. -/
private theorem increment
    (hf : g.defo.B (var (b.F i.castSucc)) τ)
    (hv : g.vec.B (var (b.V i)) τ) :
    (gg).B (pair b i.succ - pair b i.castSucc) τ := by
  let G := r.dual (g.shift τ)
  have hd : ((Stack.dual b.s).cell i).Good G p gap :=
    (h.cell i).dual ((h.prices i).shift τ)
  have hp : τ ≤ p + τ := by tiny_linarith only [h.nn]
  have fd : G.defo.B (b.F i.castSucc) p :=
    Gauge.dual_defo.mpr ⟨h.bound_F _, hf.mono hp⟩
  have vd : G.vec.B (b.V i) p :=
    Gauge.dual_vec.mpr ⟨h.bound_v i, hv.mono hp⟩
  have bound := (hd.estimates h.large).displ_bound fd vd

  have w := Stack.Structure.dual h.toStructure
  rw [← h.deform_parent i, ← (hd.transfer h.large vd).displ_lift (h.slow_parent i),
    ← h.lift i, Stack.Structure.cell_velocity w, Stack.Structure.cell_velocity w] at bound
  exact ⟨h.unscale i (Gauge.dual_vec.mp bound.1).2,
    h.unscale i (Gauge.dual_vec.mp bound.2).2⟩

/-- Recovery. With root velocity and variations of layer velocity and frame
controlled, so too is the original candidate velocity. No losses per slot:
just add up the increments, in physical components over the whole stack. -/
theorem leaf_bound
    (hf : ∀ i : Fin (J+1), g.defo.B (var (b.F i.castSucc)) τ)
    (hv : ∀ i, g.vec.B (var (b.V i)) τ)
    (ha : g.vec.B (b.a 0) τ) :
    g.vec.B b.leaf (τ + 7*p) := by
  have hp (j) : (gg).B (pair b j) (τ + 2*p) := by
    induction j using Fin.induction with
    | zero => exact h.pair_bound ha
    | succ i ih =>
      have hi := h.increment i (hf _) (hv i)
      exact (hi.mono (by tiny_linarith only [h.nn])).of_sub ih
  rw [← a_last]
  exact h.a_bound (hp _)

end

theorem k_bound (hd : g.vec.B b.defect τ)
    (hp : g.vec.B b.pulse τ)
    (hl : g.vec.B b.leaf τ) :
    g.vec.B b.k (τ + 3*p) := by
  have pp := (h.cell 0).product
  have hf := h.bound_F (Fin.last _)
  have hb : r.mat3.B (DifferentialLayer.beta b.leafF) (p + p) :=
    (pp.mmul hf.1.transpose hf.2).sub (pp.mmul hf.2.transpose hf.1)
  have hv := h.product.mulVec hb (h.bound_prim.vec hl)
  have act : g.vec.B (b.act) τ :=
    (h.product.smul_vec (h.coarse _) hp).mono (by tiny_linarith only [h.pos])
  unfold defect at hd
  exact (add_sub_cancel_right b.k _) ▸ ((hd.of_sub act).mono
    (by tiny_linarith only [h.nn])).sub (hv.mono (by tiny_linarith))

end Tail
end Priced
end DifferentialLayer.Replay

/-!
## Root comparison

Paper III RF.m1. At the root after backward replay, suppose we relabel
onto a very close reference motion, transporting the effective momentum
and velocity with tiny errors. To use that velocity for the leading
calculation we drive it neutrally: project away a skew part to preserve
the vorticity condition exactly. Thus we have two needs.

* If the root stress return is tiny (in an early time norm), then
  the drive is very close to the true deformation variation (early).
  This is the early price of vorticity. See `Buffered.early`.
* Once we know how to predict that returned stress, the pressure
  comparison error (on the reference motion with that prediction) is
  tiny. See `Buffered.pressure`.

Both follow using the same calculation: the paired force estimate.
-/

/-! ### Driving with neutral inputs -/

namespace DifferentialLayer.Stack

variable {A : Type} {J : ℕ} [CommRing A]

/-- Preserve the first matrix (position-gradient variation) while
correcting the second (velocity-gradient variation) so the linearized
change in vorticity is zero. The new second component need no longer be a
time derivative. -/
def neutral [Algebra ℚ A] (F D : DifferentialLayer.Defo A) : DifferentialLayer.Defo A :=
  D - (0, (1/2 : ℚ) • (F.1.adjugateᵀ * Cell.linBeta F D))

variable (s : DifferentialLayer.Stack A J)

def actual (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A) :=
  Stack.variation s F (F.1.adjugate *ᵥ v)

def drift (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A) :=
  s.prim ∘ (F.1.adjugate *ᵥ v)

def integrated (F : DifferentialLayer.Mat3 A) (S : DifferentialLayer.Mat3 A) :=
  s.prim ∘ DifferentialLayer.force s.dx F S

/-- The comparison error with stress S. -/
def discrepancy (F : DifferentialLayer.Defo A)
    (v m : DifferentialLayer.Vec A) (S : DifferentialLayer.Mat3 A) :=
  F.1ᵀ *ᵥ m + DifferentialLayer.beta F *ᵥ (Stack.drift s) F v + (Stack.integrated s) F.1 S

variable [Algebra ℚ A]

/-- Neutral driving input associated to a reference velocity. -/
def steer (F : DifferentialLayer.Defo A)
    (v : DifferentialLayer.Vec A) := neutral F (Stack.actual s F v)

theorem steer_first (F : DifferentialLayer.Defo A) (v) :
    (Stack.steer s F v).1 = DifferentialLayer.jacobian s.dx (F.1 *ᵥ (Stack.drift s) F v) := sub_zero _

open Cell

theorem steer_beta {F} (vol : F.1.det = 1) (v : DifferentialLayer.Vec A) :
    linBeta F (Stack.steer s F v) = 0 := by
  rw [steer, neutral]
  generalize (Stack.actual s) F v = D
  let B := linBeta F D
  let Y := (1/2 : ℚ) • (F.1.adjugateᵀ * B)
  have skew : Bᵀ = -B := by
    simp [B, linBeta_eq]
    abel
  have half : F.1ᵀ * Y = (1/2 : ℚ) • B := by
    dsimp only [Y]
    rw [mul_smul_comm, ← mul_assoc, ← transpose_mul, adj_mul_cancel vol, transpose_one, one_mul]
  have eq : linBeta F (0, Y) = linBeta F D := by
    rw [linBeta_eq]
    simp only [transpose_zero, zero_mul, mul_zero, zero_add, add_zero]
    rw [show Yᵀ * F.1 = (F.1ᵀ * Y)ᵀ by simp, half, transpose_smul, skew, smul_neg,
      sub_neg_eq_add, ← add_smul]
    norm_num [B]
  rw [← add_eq_right (b := linBeta F
    (0, Y)), ← linBeta_add, sub_add_cancel, eq]

namespace Structure
variable {s} [TopologicalSpace A] (h : s.Structure)
  {F : DifferentialLayer.Defo A} {v : DifferentialLayer.Vec A}
include h

theorem pref_adjugate_velocity (hf : DifferentialLayer.DPred (s.pref 0) F)
    (hv : DifferentialLayer.VPred (s.pref 0) v) :
    DifferentialLayer.VPred (s.pref 0) (F.1.adjugate *ᵥ v) :=
  (Structure.pref_inv h 0).mulVec ((Structure.pref_inv h 0).adjugate hf.1) hv

theorem pref_actual (hf : DifferentialLayer.DPred (s.pref 0) F)
    (hv : DifferentialLayer.VPred (s.pref 0) v) :
    DifferentialLayer.DPred (s.pref 0) (Stack.actual s F v) :=
  have l := Structure.pref_inv h 0
  have a := Structure.pref_adjugate_velocity h hf hv
  ⟨l.jacobian (l.mulVec hf.1 (l.h a)), l.jacobian (l.addV (l.mulVec hf.2 (l.h a)) (l.mulVec hf.1 a))⟩

theorem pref_steer (hf : DifferentialLayer.DPred (s.pref 0) F)
    (hv : DifferentialLayer.VPred (s.pref 0) v) :
    DifferentialLayer.DPred (s.pref 0) (Stack.steer s F v) :=
  have l := Structure.pref_inv h 0
  have d := Structure.pref_actual h hf hv
  l.subD d ⟨l.zeroM,
    fun i j => l.rat _ (l.matMul (Inv.transpose (l.adjugate hf.1)) (l.linBeta hf d) i j)⟩

theorem trace_steer {y} (vol : (s.deform y).1.det = 1)
    (div : DifferentialLayer.divergence s.dx ((s.deform y).1.adjugate *ᵥ v) = 0) :
    ((Stack.steer s (s.deform y) v).1 * (s.deform y).1.adjugate).trace = 0 := by
  have hh := congrArg var (Structure.volume_twin h vol div)
  rw [var_det, var_one, trace_mul_comm] at hh
  rw [steer_first]
  exact hh

end Structure
end DifferentialLayer.Stack

/-! ### Paired estimates

The tie predicate packages first-order closeness, with the usual rules;
our tactic in comparing stress forcing is to compare entire twin forces,
so that differentiation of the forcing expression itself only appears
at zero stress (`var_integrated`).
-/

namespace Gauge

/-- Two fields at price `r`, difference saving `k`. -/
structure Tie {A : Type} [AddCommGroup A] (g : Gauge A) (k : ℝ) (x y : A) (r : ℝ) : Prop where
  left : g.B x r
  right : g.B y r
  error : g.B (x - y) (r - k)

namespace Tie
variable {A : Type} {r t k : ℝ}

section
variable [AddCommGroup A] {g : Gauge A} {x y x' y' : A}

theorem of_left (hk : 0 ≤ k) (b : g.B x r) (e : g.B (x - y) (r - k)) : (Gauge.Tie g) k x y r :=
  ⟨b, (e.mono (sub_le_self r hk)).symm.of_sub b, e⟩

theorem small (hk : 0 ≤ k) (b : g.B x (r - k)) : (Gauge.Tie g) k x 0 r :=
  ⟨b.mono (sub_le_self r hk), g.zero, (sub_zero x).symm ▸ b⟩

theorem mono (h : (Gauge.Tie g) k x y r) (le : r ≤ t) : (Gauge.Tie g) k x y t :=
  ⟨h.left.mono le, h.right.mono le, h.error.mono (sub_le_sub_right le _)⟩

theorem add (h : (Gauge.Tie g) k x y r) (h' : (Gauge.Tie g) k x' y' r) :
    (Gauge.Tie g) k (x + x') (y + y') r :=
  ⟨h.left.add h'.left, h.right.add h'.right, by rw [add_sub_add_comm]; exact h.error.add h'.error⟩

theorem sub (h : (Gauge.Tie g) k x y r) (h' : (Gauge.Tie g) k x' y' r) :
    (Gauge.Tie g) k (x - x') (y - y') r :=
  ⟨h.left.sub h'.left, h.right.sub h'.right, by rw [sub_sub_sub_comm]; exact h.error.sub h'.error⟩

theorem sum {x y : Fin 3 → A} (h : ∀ i, Gauge.Tie g k (x i) (y i) r) :
    (Gauge.Tie g) k (∑ i, x i) (∑ i, y i) r :=
  ⟨g.sum_bound fun i _ => (h i).left, g.sum_bound fun i _ => (h i).right, by
   rw [← Finset.sum_sub_distrib]; exact g.sum_bound fun i _ => (h i).error⟩

theorem vec {x y} : (Gauge.Tie g.vec) k x y r ↔ ∀ i, Gauge.Tie g k (x i) (y i) r :=
  ⟨fun h i => ⟨h.left i, h.right i, h.error i⟩,
    fun h => ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).error⟩⟩

theorem mat {x y} : (Gauge.Tie g.mat3) k x y r ↔ ∀ i j, Gauge.Tie g k (x i j) (y i j) r :=
  vec.trans (forall_congr' fun _ => vec)

theorem transpose {x y} (h : (Gauge.Tie g.mat3) k x y r) : (Gauge.Tie g.mat3) k xᵀ yᵀ r :=
  mat.mpr fun i j => mat.mp h j i

theorem fst {x y} (h : (Gauge.Tie g.defo) k x y r) : (Gauge.Tie g.mat3) k x.1 y.1 r :=
  ⟨h.left.1, h.right.1, h.error.1⟩

theorem snd {x y} (h : (Gauge.Tie g.defo) k x y r) : (Gauge.Tie g.mat3) k x.2 y.2 r :=
  ⟨h.left.2, h.right.2, h.error.2⟩

theorem mkD {x y u v} (h : (Gauge.Tie g.mat3) k x y r) (i : (Gauge.Tie g.mat3) k u v r) :
    (Gauge.Tie g.defo) k (x, u) (y, v) r :=
  ⟨⟨h.left, i.left⟩, ⟨h.right, i.right⟩, ⟨h.error, i.error⟩⟩

theorem dual {x y} {w : Gauge A} {σ} :
    (Gauge.Tie (g.dual (w.shift σ))) k x y r ↔
      (Gauge.Tie g) k (base x) (base y) r ∧ (Gauge.Tie w) k (var x) (var y) (r + σ) := by
  have e : r - k + σ = r + σ - k := by abel
  exact ⟨fun h => ⟨⟨h.left.1, h.right.1, h.error.1⟩,
      ⟨h.left.2, h.right.2, by rw [← e]; exact h.error.2⟩⟩,
    fun ⟨h, i⟩ => ⟨⟨h.left, i.left⟩, ⟨h.right, i.right⟩, ⟨h.error, i.error.mono e.ge⟩⟩⟩

theorem dual_vec {x y} {w : Gauge A} {σ} :
    (Gauge.Tie (g.dual (w.shift σ)).vec) k x y r ↔
      (Gauge.Tie g.vec) k (base x) (base y) r ∧ (Gauge.Tie w.vec) k (var x) (var y) (r + σ) := by
  simp only [vec, dual, forall_and]; rfl

theorem dual_mat {x y} {w : Gauge A} {σ} :
    (Gauge.Tie (g.dual (w.shift σ)).mat3) k x y r ↔
      (Gauge.Tie g.mat3) k (base x) (base y) r ∧ (Gauge.Tie w.mat3) k (var x) (var y) (r + σ) := by
  simp only [mat, dual, forall_and]; rfl

end
end Tie

namespace Product

variable {A : Type} [CommRing A] {g : Gauge A} (p : Gauge.Product g g g) {r t k : ℝ}

include p

theorem tie_mul {x y u v} (h : (Gauge.Tie g) k x y r) (i : (Gauge.Tie g) k u v t) :
    (Gauge.Tie g) k (x * u) (y * v) (r + t) := by
  refine ⟨p.mul h.left i.left, p.mul h.right i.right, ?_⟩
  rw [← sub_add_sub_cancel _ (y * u), ← sub_mul, ← mul_sub]
  exact ((p.mul h.error i.left).mono (by tiny_linarith)).add
    ((p.mul h.right i.error).mono (by tiny_linarith))

theorem tie_vec {x y u v} (h : (Gauge.Tie g.mat3) k x y r) (i : (Gauge.Tie g.vec) k u v t) :
    (Gauge.Tie g.vec) k (x *ᵥ u) (y *ᵥ v) (r + t) :=
  Tie.vec.mpr fun j => Tie.sum fun l => Product.tie_mul p (Tie.mat.mp h j l) (Tie.vec.mp i l)

theorem tie_mat {x y u v} (h : (Gauge.Tie g.mat3) k x y r) (i : (Gauge.Tie g.mat3) k u v t) :
    (Gauge.Tie g.mat3) k (x * u) (y * v) (r + t) :=
  Tie.mat.mpr fun j n => Tie.sum fun l => Product.tie_mul p (Tie.mat.mp h j l) (Tie.mat.mp i l n)

theorem tie_beta {x y} (h : (Gauge.Tie g.defo) k x y r) :
    (Gauge.Tie g.mat3) k (DifferentialLayer.beta x) (DifferentialLayer.beta y) (r + r) :=
  (Product.tie_mat p h.fst.transpose h.snd).sub (Product.tie_mat p h.snd.transpose h.fst)

theorem tie_adj {x y} (h : (Gauge.Tie g.mat3) k x y r) :
    (Gauge.Tie g.mat3) k x.adjugate y.adjugate (r + r) := by
  refine Tie.mat.mpr fun j n => ?_
  have e := Tie.mat.mp h
  rw [adjugate_entry, adjugate_entry]
  exact (Product.tie_mul p (e ..) (e ..)).sub (Product.tie_mul p (e ..) (e ..))

end Product
end Gauge

namespace DifferentialLayer.Stack

open Gauge

variable {A : Type} [CommRing A] {J : ℕ}
  {s : DifferentialLayer.Stack A J} {q k : ℝ} {g : Gauge A}

/-- Derivative cost needed at root. -/
structure Tariff (s : DifferentialLayer.Stack A J) (g : Gauge A) (q : ℝ) : Prop where
  prim : g.Cost g s.prim q
  dx (i) {x r} : s.pref 0 x → g.B x r → g.B (s.dx i x) (r + q)

namespace Tariff
variable (t : (Stack.Tariff s) g q) {r : ℝ}
include t

theorem integrate {x y} (h : (Gauge.Tie g.vec) k x y r) :
    (Gauge.Tie g.vec) k (s.prim ∘ x) (s.prim ∘ y) (r + q) := by
  refine ⟨t.prim.vec h.left, t.prim.vec h.right, ?_⟩
  rw [← DifferentialLayer.post_sub]
  exact (t.prim.vec h.error).mono (by tiny_linarith)

theorem dual {w} (h : (Stack.Tariff s) w q) (σ) :
    (Stack.Tariff (Stack.dual s)) (g.dual (w.shift σ)) q where
  prim := by
    intro x r hx
    have e : w.B (var x) (r + σ) := hx.2
    exact ⟨t.prim hx.1, (h.prim e).mono (by tiny_linarith)⟩
  dx i x r fx hx :=
    have e : w.B (var x) (r + σ) := hx.2
    ⟨t.dx i fx.1 hx.1, (h.dx i fx.2 e).mono (by tiny_linarith)⟩

variable [Algebra ℚ A] [TopologicalSpace A] (l : s.Structure)
include l

theorem diff (i) {x y} (h : (Gauge.Tie g) k x y r) (a : s.pref 0 x) (b : s.pref 0 y) :
    (Gauge.Tie g) k (s.dx i x) (s.dx i y) (r + q) := by
  refine ⟨t.dx i a h.left, t.dx i b h.right, ?_⟩
  rw [← map_sub]
  exact (t.dx i ((Structure.pref_inv l 0).sub a b) h.error).mono (by tiny_linarith)

theorem jacobian {x y} (h : (Gauge.Tie g.vec) k x y r)
    (a : DifferentialLayer.VPred (s.pref 0) x) (b : DifferentialLayer.VPred (s.pref 0) y) :
    (Gauge.Tie g.mat3) k (DifferentialLayer.jacobian s.dx x)
      (DifferentialLayer.jacobian s.dx y) (r + q) :=
  Tie.mat.mpr fun i j => t.diff l j (Tie.vec.mp h i) (a i) (b i)

theorem forcing (p : Gauge.Product g g g) {u} {x y S T} (h : (Gauge.Tie g.mat3) k x y r)
    (i : (Gauge.Tie g.mat3) k S T u)
    (a : DifferentialLayer.MPred (s.pref 0) S) (b : DifferentialLayer.MPred (s.pref 0) T) :
    (Gauge.Tie g.vec) k (Stack.integrated s x S) (Stack.integrated s y T) (u + 3*r + 2*q) :=
  have d : (Gauge.Tie g.vec) k (DifferentialLayer.div s.dx x S)
    (DifferentialLayer.div s.dx y T) (r + r + (u + q)) :=
    Tie.vec.mpr fun m => Tie.sum fun j => Tie.sum fun n =>
      Product.tie_mul p (Tie.mat.mp (Product.tie_adj p h) n j)
        (t.diff l n (Tie.mat.mp i m j) (a m j) (b m j))
  (t.integrate (Product.tie_vec p h.transpose d)).mono (by tiny_linarith)

end Tariff

/-- A weaker gauge with the same derivative fees. -/
structure Discount (s : DifferentialLayer.Stack A J) (g w : Gauge A)
    (q : ℝ) : Prop extends (Stack.Tariff s) w q where
  weaker {x r} : g.B x r → w.B x r
  product : Gauge.Product g w w

theorem Discount.tie {w} (d : (Stack.Discount s) g w q) {x y r} (h : (Gauge.Tie g.mat3) k x y r) :
    (Gauge.Tie w.mat3) k x y r :=
  ⟨fun i j => d.weaker (h.left i j), fun i j => d.weaker (h.right i j),
    fun i j => d.weaker (h.error i j)⟩

theorem var_integrated (s : DifferentialLayer.Stack A J)
    (F S : DifferentialLayer.Mat3 (Tgt A)) (pure : base S = 0) :
    var (Stack.integrated (Stack.dual s) F S) = (Stack.integrated s) (base F) (var S) :=
  congrArg (s.prim ∘ ·) (DifferentialLayer.var_force s.dx F S pure)

variable [Algebra ℚ A]

/-- Size of skew correction. -/
theorem correction {w} (p : Gauge.Product g g g) (m : Gauge.Product g w w)
    (stable : w.Stable) {F D u} (f : g.defo.B F q)
      (h : w.mat3.B (Cell.linBeta F D) u) :
    w.defo.B (D - neutral F D) (q + q + u) := by
  rw [neutral, sub_sub_cancel]
  exact ⟨w.mat3.zero, stable.mat3.smul _ (m.mmul (p.adjugate f.1).transpose h)⟩

end DifferentialLayer.Stack

namespace DifferentialLayer.Replay

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A] {J : ℕ}

/-- Comparison hypotheses. `σ` is the benchmark for the first variation;
the gauge `g` is unweighted; `r` is used only for the replay itself.
`k` is the saving, `q` a fee for this root comparison.
`C`, `v` are the deformation pair and velocity at the reference. -/
structure Buffered (b : Replay A J) (r g : Gauge A) (p gap : ℝ)
    (C : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A)
      (σ k q : ℝ) : Prop extends valid : b.Good r p gap where
  tariff : (Stack.Tariff b.s) g q
  ringGauge : DifferentialLayer.RingGauge g
  gain : 0 ≤ k
  fee : 0 ≤ q
  pref_f : DifferentialLayer.DPred (b.s.pref 0) C
  pref_current_ref : DifferentialLayer.VPred (b.s.pref 0) v
  frame : (Gauge.Tie g.defo) k (b.f 0) C q
  flow : (Gauge.Tie g.vec) k b.current v σ
  root_defect : g.vec.B (b.d 0) (σ - k)
  tiny : g.mat3.B (base (b.stress 0)) (-k)

/-! ### Root estimates -/

namespace Buffered
open Gauge Stack

variable {b : Replay A J} {r g : Gauge A} {p gap σ k q : ℝ}
  {C : DifferentialLayer.Defo A} {v : DifferentialLayer.Vec A}
  (h : b.Buffered r g p gap C v σ k q)
include h

theorem product : Gauge.Product g g g := h.ringGauge.product

theorem full : (Stack.Discount b.s) g g q := ⟨h.tariff, id, h.product⟩

theorem velocity : (Gauge.Tie g.vec) k (b.a 0) (C.1.adjugate *ᵥ v) (q + q + σ) := by
  rw [← h.piola]
  exact Product.tie_vec h.product (Product.tie_adj h.product h.frame.fst) h.flow

theorem label :
    (Gauge.Tie g.vec) k (b.s.prim ∘ b.a 0) (Stack.drift b.s C v) (q + q + σ + q) :=
  h.tariff.integrate h.velocity

local notation "actual" => Stack.actual b.s C v
local notation "mate" => (both C actual : DifferentialLayer.Defo (Tgt A))

variable [CompleteSpace A]

theorem variation : (Gauge.Tie g.defo) k (var (b.F 0)) actual (5*q + σ) := by
  have l := Structure.pref_inv h.valid.toGood.toStructure 0
  have f := Structure.pref_deform h.valid.toGood.toStructure (h.pref_y 0)
  have v := Structure.pref_adjugate_velocity h.valid.toGood.toStructure h.pref_f h.pref_current_ref
  have a := h.pref_a 0
  have j := h.tariff.jacobian h.toStructure
    (Product.tie_vec h.product h.frame.fst h.label)
    (l.mulVec f.1 (l.h a)) (l.mulVec h.pref_f.1 (l.h v))
  have costly := h.velocity.mono (le_add_of_nonneg_right h.fee)
  have j' := h.tariff.jacobian h.toStructure
    ((Product.tie_vec h.product h.frame.snd h.label).add
      (Product.tie_vec h.product h.frame.fst costly))
    (l.addV (l.mulVec f.2 (l.h a)) (l.mulVec f.1 a))
    (l.addV (l.mulVec h.pref_f.2 (l.h v)) (l.mulVec h.pref_f.1 v))
  rw [h.var_F]
  exact (j.mkD j').mono (by tiny_linarith)

variable {w : Gauge A}

theorem twin (d : (Stack.Discount b.s) g w q) :
    (Gauge.Tie (g.dual (w.shift σ)).defo) k (b.F 0) mate (5*q) := by
  have f := h.frame.mono (show q ≤ 5*q by tiny_linarith only [h.fee])
  exact (Tie.dual_mat.mpr ⟨f.fst, d.tie h.variation.fst⟩).mkD
    (Tie.dual_mat.mpr ⟨f.snd, d.tie h.variation.snd⟩)

theorem vorticity :
    (Gauge.Tie g.mat3) k (var (DifferentialLayer.beta (b.F 0)))
      (Cell.linBeta C actual) (5*q + 5*q + σ) := by
  have h' := Product.tie_beta (h.product.dual (h.product.shift _)) (h.twin h.full)
  have b := (Tie.dual_mat.mp h').2
  rw [Cell.var_beta mate] at b
  exact b

-- We expose the priced expressions in this and the final comparisons by
-- an equality, to allow different presentations in the application.
theorem driven {D} (eq : (Stack.steer b.s) C v = D) : g.defo.B D (12*q + σ) := by
  subst D
  have e := correction h.product h.product h.ringGauge.stable h.frame.right h.vorticity.right
  exact (e.symm.mono (by tiny_linarith)).of_sub (h.variation.right.mono
    (by tiny_linarith only [h.fee]))

/-- Compare first variations in the impulse formula. On the reference side
we use zero base stress and zero returned actuator and defect; the result
there only depends on the predicted stress variation `S`. -/
theorem impulse_link (d : (Stack.Discount b.s) g w q) {u S}
    (hu : 0 ≤ u) (a : DifferentialLayer.MPred (b.s.pref 0) S)
    (hs : (Gauge.Tie w.mat3) k (var (b.stress 0)) S (u + σ)) :
    (Gauge.Tie w.vec) k (var b.impulse) (0 - (Stack.integrated b.s) C.1 S) (σ + u + 17*q) := by
  have twinS : (Gauge.Tie (g.dual (w.shift σ)).mat3) k (b.stress 0) (both 0 S) u :=
    Tie.dual_mat.mpr ⟨Tie.small h.gain (h.tiny.mono (by tiny_linarith only [hu])), hs⟩
  have force := (h.tariff.dual d.toTariff σ).forcing (Structure.dual h.toStructure)
    (h.product.dual (d.product.shift σ)) (h.twin d).fst twinS (h.pref_stress 0)
    (fun i j => ⟨(Structure.pref_inv h.valid.toGood.toStructure _).zero, a i j⟩)
  have z := (Tie.dual_vec.mp force).2
  rw [var_integrated b.s _ (both 0 S) rfl] at z

  have defc : (Gauge.Tie w.vec) k (b.d 0) 0 σ :=
    Tie.small h.gain (fun i => d.weaker (h.root_defect i))
  rw [impulse, R_zero, var_sub, var_both]
  exact (defc.mono (by tiny_linarith only [hu, h.fee])).sub (z.mono (by tiny_linarith))

/-- Early comparison: stress suppression implies drive accuracy. -/
theorem early (d : (Stack.Discount b.s) g w q) (small : w.mat3.B (var (b.stress 0)) (σ - k))
    {D} (eq : (Stack.steer b.s) C v = D) :
    w.defo.B (var (b.F 0) - D) (σ - k + 20*q) := by
  subst D
  have tiny : w.vec.B (var b.impulse) (σ + 0 + 17*q - k) := by
    have i := (h.impulse_link d (u := 0) le_rfl
      (Structure.pref_inv h.valid.toGood.toStructure 0).zeroM
      (Tie.small h.gain (by rwa [zero_add]))).error
    rwa [integrated, DifferentialLayer.force_zero,
      DifferentialLayer.post_zero, sub_zero, sub_zero] at i
  -- Thus the varied vorticity is tiny as well, hence the correction
  -- making the drive neutral is affordable.
  have j : w.mat3.B (var (DifferentialLayer.jacobian (Stack.dual b.s).dx b.impulse)) (σ - k + 18*q) :=
    fun i r => (d.dx r (h.impulse_pref i).2 (tiny i)).mono (by tiny_linarith)
  have e : w.mat3.B (Cell.linBeta C actual) (σ - k + 18*q) := by
    apply ((d.tie h.vorticity).error.symm.mono (by tiny_linarith only [h.fee])).of_sub
    rw [h.beta_eq, var_sub, var_transpose]
    exact j.sub j.transpose
  have stable := Gauge.stable_of_product d.product h.ringGauge.rat
  have close : w.defo.B (var (b.F 0) - actual) (5*q + σ - k) :=
    ⟨(d.tie h.variation.fst).error, (d.tie h.variation.snd).error⟩
  exact (close.mono (by tiny_linarith only [h.fee])).trans
    ((correction h.product d.product stable h.frame.right e).mono (by tiny_linarith))

/-- Final comparison: a stress prediction gives a pressure prediction
with similar accuracy. `m` is the transported momentum. -/
theorem pressure {m S u}
    (transport : ∀ z, g.vec.B b.moment z → (Gauge.Tie g.vec) k b.moment m z)
    (hu : 0 ≤ u) (a : DifferentialLayer.MPred (b.s.pref 0) S)
    (hs : (Gauge.Tie g.mat3) k (var (b.stress 0)) S (u + σ))
    {d} (eq : (Stack.discrepancy b.s) C v m S = d) :
    g.vec.B d (σ + u + 20*q - k) := by
  subst d
  -- Compare both sides of Fᵀ moment = effective.
  have i := h.impulse_link h.full hu a hs
  have j := Product.tie_vec h.product (Product.tie_beta h.product h.frame) h.label
  have cov : (Gauge.Tie g.vec) k b.effective
      (0 - (Stack.integrated b.s) C.1 S - DifferentialLayer.beta C *ᵥ (Stack.drift b.s) C v)
        (σ + u + 17*q) :=
    i.sub (j.mono (by tiny_linarith only [h.fee, hu]))
  have t := transport _ (h.product.mulVec (h.product.adjugate h.frame.left.1).transpose cov.left)
  have z := Product.tie_vec h.product h.frame.fst.transpose t
  rw [h.cov] at z
  have gap := (z.sub (cov.mono (by tiny_linarith only [h.fee]))).error.symm
  rw [sub_self, sub_zero, sub_sub_eq_add_sub, sub_sub_eq_add_sub, sub_zero] at gap
  exact gap.mono (by tiny_linarith)

end Buffered
end DifferentialLayer.Replay

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
