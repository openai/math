module

import OAI.Tactic.TinyLinarith.SmallLinearGoals
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Cell.PivotAndLabelDisplacementEquation
public import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.NonlinearStackPrice
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Unlock

/-!
# Probe splitting at a pivot

Paper III RM / RF. We may use an exact ordinary pivot on the
probe-independent part and lag coordinates (RM.h2) on the probe-oscillatory
part. This file justifies the splitting algebraically for a cell
with through-probe quiet base deformation and motion, determinant one
on its angular Jacobian.

* `det_frozen`: determinant from a frozen solution.
* `Score.Bell`: the setting. Probe k, slot i. No relation between this
  probe average and the gates needed.
* Probe averaging commutes through both ends of the pivot, Lag operator,
  both conversions. Oscillatory inputs give the simple Lag pivot formula.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

section
variable {R : Type} [CommRing R]

open Matrix in
theorem piola_trace {D : DifferentialLayer.Vec (DifferentialLayer.Der R)}
    {M} (h : DifferentialLayer.Rows D M) (v : DifferentialLayer.Vec R) :
    ∑ i, D i ((M.adjugate *ᵥ v) i) = trace (M.adjugate * DifferentialLayer.jacobian D v) := by
  simp only [mulVec, dotProduct, map_sum, DifferentialLayer.der_mul,
    trace, diag_apply, mul_apply, DifferentialLayer.jacobian_apply,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h.piola, zero_mul, Finset.sum_const_zero, zero_add]

theorem det_frozen [Algebra ℚ R] {c : DifferentialLayer.Cell R} {F S m X} (l : c.Laws)
    (h : c.fRes F S m X = 0) : (c.frozen.km X.1).det = 1 := by
  have hm : c.frozen.Slow (c.avg ∘ X.1) := fun i => l.slow_avg _
  have hv := ((l.frozen.pack_zero_iff hm _ _ _).mp h).2.1
  have hz : c.frozen.detRate X.1 = 0 := by
    rw [← hv, Cell.detRate, ← piola_trace (l.frozen.rows_km _), map_sum]
    exact Finset.sum_eq_zero fun _ _ => l.avg_b _ _
  rw [l.frozen.det_eq, hz, map_zero, add_zero]
end

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

namespace Score
open A

/-- Average on the probe on states. -/
abbrev avgState (k : I) : DifferentialLayer.State w.Sym →+ DifferentialLayer.State w.Sym :=
    LayerSplice.Stock.onState (avg k)

theorem avgState_apply (k : I) (z : DifferentialLayer.State w.Sym) :
    avgState k z = (avg k ∘ z.1, avg k z.2) := rfl

theorem avgState_zero {k : I} {z : DifferentialLayer.State w.Sym} :
    avgState k z = 0 ↔ DifferentialLayer.SPred (fun x => avg k x = 0) z :=
  ⟨fun h => ⟨fun _ => congrFun (congrArg Prod.fst h) _, congrArg Prod.snd h⟩,
   fun h => Prod.ext (funext h.1) h.2⟩

theorem avgState_eq {k : I} {z : DifferentialLayer.State w.Sym} :
    avgState k z = z ↔ DifferentialLayer.SPred (Indep k) z :=
  ⟨fun h => ⟨fun _ => congrFun (congrArg Prod.fst h) _, congrArg Prod.snd h⟩,
   fun h => Prod.ext (funext h.1) h.2⟩

theorem avgState_proj (k : I) (z : DifferentialLayer.State w.Sym) :
    avgState k (avgState k z) = avgState k z :=
  avgState_eq.mpr ⟨fun _ => A.indep_avg _ _, A.indep_avg _ _⟩

structure Bell (s : Score w J) (i : Fin (J + 1)) (k : I)
    (F : DifferentialLayer.Defo w.Sym) (v : DifferentialLayer.Vec w.Sym) : Prop where
  ok : s.OK
  slot : s.slot k = i
  frame : DifferentialLayer.DPred (Indep k) F
  velocity : DifferentialLayer.VPred (Indep k) v
  det : ((s.cell i).frozen.km v).det = 1

variable {s : Score w J} {i : Fin (J + 1)} {k : I}

local notation "c" => s.cell i

theorem kill_avg (e : s.slot k = i) (x) : avg k ((c).avg x) = (c).avg x :=
  indep_avg e x

theorem kill_avg' (e : s.slot k = i) (x) : (c).avg (avg k x) = (c).avg x :=
  ((commute_avg (fun _ _ => avg_comm k _) x).symm.trans (kill_avg e _))

theorem kill_zero (e : s.slot k = i) {x} (hx : avg k x = 0) : (c).avg x = 0 := by
  rw [← kill_avg' e, hx, map_zero]

namespace Bell

private theorem plus (x y : DifferentialLayer.Vec w.Sym) :
    avg k ∘ (x + y) = avg k ∘ x + avg k ∘ y :=
  funext fun _ => map_add ..

private theorem minus (x y : DifferentialLayer.Vec w.Sym) :
    avg k ∘ (x - y) = avg k ∘ x - avg k ∘ y :=
  funext fun _ => map_sub ..

private theorem prim (x : DifferentialLayer.Vec w.Sym) :
    avg k ∘ (c).h x = (c).h (avg k ∘ x) :=
  funext fun _ => (prim_avg ..).symm

private theorem dot {x : DifferentialLayer.Vec w.Sym} (hx : DifferentialLayer.VPred (Indep k) x) (y) :
    avg k (x ⬝ᵥ y) = x ⬝ᵥ (avg k ∘ y) := by
  rw [dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => (hx j).avg_mul _

private theorem matrix {M : DifferentialLayer.Mat3 w.Sym}
    (hM : DifferentialLayer.MPred (Indep k) M) (y) :
    avg k ∘ (M *ᵥ y) = M *ᵥ (avg k ∘ y) :=
  funext fun _ => dot (hM _) _

variable {F : DifferentialLayer.Defo w.Sym} {v : DifferentialLayer.Vec w.Sym} (h : s.Bell i k F v)
include h

theorem id : (Cell.LagId (c)) F v :=
  Cell.lag_identity _ _ _ (h.ok.laws i) h.det

theorem avg_fromLag (z) :
    avgState k (Cell.fromLag (c) F v z) = (Cell.fromLag (c)) F v (avgState k z) := by
  have a := h.ok.indep_inv i k
  have af := a.parent h.frame
  have q := a.frozen.km h.velocity
  apply Prod.ext
  · dsimp only [avgState_apply, Cell.fromLag]
    rw [plus, matrix q, matrix (M := DifferentialLayer.jacobian (c).b v)
      (a.frozen.jacobian h.velocity), prim]
  · dsimp only [avgState_apply, Cell.fromLag, Cell.lagGradient]
    rw [map_add, dotProduct_comm, dot _ _, matrix q, prim, dotProduct_comm]
    exact a.addV (a.mulVec (a.gram af) h.velocity)
      (a.ratV _ (a.mulVec (a.beta af) (a.h h.velocity)))

theorem fast_avg (j x) : avg k ((c).b j x) = (c).b j (avg k x) :=
  ((h.ok.curved_fast i j).avg k x).symm

theorem avg_lagOp (z) :
    avgState k (Cell.lagOp (c) F v z) = (Cell.lagOp (c)) F v (avgState k z) := by
  have a := h.ok.indep_inv i k
  have af := a.fChild h.frame h.velocity
  dsimp only [avgState_apply, Cell.lagOp, DifferentialLayer.lagZ]
  rw [minus, plus, matrix (a.gram af), matrix (a.beta af)]
  have p : avg k ∘ (c).prim ∘ z.1 = (c).prim ∘ avg k ∘ z.1 :=
    prim (s := s) (i := i) (k := k) z.1
  rw [p]
  have d : avg k ∘ DifferentialLayer.grad (c).b z.2 = DifferentialLayer.grad
    (c).b (avg k z.2) := funext fun j => h.fast_avg j z.2
  simp [d, Matrix.trace, DifferentialLayer.jacobian_apply, h.fast_avg]

omit h in
theorem fromLag_zero (s : Score w J) (i F v) : (Cell.fromLag (s.cell i)) F v 0 = 0 := by
  have e : (s.cell i).h 0 = 0 := funext fun _ => map_zero _
  simp [Cell.fromLag, e, Cell.lagGradient]

omit h in
theorem lagOp_zero (s : Score w J) (i F v) : (Cell.lagOp (s.cell i)) F v 0 = 0 := by
  have e : (s.cell i).prim ∘ (0 : DifferentialLayer.Vec w.Sym) = 0 := funext fun _ => map_zero _
  have d : DifferentialLayer.grad (s.cell i).b 0 = 0 := funext fun _ => map_zero _
  simp [Cell.lagOp, DifferentialLayer.lagZ, e, d, Matrix.trace, DifferentialLayer.jacobian_apply]

theorem avg_toLag (z) :
    avgState k (Cell.toLag (c) F v z) = (Cell.toLag (c)) F v (avgState k z) := by
  rw [← h.id.to_from (avgState k _), ← h.avg_fromLag, h.id.from_to]

local notation "low" => LayerSplice.Stock.onState (Cell.avg (s.cell i))

theorem split (m z) : (c).lin F v 0 0 m (Cell.fromLag (c) F v z) =
    low (Cell.fromLag (c) F v z) +
      (Cell.lagOp (c) F v z - (m, 0) - low (Cell.lagOp (c) F v z - (m, 0))) := by
  rw [h.id.lin]
  apply Prod.ext
  · rfl
  · dsimp only [Prod.snd_add, Prod.snd_sub, LayerSplice.Stock.onState]
    simp [Cell.osc, add_comm]

section

theorem low_avg (x) : low (avgState k x) = low x :=
  Prod.ext (funext fun _ => kill_avg' h.slot _) (kill_avg' h.slot _)

theorem avg_low (x) : avgState k (low x) = low x :=
  Prod.ext (funext fun _ => kill_avg h.slot _) (kill_avg h.slot _)

theorem low_zero {x} (hx : avgState k x = 0) : low x = 0 := by rw [← h.low_avg, hx, map_zero]

end

theorem pivot (z) : (c).pivot F v (Cell.fromLag (c) F v z) =
    low (Cell.fromLag (c) F v z) + (Cell.lagOp (c) F v z - low (Cell.lagOp (c) F v z)) := by
  rw [Cell.pivot, h.split, show (_, _) =
    (0 : DifferentialLayer.State w.Sym) from rfl, sub_zero]

theorem avg_pivot (z) :
    avgState k ((c).pivot F v z) = (c).pivot F v (avgState k z) := by
  rw [← h.id.from_to z, h.pivot, h.avg_fromLag, h.pivot, map_add, map_sub, h.avg_low, h.avg_low,
      ← h.avg_fromLag, ← h.avg_lagOp, h.low_avg, h.low_avg]

theorem toLag_zero : (Cell.toLag (c)) F v 0 = 0 := by
  simpa only [fromLag_zero] using h.id.to_from 0

theorem lin_osc {m z} (hm : DifferentialLayer.VPred (fun x => avg k x = 0) m)
    (hz : avgState k z = 0) :
    (c).lin F v 0 0 m (Cell.fromLag (c) F v z) = (Cell.lagOp (c)) F v z - (m, 0) := by
  have e : avgState k (m, 0) = 0 := avgState_zero.mpr ⟨hm, map_zero _⟩
  rw [h.split, h.low_zero (by rw [h.avg_fromLag, hz, fromLag_zero]),
      h.low_zero (by rw [map_sub, h.avg_lagOp, hz, lagOp_zero, e, sub_self]),
      sub_zero, zero_add]

theorem from_osc {z} (hz : avgState k z = 0) :
    (c).pivot F v (Cell.fromLag (c) F v z) = (Cell.lagOp (c)) F v z := by
  rw [Cell.pivot, h.lin_osc (m := 0) (fun _ => map_zero _) hz,
    show (_, _) = (0 : DifferentialLayer.State w.Sym) from rfl, sub_zero]

theorem to_osc {z} (hz : avgState k z = 0) :
    (c).pivot F v z = (Cell.lagOp (c)) F v (Cell.toLag (c) F v z) := by
  rw [← h.from_osc (by rw [h.avg_toLag, hz, h.toLag_zero]), h.id.from_to]

end Bell
end Score

end PressureFeedback.NonlinearStack

/-!
## Properties of the Lag conversion

Complements `ProbeSplittingAtPivot`.
-/

namespace PressureFeedback

open Matrix

set_option autoImplicit false

namespace DifferentialLayer.Cell

variable {A : Type} [CommRing A] [Algebra ℚ A]

section
variable (c : DifferentialLayer.Cell A) (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A)

theorem fromLag_add (x y) :
    (Cell.fromLag c) F v (x + y) = (Cell.fromLag c) F v x + (Cell.fromLag c) F v y := by
  have a : c.h (x.1 + y.1) = c.h x.1 + c.h y.1 := funext fun _ => map_add ..
  apply Prod.ext
  · simp only [fromLag, Prod.fst_add, a, mulVec_add]
    rw [add_add_add_comm]
  · simp only [fromLag, Prod.snd_add, Prod.fst_add, a, mulVec_add, lagGradient, add_dotProduct]
    rw [add_add_add_comm]

variable {R : Type} [CommSemiring R] [Algebra R A]

theorem fromLag_smul (a : R) (hp : ∀ x, c.prim (a • x) = a • c.prim x) (x) :
    (Cell.fromLag c) F v (a • x) = a • (Cell.fromLag c) F v x := by
  have e : c.h (a • x.1) = a • c.h x.1 := funext fun _ => hp _
  simp only [fromLag, Prod.smul_fst, Prod.smul_snd, e, mulVec_smul, lagGradient,
    smul_dotProduct, ← smul_add]
  rfl
end

variable {c : DifferentialLayer.Cell A} {F : DifferentialLayer.Defo A}
  {v : DifferentialLayer.Vec A} {z : DifferentialLayer.State A}

section
variable [TopologicalSpace A] {P : A → Prop}

theorem Inv1.fromLag (a : c.Inv1 P) (hF : DifferentialLayer.DPred P F)
    (hv : DifferentialLayer.VPred P v)
    (hz : DifferentialLayer.SPred P z) : DifferentialLayer.SPred P (Cell.fromLag c F v z) :=
  let p := a.parent hF
  let q := a.frozen.km hv
  let x := a.h hz.1
  ⟨a.addV (a.mulVec q hz.1) (a.mulVec (a.frozen.jacobian hv) x),
   a.add hz.2 (a.dotProduct (a.mulVec q x) (a.addV (a.mulVec (a.gram p) hv)
      (a.ratV _ (a.mulVec (a.beta p) (a.h hv)))))⟩

theorem Ideal.fromLag (a : c.Ideal P) (hz : DifferentialLayer.SPred P z) :
    DifferentialLayer.SPred P (Cell.fromLag c F v z) :=
  let x := a.h hz.1
  ⟨a.addV (a.mulVec_left _ hz.1) (a.mulVec_left _ x),
    a.add hz.2 (a.dotProduct_right _ (a.mulVec_left (c.frozen.km v) x))⟩

end

/-! ## Costs

Fixed coefficients charged to `g`. Input-to-output in the
possibly weighted gauge `h`. No costs needed for `b` in
the `h` gauge.
-/

structure LagFee (c : DifferentialLayer.Cell A)
    (F : DifferentialLayer.Defo A) (v : DifferentialLayer.Vec A)
    (g h : Gauge A) (p : ℝ) : Prop where
  nn : 0 ≤ p
  mul : Gauge.Product g g g
  one : g.B 1 p
  stable : g.Stable
  useMul : Gauge.Product g h h
  dyn : h.Cost h c.prim p
  prim : g.Cost g c.prim p
  avg : g.Cost g c.avg p
  fast (j) : g.Cost g (c.b j) p
  feeF : g.defo.B F p
  feeV : g.vec.B v p

namespace LagFee
variable {g h : Gauge A} {p : ℝ}
variable (a : (Cell.LagFee c) F v g h p)
include a

theorem rate : g.mat3.B (DifferentialLayer.jacobian c.b v) (2 * p) :=
  (Gauge.cost_jacobian a.fast a.feeV).mono (two_mul _).symm.le

theorem km : g.mat3.B (c.frozen.km v) (3 * p) :=
  (a.one.matrix_one.mono (by tiny_linarith only [a.nn])).add
    ((Gauge.cost_jacobian a.fast (a.prim.vec a.feeV)).mono (by tiny_linarith only [a.nn]))

theorem gradient {u r} (hu : h.vec.B u r) :
    h.B (Cell.lagGradient c F v u) (r + 6 * p) := by
  have P : g.defo.B (c.parent F) (p + p) :=
    ⟨a.avg.mat3 a.feeF.1, a.avg.mat3 a.feeF.2⟩
  have G := a.mul.mmul P.1.transpose P.1
  have B := (a.mul.mmul P.1.transpose P.2).sub (a.mul.mmul P.2.transpose P.1)
  exact a.useMul.symm.dot hu (((a.mul.mulVec G a.feeV).mono (by tiny_linarith only [a.nn])).add
    (a.stable.vec.smul _ ((a.mul.mulVec B (a.prim.vec a.feeV)).mono (by tiny_linarith only [a.nn]))))

theorem velocity {r} (hz : h.vec.B z.1 r) :
    h.vec.B (Cell.fromLag c F v z).1 (r + 3 * p) :=
  ((a.useMul.mulVec a.km hz).mono (add_comm ..).le).add
    ((a.useMul.mulVec a.rate (a.dyn.vec hz)).mono (by tiny_linarith only [a.nn]))

theorem cost : h.state.Cost h.state (Cell.fromLag c F v) (10 * p) := by
  intro x r hx
  exact ⟨(a.velocity (z := x) hx.1).mono (by tiny_linarith only [a.nn]),
    (hx.2.mono (by tiny_linarith only [a.nn])).add
      ((a.gradient (a.useMul.mulVec a.km (a.dyn.vec hx.1))).mono (by tiny_linarith only [a.nn]))⟩

end LagFee
end DifferentialLayer.Cell

namespace NonlinearStack.Mark.CellOK
open Analysis.AsymptoticField DifferentialLayer

variable [Scale] {A : Type} [CommRing A] [Module 𝓡 A] [Algebra ℚ A] [TopologicalSpace A]
variable {m : Mark A} {c : DifferentialLayer.Cell A}

/-- Mark propagation through Lag conversion. -/
theorem fromLag {F v z} (h : m.CellOK c) (hF : m.defo.ok F)
    (hv : m.vec.ok v) (hz : m.state.ok z) :
    m.state.ok (fun t => Cell.fromLag c (F t) (v t) (z t)) := by
  have l := h.toLaws
  have q := h.frozen.km hv
  have x := h.relabel hz.1
  constructor
  · exact l.vec.add (h.mv q hz.1) (h.mv (h.frozen.jacobian hv) x)
  · have p := h.parent hF
    have t {M} (hm : m.mat.ok M) : m.mat.ok (fun t => (M t)ᵀ) :=
      fun j k => hm k j
    have g := h.mm (t p.1) p.1
    have b := l.mat.sub (h.mm (t p.1) p.2) (h.mm (t p.2) p.1)
    exact l.add hz.2 (l.sum Finset.univ fun i _ => h.mul (h.mv q x i)
      (l.add (h.mv g hv i) (h.rat _ (h.mv b (h.relabel hv) i))))

end NonlinearStack.Mark.CellOK

namespace NonlinearStack
open Analysis.AsymptoticField DifferentialLayer

/-! Stock specialization for the fixed coefficients. -/

variable [Scale] {A : Type} [NormedCommRing A] [NormedAlgebra 𝓡 A]
  [IsUltrametricDist A] [Algebra ℚ A] {s : LayerSplice.Stock A}
    {c : DifferentialLayer.Cell A} {p gap : ℝ}

omit [IsUltrametricDist A] in
theorem Stock.OK.stable (h : (Stock.OK s)) (i j) : (s.test i j).Stable where
  smul q x _ hx := by
    have e : ‖(q : 𝓡)‖ ≤ Real.exp 0 := by
      rw [Real.exp_zero, ← map_ratCast (fixedHom (𝕜 := ℝ))]
      exact norm_fixed_le _
    simpa only [Rat.cast_smul_eq_qsmul, zero_add] using h.smul e hx

theorem CellLaw.fast_cost (h : CellLaw s c p gap) (i j k) :
    (s.test i j).Cost (s.test i j) (c.b k) p := by
  intro x r hx
  have a := h.d_cost i j k hx
  have b := h.gap_cost i j k hx
  rw [← sub_sub_cancel (c.d k x) (c.b k x)]
  exact a.sub (b.mono (by tiny_linarith only [h.nn, h.pos]))

theorem CellLaw.lag_fee (h : CellLaw s c p gap) (ok : (Stock.OK s)) {F v}
    (hf : (s.test 0 0).defo.B F p) (hv : (s.test 0 0).vec.B v p) :
    (Cell.LagFee c) F v (s.test 0 0) (s.test 0 0) p :=
  have m : Gauge.Product (s.test 0 0) (s.test 0 0) (s.test 0 0) :=
    ⟨fun _ _ _ _ a b => ok.mul a b⟩
  have t := h.prim_cost 0 0 (by decide)
  ⟨h.nn, m, ok.one.mono h.nn, ok.stable .., m, t, t, h.avg_cost .., h.fast_cost 0 0, hf, hv⟩

end NonlinearStack
end PressureFeedback

end

/-!
## Velocity estimates through a deadline (RF)

Basic gauges for the velocity stability arguments and the
ordinary/resonant reductions.
-/

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

/-- A velocity-test region: one label, all angles, closed time from
launch, log allowance. -/
structure Brief (w : World I) where
  x : AsymptoticVector3
  stop : 𝓡
  pay : 𝓡 → ℝ
  hx : x ∈ w.W
  final : stop ∈ w.U
  mono : MonotoneOn pay (Icc w.start stop)
  ok : w.OK

namespace Brief
open Real (exp)

variable (d : Brief w)

abbrev span := Icc w.start d.stop
def atPt (t : 𝓡) (θ) := w.here (t, d.x, θ)

omit [Fintype I] [DecidableEq I] in
theorem sub : d.span ⊆ w.U := d.ok.ord.out d.ok.start d.final

def fee : Gauge w.Sym where
  B a p := ∀ t ∈ d.span, ∀ θ, ‖a (d.atPt t θ)‖ ≤ exp (p + d.pay t)
  zero _ _ _ := by simp [Real.exp_nonneg]
  add ha hb t ht θ := (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ha t ht θ) (hb t ht θ))
  neg ha t ht θ := by simpa using ha t ht θ
  mono ha h t ht θ := (ha t ht θ).trans (by gcongr)

variable {a : w.Sym} {r : ℝ}

theorem vector {u : DifferentialLayer.Vec w.Sym} :
    d.fee.vec.B u r ↔ ∀ t ∈ d.span, ∀ θ, ‖A.vec (d.atPt t θ) u‖ ≤ exp (r + d.pay t) :=
  ⟨fun h t ht θ => (pi_norm_le_iff_of_nonempty _).mpr fun i => h i t ht θ,
    fun h i t ht θ => (pi_norm_le_iff_of_nonempty _).mp (h t ht θ) i⟩

theorem state {z : DifferentialLayer.State w.Sym} :
    d.fee.state.B z r ↔ ∀ t ∈ d.span, Relay.Pays w t d.x z (exp (r + d.pay t)) :=
  ⟨fun h t ht θ => ⟨d.vector.mp h.1 t ht θ, h.2 t ht θ⟩,
   fun h => ⟨d.vector.mpr (fun t ht θ => (h t ht θ).1), fun t ht θ => (h t ht θ).2⟩⟩

theorem mix : Gauge.Product (Gauge.norm _) d.fee d.fee :=
  ⟨fun f _ _ _ hf hg t ht θ => by
    rw [A.mul_apply, norm_mul, add_assoc, Real.exp_add]
    exact mul_le_mul ((f.norm_apply_le _).trans hf) (hg t ht θ)
      (norm_nonneg _) (Real.exp_pos _).le⟩

omit [Fintype I] [DecidableEq I] in
theorem mem {t} (ht : t ∈ d.span) {θ} : d.atPt t θ ∈ w.box.S :=
  d.ok.here_mem.mpr ⟨d.sub ht, d.hx, trivial⟩

theorem prim (h : d.fee.B a r) : d.fee.B (A.prim a) r := by
  intro t ht θ
  refine A.norm_prim_le (d.mem ht) ?_
  intro u hu
  change u ∈ uIcc 0 (t - w.start) at hu
  rw [uIcc_of_le (show 0 ≤ t - w.start from sub_nonneg.mpr ht.1)] at hu
  have lo := le_add_of_nonneg_left (a := w.start) hu.1
  have hi : u + w.start ≤ t := le_sub_iff_add_le.mp hu.2
  have h' : u + w.start ∈ d.span := ⟨lo, hi.trans ht.2⟩
  simpa [atPt, World.here] using (h _ h' θ).trans
    (Real.exp_le_exp.mpr (add_le_add_right (d.mono h' ht hi) r))

private theorem fiber (h : d.fee.B a r) {t} (ht : t ∈ d.span) (θ k) (v : 𝓡) :
    ‖a (d.atPt t θ + v • ea k)‖ ≤ exp (r + d.pay t) := by
  simp [atPt, World.here, World.cap, ea]
  rw [← d.ok.da_inv (w.da * θ + v • Pi.single k 1)]
  exact h t ht _

theorem avg (k) (h : d.fee.B a r) : d.fee.B (A.avg k a) r :=
  fun _ ht θ => A.norm_avg_le (d.mem ht) (d.fiber h ht θ k)

theorem anti (k) (h : d.fee.B a r) : d.fee.B (w.anti k a) r := by
  intro t ht θ
  change ‖(w.da k)⁻¹ * _‖ ≤ _
  rw [norm_mul, norm_inv, inv_mul_le_iff₀ (by exact norm_pos_iff.mpr (d.ok.da k).ne')]
  simpa [d.ok.box_per] using A.norm_anti_le (d.mem ht) (d.fiber h ht θ k)

variable {s : Score w J} {i : Fin (J + 1)} {p : ℝ}

theorem slotAvg (s : Score w J) (i) (h : d.fee.B a r) :
    d.fee.B ((s.cell i).avg a) r :=
  Score.avg_induction (P := (d.fee.B · r)) (fun k _ _ => d.avg k) h

theorem fastHom (hs : s.OK) (hd : s.Dual i p) : (s.cell i).FastHom d.fee p :=
  hs.fastHom_of hd _ (fun k _ _ => d.avg k) (fun k _ _ => d.anti k)
    fun _ _ h _ _ hx => (d.mix.mul h hx).mono (add_comm ..).le

end Brief

/-- The velocity part of the Lag operator through a slot frame. -/
def sail (F : DifferentialLayer.Defo w.Sym) (a : DifferentialLayer.Vec w.Sym) :=
  DifferentialLayer.gram F *ᵥ a + DifferentialLayer.beta F *ᵥ (A.prim ∘ a)

theorem sail_sub (F : DifferentialLayer.Defo w.Sym) (a b) :
    sail F (a - b) = sail F a - sail F b := by
  have e : A.prim ∘ (a - b) = A.prim ∘ a - A.prim ∘ b := funext fun _ => map_sub ..
  simp [sail, e, Matrix.mulVec_sub]; abel

namespace Score
variable (s : Score w J) (i : Fin (J + 1))

def rapidDiv (a : DifferentialLayer.Vec w.Sym) := ∑ j, s.fast i j (a j)

theorem rapidDiv_sub (a b) :
    s.rapidDiv i (a - b) = s.rapidDiv i a - s.rapidDiv i b := by
  simp [rapidDiv, Finset.sum_sub_distrib]

theorem OK.avg_div {s : Score w J} (hs : s.OK) (a) :
    (s.cell i).avg (s.rapidDiv i a) = 0 := by
  rw [rapidDiv, map_sum]
  exact Finset.sum_eq_zero fun j _ => (hs.laws i).avg_b ..

end Score

namespace Brief
variable (d : Brief w) {r p : ℝ}

theorem payload {F : DifferentialLayer.Defo w.Sym} (hf : (Gauge.norm _).defo.B F p)
    {a} (ha : d.fee.vec.B a r) : d.fee.vec.B (sail F a) (p + p + r) := by
  have ft := hf.1.transpose
  have m : Gauge.Product (Gauge.norm w.Sym) (Gauge.norm _) (Gauge.norm _) :=
    ⟨fun _ _ _ _ h => (Score.ring_norm w).mul h⟩
  exact (d.mix.mulVec (m.mmul ft hf.1) ha).add
    (d.mix.mulVec ((m.mmul ft hf.2).sub (m.mmul hf.2.transpose hf.1)) (fun j => d.prim (ha j)))

/-- Lift the rapid divergence with no mean and local fee. -/
theorem lift {s : Score w J} (hs : s.OK) {i} (hd : s.Dual i p)
    {a} (ha : d.fee.B (s.rapidDiv i a) r) :
    ∃ v, d.fee.vec.B v (r + p) ∧ (∀ j, (s.cell i).avg (v j) = 0) ∧
      s.rapidDiv i v = s.rapidDiv i a := by
  obtain ⟨R, h, q, _, hR⟩ := d.fastHom hs hd
  refine ⟨fun j => R j (s.rapidDiv i a), fun j => h j ha, fun j => q j _, (hR _).trans ?_⟩
  rw [Cell.osc, hs.avg_div, sub_zero]

end Brief

end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
