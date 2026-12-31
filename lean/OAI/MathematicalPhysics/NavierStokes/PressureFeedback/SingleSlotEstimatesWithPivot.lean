module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure
import OAI.Analysis.AsymptoticField.GaugeSpace.GradedEstimates
import OAI.Analysis.AsymptoticField.GaugeSpace.DifferentialLayer.LayerNaturality
import OAI.Analysis.AsymptoticField.GaugeSpace.LayerEstimates
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Single-slot estimates with pivot

Wrap the cell tools and locality lemmas for use in the solver.
See `Bench` (chair in a suitable slot) and `Bench.ready` (a
simple sufficient condition for pricing a frozen seat).

The cancelation in the solver iteration comes from using the cash
`due`, whose linearization in the knob at the chair center vanishes.
Compare `Bench.deviation` and `Bench.due_deviation`.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

variable {J : ℕ} {A : Type}

open Analysis.AsymptoticField

namespace DifferentialLayer.Cell.Inv

open NonlinearStack
variable [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
         {c : DifferentialLayer.Cell A} {P : A → Prop} {x y : LayerSplice.Knob A} (h : c.Inv P)
include h

theorem zeroK : KPred P 0 := ⟨h.zeroV, h.zeroS⟩

theorem addK (hx : KPred P x) (hy : KPred P y) : KPred P (x + y) :=
  ⟨h.addV hx.1 hy.1, h.addS hx.2 hy.2⟩

theorem subK (hx : KPred P x) (hy : KPred P y) : KPred P (x - y) :=
  ⟨h.subV hx.1 hy.1, h.subS hx.2 hy.2⟩

end DifferentialLayer.Cell.Inv

namespace NonlinearStack

open DifferentialLayer
open scoped Matrix

namespace Seat

variable [CommRing A] (u : Seat A) (c : DifferentialLayer.Cell A)

def base : LayerSplice.Inputs A := (u.F, 0, u.knob)

variable [Algebra ℚ A]

def eval : LayerSplice.Inputs A → LayerSplice.Outputs A := LayerSplice.lin c u.F u.X.1

def emit (S : DifferentialLayer.Mat3 A) : DifferentialLayer.State A := -(u.eval c (0, S, 0)).2.2

theorem shift_eq (S) : u.shift c S = u.back (u.emit c S) := rfl

theorem eval_add (x y) : u.eval c (x + y) = u.eval c x + u.eval c y := LayerSplice.lin_add ..

theorem eval_zero : u.eval c 0 = 0 := by simpa using u.eval_add c 0 0

theorem eval_sub (x y) : u.eval c (x - y) = u.eval c x - u.eval c y := by
  rw [eq_sub_iff_add_eq, ← u.eval_add, sub_add_cancel]

theorem pivot_sub (k l) : u.pivot c (k - l) = u.pivot c k - u.pivot c l := by
  have e := u.eval_sub c (0, 0, k) (0, 0, l)
  simp only [Prod.mk_sub_mk, sub_self] at e
  exact congrArg (fun x => x.2.2) e

theorem emit_zero : u.emit c 0 = 0 := by
  change -(u.eval c 0).2.2 = 0
  rw [u.eval_zero, Prod.snd_zero, Prod.snd_zero, neg_zero]

def due [TopologicalSpace A] (seed : LayerSplice.Knob A)
    (x : LayerSplice.Inputs A) : DifferentialLayer.State A :=
  u.pivot c (x.2.2 - seed) - (LayerSplice.result c x).2.2

open Matrix

omit [Algebra ℚ A] in
theorem sigma_symm : (u.sigma c)ᵀ = u.sigma c := by
  rw [sigma, Cell.fStress, ← transpose_map, zero_add, transpose_vecMulVec]

theorem send_symm {S : DifferentialLayer.Mat3 A} (h : Sᵀ = S) : (u.send c S)ᵀ = u.send c S := by
  rw [send, Cell.linStress, ← transpose_map,
    transpose_add, h, DifferentialLayer.odot, transpose_add,
    transpose_vecMulVec, transpose_vecMulVec, add_comm (vecMulVec _ _)]

theorem stress_symm [TopologicalSpace A] {S : DifferentialLayer.Mat3 A} (h : Sᵀ = S) (F v) :
    (c.stress F S v)ᵀ = c.stress F S v := by
  rw [Cell.stress, ← transpose_map, transpose_add, h, transpose_vecMulVec]

end Seat

variable [Scale] [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A] [NormedAlgebra 𝓡 A]

/-- A chair in the stack.

Separate the assumptions on cheap transmission, since they may
or may not be priced according to the per-slot cost.
-/
structure Bench (w : DifferentialLayer.Stack A J) (s : LayerSplice.Stock A) (i : Slot J) (u : Seat A)
    (p g : ℝ) : Prop extends w.Structure, u.Pivot s (w.cell i) (w.compactAt i.succ) p where
  stock : (Stock.OK s)
  cell : CellLaw s (w.cell i) p g
  large : tax p < g
  F_local : DifferentialLayer.DPred (w.pref i.succ) u.F
  knob_local : KPred (w.compactAt i.succ) u.knob
  F_fee : s.F.B u.F p
  knob_fee : s.knob.B u.knob p
  frozen_eq : (w.cell i).fRes u.F 0 u.m u.X = 0

variable {w : DifferentialLayer.Stack A J} {s : LayerSplice.Stock A} {t : Terms J}
         {k : Node J} {i : Slot J} {b : Batch A J}

theorem Setup.bench (h : Setup w s t) (r : Ready w s t b k) (e : i.succ ≤ k) :
    Bench w s i (b.seat i) (t.p i) (t.a i.castSucc) where
  toStructure := h.toStructure
  toPivot := (r.seat i e).toPivot
  stock := h.stock
  cell := h.cell i
  large := h.terms.tax_lt_a i
  F_local := DPred.mono (r.F_loc _ (Fin.castSucc_lt_succ.le.trans e))
    (fun _ => Stack.Structure.pref_succ h.toStructure i)
  knob_local := (r.seat i e).knob_loc
  F_fee := (r.seat i e).F_bound
  knob_fee := (r.seat i e).knob_bound
  frozen_eq := (r.seat i e).fRes

namespace Bench

variable {u : Seat A} {p g : ℝ} (h : Bench w s i u p g)
include h

local notation "c" => w.cell i
local notation "P" => w.compactAt i.succ

theorem base : s.ins.B u.base p := ⟨h.F_fee, s.S.zero, h.knob_fee⟩

theorem prices : 0 ≤ p ∧ p ≤ tax p ∧ tax p < g :=
  ⟨h.cell.nn, le_mul_of_one_le_left h.cell.nn (by norm_num), h.large⟩

theorem cp : (Stack.physical w).Inv P := Stack.Structure.compact_inv h.toStructure _

private theorem shorten {S} (hp : DifferentialLayer.MPred (w.pref i.succ) S)
    (hc : DifferentialLayer.MPred w.core S) (hs : DifferentialLayer.MPred (w.cell i).slow S) :
    DifferentialLayer.MPred (w.compactAt i.castSucc) S :=
  fun a b => ⟨(h.shorter ..).mpr ⟨hp a b, hs a b⟩, hc a b⟩

theorem sigma_loc : DifferentialLayer.MPred (w.compactAt i.castSucc) (u.sigma c) := by
  have pv : DifferentialLayer.VPred P u.X.1 := h.knob_local.2.1
  have l := h.pref i
  have r := h.core i
  have v : DifferentialLayer.VPred w.core
    ((w.cell i).fSlip u.F u.X.1) := r.mulVec_left _ (VPred.core pv)
  exact h.shorten (l.fStress h.F_local l.zeroM (VPred.pref pv))
    (r.avgM (r.addM r.zeroM (r.vecMulVec v v)))
    (fun _ _ => (h.laws i).slow_avg _)

theorem back_sub {x y a b} (px : DifferentialLayer.SPred P x) (py : DifferentialLayer.SPred P y)
    (hx : (s.res c).B x a) (hy : (s.res c).B y b) :
    u.back (x - y) = u.back x - u.back y := by
  have sx := hx.mono (le_max_left _ b)
  have sy := hy.mono (le_max_right a _)
  rw [eq_sub_iff_add_eq, ← h.add (h.cp.subS px py) py (sx.sub sy) sy, sub_add_cancel]

local notation "L" => u.eval (w.cell i)

variable {x y : LayerSplice.Inputs A} {e d : ℝ} {S T : DifferentialLayer.Mat3 A}

private theorem eval_loc {S k} (ps : DifferentialLayer.MPred P S) (pk : KPred P k) :
    DifferentialLayer.MPred (w.compactAt i.castSucc)
      (L (0, S, k)).2.1 ∧ DifferentialLayer.SPred P (L (0, S, k)).2.2 := by
  have l := h.pref i
  have v := (SPred.pref h.knob_local.2).1
  -- Support: relate to evaluation at zero via the core ideal.
  have a := h.core i
  have z := a.rel
  let R x y := w.core (x - y)
  have rx x : R x x := by simpa only [R, sub_self] using a.zero
  have rz {x} (hx : P x) : R x 0 := by simpa only [R, sub_zero] using hx.2
  have ff : DifferentialLayer.DRel R u.F u.F := ⟨fun _ _ => rx _, fun _ _ => rx _⟩
  have vv : DifferentialLayer.VRel R u.X.1 u.X.1 := fun _ => rx _
  have ss : DifferentialLayer.MRel R S 0 := fun _ _ => rz (ps ..)
  have mm : DifferentialLayer.VRel R k.1 0 := fun _ => rz (pk.1 _)
  have xx : DifferentialLayer.SRel R k.2 0 := ⟨fun _ => rz (pk.2.1 _), rz pk.2.2⟩
  have es : DifferentialLayer.MPred w.core ((L (0, S, k)).2.1 - (L 0).2.1) :=
    z.linStress ff vv z.zeroD ss xx.1
  have er : DifferentialLayer.SPred w.core ((L (0, S, k)).2.2 - (L 0).2.2) :=
    z.lin ff vv z.zeroD ss mm xx
  rw [u.eval_zero, Prod.snd_zero, Prod.fst_zero, sub_zero] at es
  rw [u.eval_zero, Prod.snd_zero, Prod.snd_zero, sub_zero] at er
  exact ⟨h.shorten (l.linStress h.F_local v l.zeroD (MPred.pref ps) (SPred.pref pk.2).1) es
      (fun _ _ => (h.laws i).slow_avg _),
    SPred.compact (l.lin h.F_local v l.zeroD (MPred.pref ps) (VPred.pref pk.1) (SPred.pref pk.2)) er⟩

theorem pivot_loc {k} (pk : KPred P k) : DifferentialLayer.SPred P (u.pivot c k) :=
  (h.eval_loc h.cp.zeroM pk).2

theorem emit_loc (ps : DifferentialLayer.MPred P S) : DifferentialLayer.SPred P (u.emit c S) :=
  h.cp.negS (h.eval_loc ps (Cell.Inv.zeroK h.cp)).2

variable [CompleteSpace A]

/-- Actual outputs have the required locality, including the passed-back
stress having no dependence on the cell angle. -/
theorem result_loc {x} (px : s.ins.B x p) (pf : DifferentialLayer.DPred (w.pref i.succ) x.1)
    (ps : DifferentialLayer.MPred P x.2.1) (pk : KPred P x.2.2) :
    DifferentialLayer.DPred (w.pref i.succ) (LayerSplice.result c x).1 ∧
    DifferentialLayer.MPred (w.compactAt i.castSucc) (LayerSplice.result c x).2.1 ∧
    DifferentialLayer.SPred P (LayerSplice.result c x).2.2 := by
  have ee := h.cell.bill h.stock h.large
  have bill : s.v.B x.2.2.2.1 p := px.2.2.2.1
  have e := h.laws i
  have m := ee.converges bill
  have l := h.pref i
  have r := h.core i
  refine ⟨l.child e m pf (VPred.pref pk.2.1), ?_, ?_⟩
  · exact h.shorten (l.stress e m pf (MPred.pref ps) (VPred.pref pk.2.1))
      (r.stress_core _ (MPred.core ps) (VPred.core pk.2.1)) (fun _ _ => ee.push_slow bill)
  · exact SPred.compact (l.res e m pf (MPred.pref ps) (VPred.pref pk.1) (SPred.pref pk.2))
      (r.res_core _ (MPred.core ps) (VPred.core pk.1) (SPred.core pk.2))

variable [CellTheory]

theorem est : CellEst s c p g := CellTheory.est h.stock h.cell h.large

theorem eval_smul (a : 𝓡) (x) : L (a • x) = a • L x := h.est.lin_smul ..

theorem eval_cost (hx : s.ins.B x d) : (s.outs c).B (L x) (d + tax p) :=
  h.est.lin_cost h.F_fee h.knob_fee.2.1 hx

theorem pivot_cost {k} (hk : s.knob.B k d) : (s.res c).B (u.pivot c k) (d + tax p) :=
  (h.eval_cost (x := (0, 0, k)) ⟨s.F.zero, s.S.zero, hk⟩).2.2

theorem emit_cost (hs : s.S.B S d) : (s.res c).B (u.emit c S) (d + tax p) :=
  (h.eval_cost (x := (0, S, 0)) ⟨s.F.zero, hs, s.knob.zero⟩).2.2.neg

theorem shift_cost (ps : DifferentialLayer.MPred P S) (hs : s.S.B S d) :
    s.knob.B (u.shift c S) (d + tax p + p) :=
  h.cost (h.emit_loc ps) (h.emit_cost hs)

theorem shift_loc (ps : DifferentialLayer.MPred P S) (hs : s.S.B S d) :
    KPred P (u.shift c S) :=
  h.localize (h.emit_loc ps) (h.emit_cost hs)

theorem send_loc (ps : DifferentialLayer.MPred P S) (hs : s.S.B S d) :
    DifferentialLayer.MPred (w.compactAt i.castSucc) (u.send c S) :=
  (h.eval_loc ps (h.shift_loc ps hs)).1

theorem send_sub (ps : DifferentialLayer.MPred P S)
    (pt : DifferentialLayer.MPred P T) (hs : s.S.B S d) (ht : s.S.B T e) :
    u.send c (S - T) = u.send c S - u.send c T := by
  have e : u.emit c (S - T) = u.emit c S - u.emit c T := by
    unfold Seat.emit
    have k := u.eval_sub c (0, S, 0) (0, T, 0)
    simp only [Prod.mk_sub_mk, sub_self] at k
    simp only [k, Prod.snd_sub, neg_sub, neg_sub_neg]
  have j : u.shift c (S - T) = u.shift c S - u.shift c T := by
    rw [Seat.shift_eq, e]
    exact h.back_sub (h.emit_loc ps) (h.emit_loc pt) (h.emit_cost hs) (h.emit_cost ht)
  have k := u.eval_sub c (0, S, u.shift c S) (0, T, u.shift c T)
  simp only [Prod.mk_sub_mk, sub_self, ← j] at k
  exact congrArg (fun x => x.2.1) k

theorem send_smul (a : 𝓡) (ps : DifferentialLayer.MPred P S) (hs : s.S.B S d) :
    u.send c (a • S) = a • u.send c S := by
  have e : u.emit c (a • S) = a • u.emit c S := by
    unfold Seat.emit
    have k := h.eval_smul a (0, S, 0)
    simp only [Prod.smul_mk, smul_zero] at k
    simp only [k, Prod.smul_snd, smul_neg]
  have j : u.shift c (a • S) = a • u.shift c S := by
    rw [Seat.shift_eq, e]
    exact h.smul a (h.emit_loc ps) (h.emit_cost hs)
  have k := h.eval_smul a (0, S, u.shift c S)
  simp only [Prod.smul_mk, smul_zero, ← j] at k
  exact congrArg (fun x => x.2.1) k

/-- Simple criterion, useful if all prices are uniform. -/
theorem ready {q} (hq : 4 * tax p ≤ q) : u.Ready s c P p q where
  toPivot := h.toPivot
  fRes := h.frozen_eq
  knob_loc := h.knob_local
  knob_bound := h.knob_fee
  F_bound := h.F_fee
  sigma_bound := by
    have k := (h.est.result_bound h.base).sub
      ((h.est.freeze h.base).mono (by tiny_linarith [h.prices]))
    rw [sub_sub_cancel] at k
    exact (k.mono (s := q) (by tiny_linarith [h.prices])).2.1
  send_cost S r ps hs := by
    have k := h.eval_cost (x := (0, S, u.shift c S))
      ⟨s.F.zero, hs.mono (by tiny_linarith [h.prices]), h.shift_cost ps hs⟩
    exact (k.mono (s := r + q) (by tiny_linarith [h.prices])).2.1

variable {k : ℝ} {z : LayerSplice.Inputs A}

/-- Compare output change to any linearized trial.
The error is priced by two ingredients: smallness times data change
(`d-k`), and mismatch of the trial data from the actual data change. -/
theorem deviation (k0 : 0 ≤ k) (kg : k ≤ g) (hx : s.ins.B (x - u.base) (-k))
    (hy : s.ins.B (y - u.base) (-k))
    (hd : s.ins.B (x - y) d) (hz : s.ins.B (x - y - z) e) (he : d - k ≤ e) :
    (s.outs c).B (LayerSplice.result c x - LayerSplice.result c y - L z) (e + tax p) := by
  have m : (s.outs c).B (LayerSplice.result c x - LayerSplice.result c y - L (x - y)) (e + tax p) :=
    (h.est.strict h.base k0 kg hx hy hd).mono (by tiny_linarith)
  have n := h.eval_cost hz
  rw [u.eval_sub c] at n
  exact m.trans n

theorem change (k0 : 0 ≤ k) (kg : k ≤ g) (hx : s.ins.B (x - u.base) (-k))
    (hy : s.ins.B (y - u.base) (-k)) (hd : s.ins.B (x - y) d) :
    (s.outs c).B (LayerSplice.result c x - LayerSplice.result c y) (d + tax p) := by
  have m := h.deviation k0 kg hx hy hd (z := 0) (e := d) (by rwa [sub_zero]) (by tiny_linarith)
  rwa [u.eval_zero, sub_zero] at m

theorem from_frozen (k0 : 0 ≤ k) (kg : k ≤ g) (hx : s.ins.B (x - u.base) (-k)) :
    (s.outs c).B (LayerSplice.result c x - LayerSplice.frozen c u.base) (-k + tax p) :=
  (h.change k0 kg hx s.ins.refl hx).trans
    ((h.est.freeze h.base).mono (by tiny_linarith))

theorem due_deviation (seed : LayerSplice.Knob A) (k0 : 0 ≤ k) (kg : k ≤ g)
    (hx : s.ins.B (x - u.base) (-k)) (hy : s.ins.B (y - u.base) (-k))
    (hd : s.ins.B (x - y) d)
    (hf : s.F.B (x.1 - y.1) e) (hs : s.S.B (x.2.1 - y.2.1 - S) e) (he : d - k ≤ e) :
    (s.res c).B (u.due c seed x - u.due c seed y - u.emit c S) (e + tax p) := by
  let dr := x.2.2 - y.2.2
  have j : (L (0, S, dr)).2.2 = u.pivot c dr - u.emit c S := by
    rw [Seat.emit, sub_neg_eq_add]
    have a : L ((0, 0, dr) + (0, S, 0)) = L (0, 0, dr) + L (0, S, 0) := u.eval_add ..
    simp only [Prod.mk_add_mk, zero_add, add_zero] at a
    rw [a]
    rfl
  unfold Seat.due
  rw [sub_sub_sub_comm, ← u.pivot_sub, sub_sub_sub_cancel_right, sub_right_comm,
    ← j]
  apply Gauge.B.symm
  exact (h.deviation k0 kg hx hy hd (z := (0, S, dr))
    ⟨(show s.F.B (x.1 - y.1 - 0) e by rwa [sub_zero]), hs, s.knob.refl⟩ he).2.2

theorem due_change (seed : LayerSplice.Knob A) (k0 : 0 ≤ k) (kg : k ≤ g)
    (hx : s.ins.B (x - u.base) (-k)) (hy : s.ins.B (y - u.base) (-k))
    (hd : s.ins.B (x - y) d)
    (hf : s.F.B (x.1 - y.1) e) (hs : s.S.B (x.2.1 - y.2.1) e) (he : d - k ≤ e) :
    (s.res c).B (u.due c seed x - u.due c seed y) (e + tax p) := by
  have m := h.due_deviation seed k0 kg hx hy hd hf (S := 0) (by rwa [sub_zero]) he
  rwa [u.emit_zero, sub_zero] at m

/-- Absolute cost of the iteration correction (before applying the inverse). -/
theorem due_fee {seed} (k0 : 0 ≤ k) (kg : k ≤ g)
    (hx : s.ins.B (x - u.base) (-k))
    (hf : s.F.B (x.1 - u.F) e) (hs : s.S.B x.2.1 e)
    (hp : (s.res c).B (u.pivot c (u.knob - seed)) (e + tax p))
    (he : -2 * k ≤ e) (ge : -g ≤ e) :
    (s.res c).B (u.due c seed x) (e + tax p) := by
  have a := h.due_change seed k0 kg hx s.ins.refl hx hf
    (show s.S.B (x.2.1 - 0) e by rwa [sub_zero]) (by tiny_linarith)
  rw [← sub_add_cancel (u.due c seed x) (u.due c seed u.base)]
  apply a.add
  have m : (s.res c).B ((LayerSplice.result c u.base).2.2 -
    (w.cell i).fRes u.F 0 u.m u.X) (e + tax p) :=
    ((h.est.freeze h.base).mono (by tiny_linarith)).2.2
  rw [h.frozen_eq, sub_zero] at m
  exact hp.sub m

/-- Transmit the leading stress difference between two solutions.
The local slot equations on the knobs are here written in iteration
form, `knob - seed = back due`.

If the incoming deformation difference has price e (up to other
tiny errors, also priced by e), the transmission approximation has
error at most e plus a few local fees.
-/
theorem transmit {seed : LayerSplice.Knob A} (k0 : 0 ≤ k) (kg : k ≤ g)
    (hx : s.ins.B (x - u.base) (-k)) (hy : s.ins.B (y - u.base) (-k))
    (nx : x.2.2 - seed = u.back (u.due c seed x))
    (ny : y.2.2 - seed = u.back (u.due c seed y))
    (px : DifferentialLayer.SPred P (u.due c seed x))
      (py : DifferentialLayer.SPred P (u.due c seed y))
    {r : ℝ} (sx : (s.res c).B (u.due c seed x) r) (sy : (s.res c).B (u.due c seed y) r)
    (hd : s.ins.B (x - y) d) (ps : DifferentialLayer.MPred P (x.2.1 - y.2.1))
    (hf : s.F.B (x.1 - y.1) e) (he : d - k ≤ e) :
    s.knob.B (x.2.2 - y.2.2 - u.shift c (x.2.1 - y.2.1)) (e + tax p + p) ∧
    s.S.B ((LayerSplice.result c x).2.1 - (LayerSplice.result c y).2.1 - u.send c (x.2.1 - y.2.1))
      (e + tax p + p + tax p) := by
  let S := x.2.1 - y.2.1
  have f' := h.due_deviation seed k0 kg hx hy hd hf (S := S) s.S.refl he
  have loc := h.cp.subS px py
  have ev := h.emit_loc ps
  have a := h.cost (h.cp.subS loc ev) f'
  rw [h.back_sub loc ev (sx.sub sy) (h.emit_cost hd.2.1),
    h.back_sub px py sx sy, ← nx, ← ny, sub_sub_sub_cancel_right] at a
  refine ⟨a, ?_⟩
  have hF : s.F.B (x.1 - y.1 - 0) (e + tax p + p) := by
    rw [sub_zero]
    exact hf.mono (by tiny_linarith [h.prices])
  exact (h.deviation k0 kg hx hy hd (e := e + tax p + p) (z := (0, S, u.shift c S))
    ⟨hF, s.S.refl, a⟩ (by tiny_linarith [h.prices])).2.1

/-- Last active slot, or any slot whose input stress is as cheap as
the deformation error. Upgrade accuracy to the seeding radius a.
If moreover seeding along a frozen mode, the knob correction gets
the square of that radius (up to the wavelength gap, g). -/
theorem terminal {a} {seed : LayerSplice.Knob A} (hp : 0 < p) (ks : 20 * tax p ≤ k)
    (ka : k ≤ a) (ag : a ≤ g)
    (hx : s.ins.B (x - u.base) (-k))
    (nx : x.2.2 - seed = u.back (u.due c seed x))
    (px : DifferentialLayer.SPred P (u.due c seed x))
    (hb : s.knob.B (seed - u.knob) (-a))
    (hf : s.F.B (x.1 - u.F) (-g))
    (hs : s.S.B x.2.1 (-g)) :
    s.S.B ((LayerSplice.result c x).2.1 - u.sigma c) (4 * tax p - a) ∧
    (u.pivot c (seed - u.knob) = 0 →
      s.knob.B (x.2.2 - seed) (10 * tax p - min (2 * a) g)) := by
  have pp := h.prices
  have upgrade : s.ins.B (x - u.base) (-(a - 3 * tax p)) := by
    refine hx.improve hp ?_
    intro r ar rk hu
    have f := h.due_fee (k := -r) (e := r - 3 * tax p) (by tiny_linarith) (by tiny_linarith)
      (hu.mono (by tiny_linarith)) (hf.mono (by tiny_linarith)) (hs.mono (by tiny_linarith))
      ((h.pivot_cost hb.symm).mono (by tiny_linarith)) (by tiny_linarith) (by tiny_linarith)
    have n := h.cost px f
    rw [← nx] at n
    refine s.ins.mono ?_ (le_max_right ..)
    have v : s.S.B (x.2.1 - 0) (r - p) := by rw [sub_zero]; exact hs.mono (by tiny_linarith)
    exact ⟨hf.mono (by tiny_linarith), v,
      (n.mono (by tiny_linarith)).trans (hb.mono (by tiny_linarith))⟩
  have aa : 0 ≤ a - 3 * tax p := by tiny_linarith
  have bb : a - 3 * tax p ≤ g := by tiny_linarith
  constructor
  · exact ((h.from_frozen aa bb upgrade).mono (by tiny_linarith)).2.1
  intro mode
  have m : u.pivot c (u.knob - seed) = 0 := by
    rw [u.pivot_sub] at mode ⊢
    exact sub_eq_zero.mpr (sub_eq_zero.mp mode).symm
  have e : -g ≤ 6 * tax p - min (2 * a) g := by tiny_linarith [min_le_right (2 * a) g]
  rw [nx]
  have n := h.cost px (h.due_fee aa bb upgrade (hf.mono e) (hs.mono e)
    (by rw [m]; exact Gauge.zero _) (by tiny_linarith [min_le_left (2 * a) g]) e)
  exact n.mono (by tiny_linarith)

end Bench
end NonlinearStack
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
