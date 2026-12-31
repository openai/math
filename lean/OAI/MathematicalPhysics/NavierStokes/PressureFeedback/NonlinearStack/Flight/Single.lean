module

import OAI.Tactic.TinyLinarith.SmallLinearGoals

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProbeSplittingAtPivot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Flight
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Fare

/-!
# Ordinary velocity test via Lag equations

At a slot of a ready flight. Reduces the RF ordinary velocity
test to a pure, mean-zero solenoidal velocity estimate on the
Lag operator, the covector equation taken modulo the slot mean.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Set
open scoped FastCol Matrix Matrix.Norms.Elementwise
set_option autoImplicit false

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}

namespace Flight
open Real (exp)
variable [p : Params]
variable (s : Score w J) (b : Flight w J)

/-- Through the entire deadline, flat price. -/
def Throughout (x : AsymptoticVector3) (t : 𝓡) (a : DifferentialLayer.Vec w.Sym) (M : ℝ) : Prop :=
  ∀ u ∈ Icc w.start t, ∀ θ, ‖A.vec (w.here (u, x, θ)) a‖ ≤ M

/-- Stability requirement on the oscillatory Lag equation, through
each initial stretch. The frame in the momentum is the child frame.
We impose probe independence in this test if at the probe slot. -/
def PureTest (probe : I) (i : Slot J) (x : AsymptoticVector3) (stop : 𝓡) : Prop :=
  ∀ a r φ,
    (∀ j, (s.cell i).avg (a j) = 0) →
    s.rapidDiv i a = 0 →
    (s.cell i).Slow (sail (b.F i.succ) a - DifferentialLayer.grad (s.fast i) φ - r) →
    (s.slot probe = i → DifferentialLayer.SPred (A.Indep probe) (a, φ)) →
    ∀ t ∈ Icc w.start stop, ∀ M : ℝ, 0 < M →
      Throughout x t r M →
        Throughout x t a (exp (p.B 812.88) * M)

variable {s b} {probe : I} {i : Slot J}

local notation "c" => s.cell i
local notation "P" => b.F i.castSucc
local notation "C" => b.F i.succ
local notation "g" => Gauge.norm w.Sym

theorem Ready.bill [Separated p] (h : b.Ready s probe) {k : Gauge w.Sym}
    (mix : Gauge.Product g k k)
    (prim : ∀ {x a}, k.B x a → k.B (A.prim x) a) :
    (Cell.LagFee (c)) P (b.v i) g k centerFee :=
  have m := (h.solo.ok.cellGood (h.solo.cost i)).mono (show _ ≤ centerFee by separate)
  ⟨m.nn, m.product, m.one.mono m.nn, m.stable, mix,
    fun _ _ hx => (prim hx).mono (le_add_of_nonneg_right m.nn), m.bound_prim,
    m.bound_avg, m.bound_b, h.center.F_le _, (h.center.X_le i).1⟩

section
omit p
theorem div_prim (hs : s.OK) (a) :
    s.rapidDiv i ((c).h a) = A.prim (s.rapidDiv i a) := by
  rw [Score.rapidDiv, Score.rapidDiv, map_sum]
  exact Finset.sum_congr rfl fun j _ => ((hs.laws i).prim_b j _).symm

private theorem parts (hs : s.OK) (a u j) :
    (c).avg ((DifferentialLayer.jacobian (c).b u *ᵥ a) j) =
      -(c).avg (u j * s.rapidDiv i a) := by
  rw [Score.rapidDiv, Matrix.mulVec, dotProduct,
    Finset.mul_sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [eq_neg_iff_add_eq_zero, DifferentialLayer.jacobian_apply, ← map_add]
    change (c).avg ((c).b k _ * _ + _ * (c).b k _) = 0
    rw [← DifferentialLayer.der_mul, (hs.laws i).avg_b]

/-- Mean of Lag velocity by parts. -/
private theorem low (hs : s.OK) (F v Y j) :
    (c).avg (Y.1 j) =
      (c).avg ((Cell.fromLag (c) F v Y).1 j) +
        (c).avg (A.prim (v j) * s.rapidDiv i Y.1) +
        (c).avg (v j * A.prim (s.rapidDiv i Y.1)) := by
  have e : (c).frozen.km v = 1 + DifferentialLayer.jacobian (c).b ((c).h v) := rfl
  simp only [Cell.fromLag, e, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, map_add, parts hs, div_prim hs]
  rw [show (c).h v j = A.prim (v j) from rfl]
  abel

/-- Recover the three pivot equations. -/
private theorem recover (hs : s.OK) {F v} (h : (Cell.LagId (c)) F v)
    {Y R} (e : (c).pivot F v (Cell.fromLag (c) F v Y) = R) :
    (∀ j, (c).avg ((Cell.fromLag (c) F v Y).1 j) = (c).avg (R.1 j)) ∧
    s.rapidDiv i Y.1 = (c).osc R.2 ∧
    (c).Slow (sail ((c).fChild F v) Y.1 - DifferentialLayer.grad (s.fast i) Y.2 - R.1) := by
  let a := (Cell.fromLag (c) F v Y).1
  let l := (Cell.lagOp (c) F v Y).1
  have d : (Cell.lagOp (c) F v Y).2 = s.rapidDiv i Y.1 := by
    simp [Cell.lagOp, DifferentialLayer.lagZ, Matrix.trace,
      DifferentialLayer.jacobian_apply, Score.rapidDiv]
    rfl
  rw [Cell.pivot, h.lin, sub_zero, d,
    Cell.osc, hs.avg_div, sub_zero] at e
  subst R
  have q := hs.laws i
  refine ⟨fun j => ?_, ?_, fun j => ?_⟩
  · simp only [Pi.add_apply, Function.comp_apply, map_add, q.avg_avg, q.avg_osc, add_zero]
  · dsimp only
    rw [Cell.osc, map_add, hs.avg_div, q.avg_avg, zero_add, add_sub_cancel_right]
  · change (c).slow (l j - ((c).avg (a j) + (c).osc (l j)))
    simp [Cell.slow, map_sub, map_add, q.avg_avg, q.avg_osc]
    rw [Cell.osc]
    abel

private theorem lift (hs : s.OK) (d : Brief w) {a} {r n : ℝ}
    (hd : s.Dual i n) (ha : s.slot probe = i → DifferentialLayer.VPred (A.Indep probe) a)
    (hp : d.fee.B (s.rapidDiv i a) r) :
    ∃ v, d.fee.vec.B v (r + n) ∧ (∀ j, (c).avg (v j) = 0) ∧
      s.rapidDiv i v = s.rapidDiv i a ∧
      (s.slot probe = i → DifferentialLayer.VPred (A.Indep probe) v) := by
  obtain ⟨v, hv, hz, he⟩ := d.lift hs hd hp
  by_cases e : s.slot probe = i
  · refine ⟨A.avg probe ∘ v, fun j => d.avg probe (hv j),
      fun j => (Score.kill_avg' e _).trans (hz j), ?_, fun _ _ => A.indep_avg ..⟩
    have avgDiv (u) : s.rapidDiv i (A.avg probe ∘ u) = A.avg probe (s.rapidDiv i u) := by
      rw [Score.rapidDiv, Score.rapidDiv, map_sum]
      exact Finset.sum_congr rfl fun j _ => (hs.curved_fast i j).avg probe _
    rw [avgDiv, he, ← avgDiv, show A.avg probe ∘ a = a from funext (ha e)]
  · exact ⟨v, hv, hz, he, fun hi => (e hi).elim⟩

end

omit p in
theorem throughout_fee (d : Brief w) (h : ∀ t, d.pay t = 0) (a r) :
    Throughout d.x d.stop a (exp r) ↔ d.fee.vec.B a r := by
  simp only [d.vector, h, add_zero]
  rfl

section
variable [Separated p]

/-- The estimate in a through-deadline fee gauge. -/
private theorem estimate (witness : b.Ready s probe)
    (h : (Cell.LagId (c)) P (b.v i))
    {Y R} (e : (c).pivot P (b.v i) (Cell.fromLag (c) P (b.v i) Y) = R)
    (hq : s.slot probe = i → DifferentialLayer.SPred (A.Indep probe) Y)
    (d : Brief w) (zero : ∀ t, d.pay t = 0)
    {stop} (ht : d.stop ∈ Icc w.start stop)
    (test : b.PureTest s probe i d.x stop)
    {r} (hr : d.fee.state.B R r) :
    d.fee.vec.B (Cell.fromLag (c) P (b.v i) Y).1 (p.B 812.9 + r) := by
  have hs := witness.solo
  have hb := witness.center
  have hd := hs.dual i
  obtain ⟨ha, hdiv, hm⟩ := recover hs.ok h e
  rw [hb.child] at hm
  have hp : d.fee.B (s.rapidDiv i Y.1) r := by
    rw [hdiv]
    exact hr.2.sub (d.slotAvg _ _ hr.2)
  obtain ⟨v, hv, hz, he, hvq⟩ :=
    lift hs.ok d hd (probe := probe) (fun hi => (hq hi).1) hp

  -- Mean velocity by parts
  let n := (c).avg ∘ Y.1
  have nn : 0 ≤ centerFee := by separate
  have l := witness.bill (i := i) d.mix d.prim
  have hn : d.fee.vec.B n (centerFee + r) := by
    intro j
    unfold n
    have vp : (g).B (A.prim (b.v i j)) centerFee := (A.norm_prim _).trans (l.feeV j)
    rw [Function.comp_apply, low hs.ok P (b.v i), ha]
    exact ((d.slotAvg _ _ ((hr.1 j).mono (le_add_of_nonneg_left nn))).add
      (d.slotAvg _ _ (d.mix.mul vp hp))).add
        (d.slotAvg _ _ (d.mix.mul (l.feeV j) (d.prim hp)))

  -- Subtract divergence lift and mean. Apply pure test.
  let u := n + v
  have hu := hn.add (hv.mono ((add_comm ..).le.trans
    (add_le_add_left (by separate) _)))
  let z := R.1 - sail C u
  have cost := d.payload (hb.F_le i.succ) hu
  let r' := centerFee + centerFee + (centerFee + r)
  have cz : d.fee.vec.B z r' :=
    (hr.1.mono (by unfold r'; tiny_linarith only [nn])).sub cost
  have pure : d.fee.vec.B (Y.1 - u) (p.B 812.88 + r') := by
    rw [← throughout_fee d zero, Real.exp_add]
    refine test _ z Y.2 ?_ ?_ ?_ ?_ _ ht _ (Real.exp_pos _) ((throughout_fee d zero ..).mpr cz)
    · simp [u, n, hz, (hs.ok.laws i).avg_avg]
    · have eq : s.rapidDiv i u = s.rapidDiv i v := by
        exact Finset.sum_congr rfl fun j _ => by
          rw [show u j = _ from Pi.add_apply .., map_add]
          have : s.fast i j (n j) = 0 := (hs.ok.laws i).b_avg ..
          rw [this, zero_add]
      rw [Score.rapidDiv_sub, eq, he, sub_self]
    · unfold z
      rw [sail_sub, sub_right_comm _ (sail C u), sub_sub_sub_cancel_right]
      exact hm
    · intro hi
      exact ⟨fun j => ((hq hi).1 j).sub
        ((Score.indep_avg hi _).add (hvq hi j)), (hq hi).2⟩

  have cy : d.fee.vec.B Y.1 (p.B 812.88 + r') := by
    rw [← sub_add_cancel Y.1 u]
    exact pure.add (hu.mono (by unfold r'; tiny_linarith only [nn, show 0 ≤ p.B 812.88 by separate]))
  exact (l.velocity (z := Y) cy).mono (by
    have : p.B 812.88 + 6 * centerFee ≤ p.B 812.9 := by separate
    unfold r'; tiny_linarith only [this])

end

/-- From the pure Lag test to the ordinary pivot test at a slot. -/
theorem Ready.adapter [Separated p]
    (h : b.Ready s probe)
    {x} (hx : x ∈ w.W) {stop} (ht : stop ∈ w.U)
    (test : b.PureTest s probe i x stop)
    {accept : DifferentialLayer.State w.Sym → Prop}
    (quiet : s.slot probe = i → ∀ z, accept z → DifferentialLayer.SPred (A.Indep probe) z) :
    Relay.Ordinary w x (s.cell i) (b.F i.castSucc) (b.v i)
      stop (Real.exp (p.B 812.9)) accept := by
  have hb := h.center
  have law := h.solo.ok.laws i
  have det := det_frozen law (hb.zero i)
  have lag := Cell.lag_identity (c) P (b.v i) law det
  intro Z R hz he t ht' B pos fee θ
  let d : Brief w :=
    ⟨x, t, fun _ => 0, hx, h.solo.ok.world.ord.out h.solo.ok.world.start ht ht',
     fun _ _ _ _ _ => le_rfl, h.solo.ok.world⟩
  let Y := Cell.toLag (c) P (b.v i) Z
  have back : (Cell.fromLag (c)) P (b.v i) Y = Z := lag.from_to Z
  have q (hi : s.slot probe = i) : DifferentialLayer.SPred (A.Indep probe) Y := by
    have bell : s.Bell i probe P (b.v i) :=
      ⟨h.solo.ok, hi, hb.F_quiet _, (hb.X_quiet i).1, det⟩
    rw [← Score.avgState_eq]
    unfold Y
    rw [bell.avg_toLag, Score.avgState_eq.mpr (quiet hi Z hz)]
  have fee' : d.fee.state.B R (Real.log B) := by
    refine d.state.mpr fun u hu => ?_
    rw [show d.pay u = 0 from rfl, add_zero, Real.exp_log pos]
    exact fee u hu
  have endgame := estimate h lag (by rw [back, he]) q d
    (fun _ => rfl) ht' test fee'
  rw [back, ← throughout_fee d (fun _ => rfl), Real.exp_add, Real.exp_log pos] at endgame
  exact endgame t ⟨ht'.1, le_rfl⟩ θ

end Flight

/-!
## Ordinary pivot estimate at one angle (RF)

Single-angle test via `Ready.adapter`. Flat tangential beta
is needed here through the lanes, not merely on active apertures.
-/

namespace Flight.Single
open Matrix
open Real (exp)

variable {s : Score w J} {probe : I} {i : Slot J} {k : I}
  {accept : DifferentialLayer.State w.Sym → Prop}
variable (h : Single s probe i k accept)

local notation "c" => s.cell i
local notation "k₀" => s.wave k
local notation "quiet" => (fun a => s.slot probe = i → A.Indep probe a)

include h

theorem fast {a} (ha : quiet a) (j) :
    s.fast i j a = k₀ j * w.daAngle k a := by
  rw [Score.fast_apply, Finset.sum_eq_single_of_mem k (Score.mem_angles.mpr h.slot)]
  intro l hl ne
  have e := Score.mem_angles.mp hl
  obtain rfl := (h.one l e).resolve_left ne
  rw [daAngle_indep (ha e), mul_zero]

theorem jacobian {u} (hu : DifferentialLayer.VPred quiet u) :
    DifferentialLayer.jacobian (c).b u = vecMulVec (w.daAngle k ∘ u) k₀ :=
  Matrix.ext fun j l => (h.fast (hu j) l).trans (mul_comm ..)

theorem tangent (hs : s.OK) {a}
    (ha : DifferentialLayer.VPred quiet a)
    (hm : ∀ j, (c).avg (a j) = 0)
    (hd : s.rapidDiv i a = 0) :
    k₀ ⬝ᵥ a = 0 := by
  have q : w.daAngle k (k₀ ⬝ᵥ a) = s.rapidDiv i a := by
    rw [dotProduct, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [DifferentialLayer.der_mul, daAngle_indep ((hs.label_wave k j).indep k),
        zero_mul, zero_add, h.fast (ha j)]
  have low : (c).slow (k₀ ⬝ᵥ a) := Score.slow_iff.mpr fun l hl => by
    rcases h.one l hl with rfl | rfl
    · apply Eq.symm
      rw [← sub_eq_zero, ← A.osc_eq, ← hs.world.anti_da, q, hd, map_zero]
    · exact A.indep_sum fun j _ => ((hs.label_wave k j).indep _).mul (ha j hl)
  rw [← low, dotProduct, map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Score.avg_mul (Score.slow_label (hs.label_wave k j)), hm, mul_zero]

omit h
/-- Sail increment normal on tangential velocities/displacements.
A consequence of the rank-one gradient increment. -/
private theorem normal {F G : DifferentialLayer.Defo w.Sym} {k a u v}
    (h₁ : G.1 = F.1 + vecMulVec u k)
    (h₂ : G.2 = F.2 + vecMulVec v k)
    (h₃ : k ⬝ᵥ a = 0)
    (h₄ : k ⬝ᵥ (A.prim ∘ a) = 0) :
    ∃ d : w.Sym, sail G a = sail F a + d • k := by
  refine ⟨(u ⬝ᵥ (F.1 *ᵥ a)) + (u ⬝ᵥ (F.2 *ᵥ (A.prim ∘ a))) -
    (v ⬝ᵥ (F.1 *ᵥ (A.prim ∘ a))), ?_⟩
  simp only [sail, DifferentialLayer.gram, DifferentialLayer.beta,
    h₁, h₂, transpose_add, transpose_vecMulVec,
    sub_mulVec, ← mulVec_mulVec, add_mulVec, GramTriple.outer_mulVec, h₃, h₄, zero_smul,
    add_zero, sub_smul, add_smul]
  abel

include h
private theorem increment {F v} (hf : DifferentialLayer.DPred (s.stack.pref i.castSucc) F)
    (hv : DifferentialLayer.VPred quiet v) :
    ∃ u z, ((c).fChild F v).1 = F.1 + vecMulVec u k₀ ∧
      ((c).fChild F v).2 = F.2 + vecMulVec z k₀ := by
  have hv' : DifferentialLayer.VPred quiet ((c).h v) := fun j e => (hv j e).prim
  have m : (c).frozen.km v = 1 + DifferentialLayer.jacobian (c).b ((c).h v) := rfl
  simp only [Cell.fChild, Score.parent_eq hf, m, h.jacobian hv', h.jacobian hv,
    Matrix.mul_add, mul_one, mul_vecMulVec, add_assoc, ← add_vecMulVec]
  exact ⟨_, _, rfl, rfl⟩

omit h

private theorem avg_sail (hs : s.OK) {F a}
    (hf : DifferentialLayer.DPred (s.stack.pref i.castSucc) F)
    (ha : ∀ j, (c).avg (a j) = 0)
    (hp : ∀ j, (c).avg (A.prim (a j)) = 0) (j) :
    (c).avg (sail F a j) = 0 := by
  have u := hs.pref_inv (show i.castSucc ≤ i.succ from Nat.le_succ _)
  simp only [sail, Pi.add_apply, map_add, mulVec, dotProduct, map_sum]
  simp [Score.avg_mul (Score.pref_step.mp (u.gram hf j _)).2,
    Score.avg_mul (Score.pref_step.mp (u.beta hf j _)).2, ha, hp]

include h

/-- Fast equation, single-angle reduction: tangent, and exact
tangential momentum equation with *parent* coefficients. -/
private theorem reduceLag (hs : s.OK) {F v}
    (hf : DifferentialLayer.DPred (s.stack.pref i.castSucc) F)
    (hv : DifferentialLayer.VPred quiet v)
    {a r φ} (ha : DifferentialLayer.VPred quiet a) (hq : quiet φ)
    (hz : ∀ j, (c).avg (a j) = 0)
    (hd : s.rapidDiv i a = 0)
    (hm : (c).Slow (sail ((c).fChild F v) a - DifferentialLayer.grad (s.fast i) φ - r)) :
    k₀ ⬝ᵥ a = 0 ∧ k₀ ⬝ᵥ (A.prim ∘ a) = 0 ∧
    a ⬝ᵥ sail F a = a ⬝ᵥ ((c).osc ∘ r) := by
  have hp (j) : (c).avg ((c).h a j) = 0 := by
    change (c).avg ((c).prim _) = _
    rw [← (hs.laws i).prim_avg, hz, map_zero]
  have ta := h.tangent hs ha hz hd
  have tp := h.tangent hs (fun j e => (ha j e).prim) hp
    (by change s.rapidDiv i ((c).h a) = _; rw [div_prim hs, hd, map_zero])
  refine ⟨ta, tp, ?_⟩
  obtain ⟨_, _, e, f⟩ := h.increment hf hv
  obtain ⟨d, q⟩ := normal e f ta tp
  have n : DifferentialLayer.grad (s.fast i) φ = w.daAngle k φ • k₀ :=
    funext fun j => (h.fast hq j).trans (mul_comm ..)
  rw [q, n, add_sub_assoc, ← sub_smul] at hm
  let z := d - w.daAngle k φ
  have eq : sail F a = (c).osc ∘ r - (c).osc z • k₀ := by
    funext j
    have n : (c).slow (sail F a j + z * k₀ j - r j) := hm j
    rw [Cell.slow, map_sub, map_add, avg_sail hs hf hz hp, zero_add, mul_comm z,
      Score.avg_mul (Score.slow_label (hs.label_wave k j))] at n
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, Cell.osc]
    linear_combination -n
  rw [eq, dotProduct_sub, dotProduct_smul, dotProduct_comm a k₀, ta, smul_zero, sub_zero]

omit h

/-- The flat-plane energy bound pointwise. -/
private theorem energy (pt : Pt I) {F : DifferentialLayer.Defo w.Sym} {p : ℝ}
    (det : F.1.det = 1)
    (hf : (Gauge.norm _).defo.B F p)
    {a r} (he : a ⬝ᵥ sail F a = a ⬝ᵥ r)
    (hz : A.vec pt a ⬝ᵥ (A.mat pt (DifferentialLayer.beta F) *ᵥ A.vec pt (A.prim ∘ a)) = 0) :
    ‖A.vec pt a‖ ≤ exp (p + p) ^ 2 * ‖A.vec pt r‖ := by
  let x := A.vec pt a
  let y := A.vec pt (F.1 *ᵥ a)
  have bound : ‖y‖ ^ 2 ≤ ‖x‖ * ‖A.vec pt r‖ := by
    rw [sail, DifferentialLayer.gram, dotProduct_add, ← mulVec_mulVec,
      dotProduct_transpose_mulVec] at he
    have q := congrArg (fun z : w.Sym => z pt) he
    rw [A.add_apply, A.dotProduct_apply, A.dotProduct_apply, A.dotProduct_apply,
        A.vec_mulVec pt (A.prim ∘ a), hz, add_zero] at q
    rw [← norm_dotProduct_self, show y ⬝ᵥ y = _ from q]
    exact norm_dotProduct_le ..
  have inv : x = A.mat pt F.1.adjugate *ᵥ y := by
    unfold y
    rw [← A.vec_mulVec, adj_mulVec_cancel det]

  have back : ‖x‖ ≤ exp (p + p) * ‖y‖ := by
    rw [inv]
    refine norm_mulVec_le_of_le ((A.norm_mat_le ..).trans ?_) le_rfl
    exact (Matrix.norm_le_iff (Real.exp_nonneg _)).mpr (FirstVariation.plain_product.adjugate hf.1)
  change ‖x‖ ≤ _
  rcases (norm_nonneg x).eq_or_lt with e | e
  · rw [← e]
    positivity
  apply le_of_mul_le_mul_left _ e
  rw [← sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) back 2).trans ?_
  rw [mul_pow, mul_left_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

variable [p : Params] [Separated p]

include h in
theorem pure {b : Flight w J} (hs : s.OK) (hb : b.CenterFacts s probe)
    {x} (hx : x ∈ w.W) {stop} (ht : stop ∈ w.U)
    (flat : b.Flat s i k x) :
    b.PureTest s probe i x stop := by
  intro a r φ hz hd hm hq t ht' M pos cost u hu θ
  rw [← hb.child] at hm
  obtain ⟨ta, tp, eq⟩ := h.reduceLag hs (hb.F _) (fun j _ => (hb.X_quiet i).1 j)
    (fun j e => (hq e).1 j) (fun e => (hq e).2) hz hd hm
  let d : Brief w :=
    ⟨x, t, fun _ => 0, hx, hs.world.ord.out hs.world.start ht ht',
      fun _ _ _ _ _ => le_rfl, hs.world⟩
  have fee : d.fee.vec.B r (Real.log M) := by
    rw [← throughout_fee d (fun _ => rfl), Real.exp_log pos]
    exact cost
  have bill : Throughout x t ((c).osc ∘ r) M := by
    rw [← Real.exp_log pos]
    exact (throughout_fee d (fun _ => rfl) ..).mpr
      (fun j => (fee j).sub (d.slotAvg _ _ (fee j)))
  refine (energy _ (hb.det _) (hb.F_le _) eq ?_).trans
    (mul_le_mul ?_ (bill u hu θ) (norm_nonneg _) (Real.exp_pos _).le)
  · apply flat u (d.sub hu) θ
    · rw [World.pathV, ← A.dotProduct_apply, ta, A.zero_apply]
    · rw [World.pathV, ← A.dotProduct_apply, tp, A.zero_apply]

  · rw [sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by separate)

end Flight.Single

namespace Flight
variable [p : Params] [Separated p]

theorem Ready.ordinary {b : Flight w J} {s probe i k accept x stop}
    (ready : b.Ready s probe) (single : Single s probe i k accept)
    (hx : x ∈ w.W) (ht : stop ∈ w.U) (flat : b.Flat s i k x) :
    Relay.Ordinary w x (s.cell i) (b.F i.castSucc) (b.v i) stop (Real.exp (p.B 812.9)) accept :=
  ready.adapter hx ht (single.pure ready.solo.ok ready.center hx ht flat) single.quiet

end Flight
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
