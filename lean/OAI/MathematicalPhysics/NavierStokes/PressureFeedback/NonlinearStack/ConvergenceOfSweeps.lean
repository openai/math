module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SingleSlotEstimatesWithPivot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.AnalyticInfrastructure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Convergence of the sweeps

* Sweep estimates and convergence, in a domain of localized data
  near the frozen ones.
* The solution equations are just the fixed point equations in that
  domain.
* The sweeps and their limits preserve analytic families (`Mark`).

All that remains for the solver theorem after this file
is the stress telescope.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer Filter Topology
open scoped Matrix.Norms.Elementwise

variable [Scale]

variable {A : Type} {J : ℕ} {i : Slot J}

namespace Terms.OK
variable {t : Terms J}

-- Package inequalities used repeatedly below.
theorem room (h : t.OK) (i : Slot J) :
    0 < t.q ∧ t.q ≤ t.total ∧
    0 < t.p i ∧ t.p i ≤ tax (t.p i) ∧
    100000 * t.total ≤ t.a i.succ ∧
    t.b i = t.a i.succ + 20 * tax (t.p i) ∧
    t.a i.succ + 50 * tax (t.p i) ≤ t.h i ∧
    t.h i ≤ t.a i.castSucc ∧
    t.a i.succ + 100 * tax (t.p i) ≤ t.w i.succ - t.w i.castSucc :=
  ⟨h.q_pos, h.q_le_total, h.p_pos i, h.p_le_tax i, h.floor _, rfl, h.amp_lo i, h.amp_hi i, h.gap i⟩

theorem b_le (h : t.OK) (i : Slot J) : t.b i ≤ t.a i.castSucc :=
  (h.b_lt_h i).le.trans (h.amp_hi i)

end Terms.OK

namespace Sweeping

/-! ## Size of iteration domain -/

variable [NormedCommRing A]

section
variable (w : DifferentialLayer.Stack A J) (s : LayerSplice.Stock A)
  (t : Terms J) (b : Batch A J) (k : Node J)

def size : Gauge (Sheet A J) :=
  .prod (.pi (fun j => s.F.shift (-t.a j)))
    (.prod (.pi (fun _ => s.S.shift t.q)) (.pi (fun i => s.knob.shift (-t.b i))))

/-- Domain of iteration. -/
structure Domain (x : Sheet A J) : Prop where
  region : w.Region (parse x)
  near : (size s t).B (x - start b k) 0

end

variable {w : DifferentialLayer.Stack A J} {s : LayerSplice.Stock A}
  {t : Terms J} {b : Batch A J} {k : Node J}
         {x y : Sheet A J}

theorem size_B {r} :
    (size s t).B (x - y) r ↔
    (∀ j, s.F.B (x.1 j - y.1 j) (r - t.a j)) ∧
    (∀ j, s.S.B (x.2.1 j - y.2.1 j) (r + t.q)) ∧
    (∀ i, s.knob.B (x.2.2 i - y.2.2 i) (r - t.b i)) := Iff.rfl

theorem centered :
    (size s t).B (x - start b k) 0 ↔
    (∀ j, s.F.B (x.1 j - if j ≤ k then b.F j else 0) (-t.a j)) ∧
    (∀ j, s.S.B (x.2.1 j) t.q) ∧
    (∀ i, s.knob.B (x.2.2 i - if i.succ ≤ k then (b.seat i).knob else 0) (-t.b i)) := by
  simp only [size_B, start, Pi.zero_apply, sub_zero, zero_add, zero_sub]

namespace Domain
variable (d : Domain w s t b k x)
include d

theorem F {j} (e : j ≤ k) : s.F.B (x.1 j - b.F j) (-t.a j) := by
  simpa only [ite_eq_left e] using (centered.mp d.near).1 j

theorem S (j) : s.S.B (x.2.1 j) t.q := (centered.mp d.near).2.1 j

theorem knob (e : i.succ ≤ k) : s.knob.B (x.2.2 i - (b.seat i).knob) (-t.b i) := by
  simpa only [ite_eq_left e] using (centered.mp d.near).2.2 i

end Domain

omit [Scale] in
theorem region :
    w.Region (parse x) ↔
    (∀ j, DifferentialLayer.DPred (w.pref j) (x.1 j)) ∧
    (∀ j, DifferentialLayer.MPred (w.compactAt j) (x.2.1 j)) ∧
    (∀ i, KPred (w.compactAt i.succ) (x.2.2 i)) :=
  ⟨fun h => ⟨h.F, h.S, fun i => ⟨h.m i, h.X i⟩⟩,
   fun h => ⟨⟨h.1, fun i => (h.2.2 i).2, fun i => (h.2.2 i).1⟩, h.2.1⟩⟩

omit [Scale] in
private theorem closed_pi {I X : Type} [TopologicalSpace X] {P : I → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x : I → X | ∀ i, P i (x i)} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (h i).preimage (continuous_apply i)

variable [Algebra ℚ A]

section
omit [Scale]
variable (w b k)

abbrev data (x : Sheet A J) (i) := dataAt w (parse x) i
abbrev out (x : Sheet A J) (i) := LayerSplice.result (w.cell i) (data w x i)
abbrev cash (x : Sheet A J) (i) := (b.seat i).due (w.cell i) (b.seed i) (data w x i)

variable (x)

theorem sweep_zero : (sweep w b k x).1 0 = b.root := rfl

theorem sweep_F (i : Slot J) : (sweep w b k x).1 i.succ =
    if i.succ ≤ k then (out w x i).1 else 0 := rfl

theorem sweep_last : (sweep w b k x).2.1 (Fin.last _) = 0 := by
  simp only [sweep, Fin.lastCases_last]

theorem sweep_S (i : Slot J) : (sweep w b k x).2.1 i.castSucc =
    if i.succ ≤ k then (out w x i).2.1 else 0 := by
  simp only [sweep, Fin.lastCases_castSucc]

theorem sweep_K (i : Slot J) : (sweep w b k x).2.2 i =
    if i.succ ≤ k then b.seed i + (b.seat i).back (cash w b x i) else 0 := rfl

end

variable [IsUltrametricDist A] [NormedAlgebra 𝓡 A]
variable (h : Setup w s t)
include h

theorem pay : (size s t).Pay :=
  .prod (.pi fun _ => h.stock.pay_F.shift _)
    (.prod (.pi fun _ => h.stock.pay_S.shift _) (.pi fun _ => h.stock.pay_knob.shift _))

theorem closed : IsClosed {x | Domain w s t b k x} := by
  have loc : IsClosed {x : Sheet A J | w.Region (parse x)} := by
    simp_rw [region]
    have fd j : IsClosed {m | MPred (w.pref j) m} :=
      closed_pi fun _ => closed_pi fun _ => (Stack.Structure.pref_inv h.toStructure j).closed
    have sd j : IsClosed {m | MPred (w.compactAt j) m} :=
      closed_pi fun _ => closed_pi fun _ => (Stack.Structure.compact_inv h.toStructure j).closed
    have kd j : IsClosed {k | KPred (w.compactAt j) k} :=
      let v : IsClosed {x | VPred (w.compactAt j) x} :=
        closed_pi fun _ => (Stack.Structure.compact_inv h.toStructure j).closed
      v.prod (v.prod (Stack.Structure.compact_inv h.toStructure j).closed)
    exact (closed_pi fun j => (fd j).prod (fd j)).prod
      ((closed_pi sd).prod (closed_pi fun _ => kd _))
  have e (x) : Domain w s t b k x ↔
      w.Region (parse x) ∧ (size s t).B (x - start b k) 0 :=
    ⟨fun q => ⟨q.region, q.near⟩, fun q => ⟨q.1, q.2⟩⟩
  simp_rw [e]
  exact loc.inter (((pay h).closed _).preimage (continuous_id.sub continuous_const))

variable (r : Ready w s t b k)

theorem init (r : Ready w s t b k) : Domain w s t b k (start b k) := by
  refine ⟨region.mpr ?_, Gauge.refl _⟩
  dsimp only [start]
  refine ⟨fun j => ?_, fun j => (Stack.Structure.compact_inv h.toStructure j).zeroM, fun i => ?_⟩
  · split
    · exact r.F_loc j ‹_›
    · exact (Stack.Structure.pref_inv h.toStructure j).zeroD
  · split
    · exact (r.seat i ‹_›).knob_loc
    · exact Cell.Inv.zeroK (Stack.Structure.compact_inv h.toStructure i.succ)

/-! ## Invariance of the domain -/

variable (d : Domain w s t b k x)
include d

theorem supply (i) :
    s.S.B (data w x i).2.1 (-t.b i - 4 * tax (t.p i)) :=
  (h.supply_fee i (d.S i.succ)).mono (by tiny_linarith only [h.terms.room i])

theorem near (e : i.succ ≤ k) : s.ins.B (data w x i - (b.seat i).base) (-t.b i) := by
  refine ⟨(d.F (Fin.castSucc_lt_succ.le.trans e)).mono
    (neg_le_neg (h.terms.b_le i)), ?_, d.knob e⟩
  change s.S.B ((data w x i).2.1 - 0) _
  rw [sub_zero]
  exact (supply h d i).mono (by tiny_linarith only [h.terms.tax_pos i])

include r

theorem bound (e : i.succ ≤ k) : s.ins.B (data w x i) (t.p i) := by
  rw [← sub_add_cancel (data w x i) (b.seat i).base]
  exact ((near h d e).mono (by tiny_linarith only [h.terms.room i])).add
    (h.bench r e).base

variable [CompleteSpace A]

theorem loc (e : i.succ ≤ k) :
    DifferentialLayer.DPred (w.pref i.succ) (out w x i).1 ∧
    DifferentialLayer.MPred (w.compactAt i.castSucc) (out w x i).2.1 ∧
    DifferentialLayer.SPred (w.compactAt i.succ) (out w x i).2.2 :=
  (h.bench r e).result_loc (bound h r d e)
    (DPred.mono (d.region.F i.castSucc) (fun _ => Stack.Structure.pref_succ h.toStructure i))
    (Stack.Structure.supplied_loc h.toStructure d.region i)
    (region.mp d.region |>.2.2 i)

theorem cash_loc (e : i.succ ≤ k) : DifferentialLayer.SPred (w.compactAt i.succ) (cash w b x i) :=
  (Stack.Structure.compact_inv h.toStructure _).subS
    ((h.bench r e).pivot_loc (Cell.Inv.subK (Stack.Structure.compact_inv h.toStructure _)
      ((region.mp d.region).2.2 i) (r.seed_loc i e)))
    (loc h r d e).2.2

variable [CellTheory]

theorem cash_fee (e : i.succ ≤ k) :
    (s.res (w.cell i)).B (cash w b x i) (-t.b i - t.p i) := by
  have pp := h.terms.room i
  have a := h.bench r e
  exact (a.due_fee (h.terms.b_pos i).le (h.terms.b_le i) (near h d e)
    ((d.F (Fin.castSucc_lt_succ.le.trans e)).mono (by tiny_linarith))
    (supply h d i)
    ((a.pivot_cost (r.seed_close i e).symm).mono (by tiny_linarith))
    (by tiny_linarith) (by tiny_linarith)).mono (by tiny_linarith)

private theorem out_near (e : i.succ ≤ k) :
    s.F.B ((out w x i).1 - b.F i.succ) (-t.a i.succ) ∧
    s.S.B (out w x i).2.1 t.q := by
  have pp := h.terms.room i
  have a := (h.bench r e).from_frozen (h.terms.b_pos i).le (h.terms.b_le i) (near h d e)
  constructor
  · exact ((a.mono (by tiny_linarith)).1).trans (r.seam i e)
  · rw [← sub_add_cancel (out w x i).2.1 ((b.seat i).sigma (w.cell i))]
    exact ((a.mono (by tiny_linarith)).2.1).add (r.seat i e).sigma_bound

theorem step : Domain w s t b k (sweep w b k x) := by
  constructor
  · refine region.mpr ⟨?_, ?_, fun i => ?_⟩
    · refine Fin.cases r.root_loc (fun i => ?_)
      rw [sweep_F]
      split
      · exact (loc h r d ‹_›).1
      · exact (h.pref i).zeroD
    · refine Fin.lastCases ?_ (fun i => ?_)
      · rw [sweep_last]
        exact (Stack.Structure.compact_inv h.toStructure _).zeroM
      · rw [sweep_S]
        split
        · exact (loc h r d ‹_›).2.1
        · exact (Stack.Structure.compact_inv h.toStructure _).zeroM
    · rw [sweep_K]
      split
      · exact Cell.Inv.addK (Stack.Structure.compact_inv h.toStructure _) (r.seed_loc i ‹_›)
          ((r.seat i ‹_›).localize (cash_loc h r d ‹_›) (cash_fee h r d ‹_›))
      · exact Cell.Inv.zeroK (Stack.Structure.compact_inv h.toStructure _)
  · refine centered.mpr ⟨?_, ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_)
      · rw [sweep_zero, ite_eq_left (Fin.zero_le _)]
        exact r.root_close
      · rw [sweep_F]
        split
        · exact (out_near h r d ‹_›).1
        · exact s.F.refl
    · refine Fin.lastCases ?_ (fun i => ?_)
      · rw [sweep_last]; exact s.S.zero
      · rw [sweep_S]
        split
        · exact (out_near h r d ‹_›).2
        · exact s.S.zero
    · rw [sweep_K]
      split
      · rw [add_sub_right_comm]
        exact ((r.seed_close i ‹_›).mono (neg_le_neg (h.terms.b_lt_h i).le)).add
          (by simpa using (r.seat i ‹_›).cost (cash_loc h r d ‹_›) (cash_fee h r d ‹_›))
      · exact s.knob.refl

/-! ## Contraction -/

/-- One-slot contraction. In particular, in the knob entry,
`cash` compares better than the other residual terms:
knob change pays a gain of at least `t.b i` minus fees. -/
private theorem contract (d' : Domain w s t b k y) {r₀ δ : ℝ} (e : i.succ ≤ k)
    (hp : δ ≤ t.p i) (fee : (size s t).B (x - y) r₀) :
    s.F.B ((out w x i).1 - (out w y i).1) (r₀ - δ - t.a i.succ) ∧
    s.S.B ((out w x i).2.1 - (out w y i).2.1) (r₀ - δ + t.q) ∧
    s.knob.B ((b.seat i).back (cash w b x i) - (b.seat i).back (cash w b y i))
      (r₀ - δ - t.b i) := by
  have pp := h.terms.room i
  rw [size_B] at fee
  have fs : s.S.B ((data w x i).2.1 - (data w y i).2.1) (r₀ - t.b i - 4 * tax (t.p i)) := by
    have a := h.supply_fee i (fee.2.1 i.succ)
    rw [smul_sub] at a
    exact a.mono (by tiny_linarith)
  have f : s.ins.B (data w x i - data w y i) (r₀ - t.b i) :=
    ⟨(fee.1 i.castSucc).mono (by tiny_linarith), fs.mono (by tiny_linarith), fee.2.2 i⟩
  have a := h.bench r e
  have pos := (h.terms.b_pos i).le
  have le := h.terms.b_le i
  have nx := near h d e
  have ny := near h d' e
  have n := a.change pos le nx ny f
  refine ⟨(n.mono (by tiny_linarith)).1, (n.mono (by tiny_linarith)).2.1, ?_⟩
  have px := cash_loc h r d e
  have py := cash_loc h r d' e
  rw [← a.back_sub px py (cash_fee h r d e) (cash_fee h r d' e)]
  have m := a.due_change (b.seed i) pos le nx ny f
    ((fee.1 i.castSucc).mono (by tiny_linarith)) fs (by tiny_linarith)
  exact (a.cost (a.cp.subS px py) m).mono (by tiny_linarith)

omit d

theorem picard :
    ∃ δ, Gauge.Picard (size s t) (Domain w s t b k) (sweep w b k) (start b k) 0 δ := by
  obtain ⟨i₀, h₀⟩ : ∃ i₀, ∀ i, t.p i₀ ≤ t.p i := Finite.exists_min t.p
  refine ⟨t.p i₀, pay h, h.terms.p_pos i₀, init h r, closed h, fun _ d => step h r d,
    fun _ _ p q => p.near.trans q.near.symm, ?_⟩
  intro x y r₀ p q f
  have j (i : Slot J) (e : i.succ ≤ k) := contract h r p q e (h₀ i) f
  refine size_B.mpr ⟨?_, ?_, fun i => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_)
    · rw [sweep_zero, sweep_zero]; exact s.F.refl
    · rw [sweep_F, sweep_F]
      split
      · exact (j i ‹_›).1
      · exact s.F.refl
  · refine Fin.lastCases ?_ (fun i => ?_)
    · rw [sweep_last, sweep_last]; exact s.S.refl
    · rw [sweep_S, sweep_S]
      split
      · exact (j i ‹_›).2.1
      · exact s.S.refl
  · rw [sweep_K, sweep_K]
    split
    · rw [add_sub_add_left_eq_sub]; exact (j i ‹_›).2.2
    · exact s.knob.refl

/-! ## Fixed points in the domain -/

omit h r

/-- A fixed point, with surrounding assumptions. -/
structure Rest (w : DifferentialLayer.Stack A J)
    (s : LayerSplice.Stock A) (t : Terms J) (b : Batch A J)
    (k : Node J) (x : Sheet A J) : Prop where
  setup : Setup w s t
  ready : Ready w s t b k
  dom : Domain w s t b k x
  fixed : sweep w b k x = x

namespace Rest
variable (v : Rest w s t b k x)
include v

section
omit [CellTheory] [CompleteSpace A]

theorem root : x.1 0 = b.root := by rw [← v.fixed, sweep_zero]

theorem F (e : i.succ ≤ k) : x.1 i.succ = (out w x i).1 := by
  conv => lhs; rw [← v.fixed, sweep_F, ite_eq_left e]

theorem S (e : i.succ ≤ k) : x.2.1 i.castSucc = (out w x i).2.1 := by
  conv => lhs; rw [← v.fixed, sweep_S, ite_eq_left e]

theorem knob (e : i.succ ≤ k) : x.2.2 i - b.seed i = (b.seat i).back (cash w b x i) := by
  conv => lhs; rw [← v.fixed, sweep_K, ite_eq_left e, add_sub_cancel_left]

theorem Fend (j) (e : k < j) : x.1 j = 0 := by
  cases j using Fin.cases with
  | zero => exact (e.not_ge (Fin.zero_le _)).elim
  | succ i => rw [← v.fixed, sweep_F, ite_eq_right e.not_ge]

theorem Send (j) (e : k ≤ j) : x.2.1 j = 0 := by
  rw [← v.fixed]
  cases j using Fin.lastCases with
  | last => exact sweep_last ..
  | cast i => rw [sweep_S, ite_eq_right (e.trans_lt Fin.castSucc_lt_succ).not_ge]

theorem blank (e : k < i.succ) : x.2.2 i = 0 := by rw [← v.fixed, sweep_K, ite_eq_right e.not_ge]

theorem symm (j) : (x.2.1 j).transpose = x.2.1 j := by
  induction j using Fin.reverseInduction with
  | last => rw [v.Send _ (Fin.le_last _), Matrix.transpose_zero]
  | cast i ih =>
    by_cases e : k ≤ i.castSucc
    · rw [v.Send _ e, Matrix.transpose_zero]
    · rw [v.S (lt_of_not_ge e)]
      exact Seat.stress_symm _ (S := w.ratio i ^ 2 • x.2.1 i.succ)
        (by rw [Matrix.transpose_smul, ih]) _ _

theorem close (e : i.succ ≤ k) : s.ins.B (data w x i - (b.seat i).base) (-t.b i) :=
  near v.setup v.dom e

end

omit [CellTheory] in
theorem loc_cash (e : i.succ ≤ k) : DifferentialLayer.SPred (w.compactAt i.succ) (cash w b x i) :=
  cash_loc v.setup v.ready v.dom e

theorem fee_cash (e : i.succ ≤ k) :
    (s.res (w.cell i)).B (cash w b x i) (-t.b i - t.p i) :=
  cash_fee v.setup v.ready v.dom e

/-- Vanishing residual, in iteration form. -/
theorem pivot (e : i.succ ≤ k) :
    (b.seat i).pivot (w.cell i) (x.2.2 i - b.seed i) = cash w b x i := by
  rw [v.knob e]
  exact (v.ready.seat i e).right (v.loc_cash e) (v.fee_cash e)

theorem res (e : i.succ ≤ k) : (out w x i).2.2 = 0 :=
  sub_eq_self.mp (v.pivot e).symm

theorem latch (e : i.succ ≤ k) : (b.seat i).latch (w.cell i) (x.2.2 i - b.seed i) := by
  unfold Seat.latch
  rw [v.pivot e, v.knob e]

theorem terminal (e : i.succ = k) :
    s.S.B (x.2.1 i.castSucc - (b.seat i).sigma (w.cell i)) (4 * tax (t.p i) - t.h i) ∧
    ((b.seat i).pivot (w.cell i) (b.seed i - (b.seat i).knob) = 0 →
      s.knob.B (x.2.2 i - b.seed i)
        (10 * tax (t.p i) - min (2 * t.h i) (t.a i.castSucc))) := by
  rw [v.S e.le]
  have p := v.setup.terms
  refine (v.setup.bench v.ready e.le).terminal (p.p_pos i) (by tiny_linarith only [p.room i])
    (p.b_lt_h i).le (p.amp_hi i) (v.close e.le) (v.knob e.le) (v.loc_cash e.le)
    (v.ready.seed_close i e.le) (v.dom.F (Fin.castSucc_lt_succ.le.trans e.le)) ?_
  change s.S.B (w.ratio i ^ 2 • x.2.1 i.succ) _
  rw [v.Send _ e.ge, smul_zero]
  exact s.S.zero

theorem good : Yield w s t b k (parse x) where
  F _ := v.F
  S _ := v.S
  last := v.Send _ le_rfl
  res _ := v.res
  region := v.dom.region
  tail j e := ⟨v.Fend j e, v.Send j e.le⟩
  blank _ := v.blank
  root := v.root
  latch _ := v.latch
  F_near _ := v.dom.F
  knob_near _ := v.dom.knob
  S_bound := v.dom.S
  symm := v.symm
  bound _ := bound v.setup v.ready v.dom
  latch_cost i e := by
    change (s.res (w.cell i)).B ((b.seat i).pivot (w.cell i) (x.2.2 i - b.seed i)) _
    rw [v.pivot e]
    exact (v.fee_cash e).mono (by tiny_linarith only [v.setup.terms.room i])
  seed_est _ e := (v.terminal e).2

end Rest

section
omit [IsUltrametricDist A] [NormedAlgebra 𝓡 A] [CellTheory] [CompleteSpace A]

private theorem dom {z} (hz : Solved w s t b k z) : Domain w s t b k (write z) := by
  refine ⟨hz.region, centered.mpr ?_⟩
  dsimp only [write]
  refine ⟨fun j => ?_, hz.S_bound, fun i => ?_⟩
  · split
    · exact hz.F_near j ‹_›
    · rw [(hz.tail j (lt_of_not_ge ‹_›)).1]
      exact s.F.refl
  · split
    · exact hz.knob_near i ‹_›
    · rw [hz.blank i (lt_of_not_ge ‹_›)]
      exact s.knob.refl

private theorem fixed {z} (hz : Solved w s t b k z) :
    sweep w b k (write z) = write z := by
  have endS (j) (e : k ≤ j) : 0 = z.S j := by
    rcases e.eq_or_lt with rfl | lt
    · exact hz.last.symm
    · exact (hz.tail j lt).2.symm
  refine Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext fun i => ?_))
  · refine Fin.cases hz.root.symm (fun i => ?_)
    rw [sweep_F]
    split
    · exact (hz.F i ‹_›).symm
    · exact (hz.tail _ (lt_of_not_ge ‹_›)).1.symm
  · refine Fin.lastCases ?_ (fun i => ?_)
    · rw [sweep_last]
      exact endS _ (Fin.le_last _)
    · rw [sweep_S]
      split
      · exact (hz.S i ‹_›).symm
      · exact endS _ (le_of_not_gt ‹¬i.succ ≤ k›)
  · rw [sweep_K]
    split
    · rename_i e
      have m : cash w b (write z) i =
          (b.seat i).pivot (w.cell i) (knobAt z i - b.seed i) :=
        sub_eq_self.mpr (hz.res i e)
      rw [m, hz.latch i e, add_sub_cancel]
      rfl
    · exact (hz.blank i (lt_of_not_ge ‹_›)).symm

end

local instance {X : Type} [NormedAddCommGroup X] [CompleteSpace X] :
    CompleteSpace (DifferentialLayer.Mat3 X) :=
  inferInstanceAs (CompleteSpace (DifferentialLayer.Vec (DifferentialLayer.Vec X)))

include h r

/-- Simultaneous convergence of the iteration. -/
theorem convergence :
    Rest w s t b k (write (solve w b k)) ∧
    (∀ z, Solved w s t b k z → z = solve w b k) ∧
    Tendsto (fun n => (sweep w b k)^[n] (start b k)) atTop (𝓝 (write (solve w b k))) := by
  obtain ⟨_, p⟩ := picard h r
  obtain ⟨d, f, lim⟩ := p.converges rfl
  exact ⟨⟨h, r, d, f⟩, fun _ hz => congrArg parse (p.unique (dom hz) d (fixed hz) f), lim⟩

omit r

/-! ## Preservation of marks -/

def sheets (m : Mark A) (J : ℕ) : Mark (Sheet A J) :=
  (m.defo.pi _).prod ((m.mat.pi _).prod (m.knob.pi _))

variable {m : Mark A} {b : 𝓡 → Batch A J}
variable (r₀ : ∀ x : 𝓡, ‖x‖ < 1 → Ready w s t (b x) k)
         (f : Family m w s b k)
include f

theorem eval_mark (e : i.succ ≤ k) {y} (hy : m.ins.ok y) :
    m.outs.ok (fun z => ((b z).seat i).eval (w.cell i) (y z)) :=
  (h.est i).lin_mark (f.cell i) (f.F _ (Fin.castSucc_lt_succ.le.trans e))
    (f.knob i e).2.1 hy

include r₀

private theorem sweep_mark {x} (mx : (sheets m J).ok x)
    (d : ∀ z : 𝓡, ‖z‖ < 1 → Domain w s t (b z) k (x z)) :
    (sheets m J).ok (fun z => sweep w (b z) k (x z)) := by
  have l := (f.cell 0).toLaws
  have out (i : Slot J) (e : i.succ ≤ k) : m.outs.ok (fun z => out w (x z) i) := by
    have md : m.ins.ok (fun z => data w (x z) i) := by
      refine ⟨mx.1 _, ?_, mx.2.2 _⟩
      change m.mat.ok (fun z => w.ratio i ^ 2 • (x z).2.1 i.succ)
      simp_rw [h.ratio_eq, ← map_pow, algebraMap_smul]
      exact l.mat.smul _ (mx.2.1 _)
    exact (h.est i).result_mark (f.cell i) md fun z hz => bound h (r₀ z hz) (d z hz) e
  have due (i : Slot J) (e : i.succ ≤ k) :
      m.state.ok (fun z => cash w (b z) (x z) i) := by
    have mp := eval_mark h f e (y := fun z => (0, 0, (x z).2.2 i - (b z).seed i))
      ⟨l.defo.zero, l.mat.zero, l.knob.sub (mx.2.2 i) (f.seed i e)⟩
    exact l.state.sub mp.2.2 (out i e).2.2
  refine ⟨?_, ?_, fun i => ?_⟩
  · refine Fin.cases f.root (fun i => ?_)
    simp only [sweep_F]
    split
    · exact (out i ‹_›).1
    · exact l.defo.zero
  · refine Fin.lastCases ?_ (fun i => ?_)
    · simp only [sweep_last]
      exact l.mat.zero
    · simp only [sweep_S]
      split
      · exact (out i ‹_›).2.1
      · exact l.mat.zero
  · simp only [sweep_K]
    split
    · rename_i e
      exact l.knob.add (f.seed i e) (f.back i e (due i e) fun z hz =>
        ⟨cash_loc h (r₀ z hz) (d z hz) e, cash_fee h (r₀ z hz) (d z hz) e⟩)
    · exact l.knob.zero

theorem marked : (m.runs J).ok (fun z => solve w (b z) k) := by
  have l := (f.cell 0).toLaws
  have ml : (sheets m J).Laws :=
    (l.defo.pi _).prod ((l.mat.pi _).prod (l.knob.pi _))
  let x (n : ℕ) (z) := (sweep w (b z) k)^[n] (start (b z) k)
  have mx n : (sheets m J).ok (x n) := by
    induction n with
    | zero =>
      refine ⟨fun j => ?_, fun _ => l.mat.zero, fun i => ?_⟩
      · dsimp only [x, Function.iterate_zero_apply, start]
        split
        · exact f.F j ‹_›
        · exact l.defo.zero
      · dsimp only [x, Function.iterate_zero_apply, start]
        split
        · exact f.knob i ‹_›
        · exact l.knob.zero
    | succ n ih =>
      simp only [x, Function.iterate_succ_apply']
      refine sweep_mark h r₀ f ih fun z hz => ?_
      obtain ⟨_, p⟩ := picard h (r₀ z hz)
      exact p.runs n
  exact ml.limit mx fun z hz => (convergence h (r₀ z hz)).2.2

end Sweeping
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
