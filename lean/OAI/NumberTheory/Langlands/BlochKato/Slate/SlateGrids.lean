module

public import OAI.NumberTheory.Langlands.BlochKato.Slate.Grids
public import OAI.NumberTheory.Langlands.BlochKato.Slate.SlateRegular
public import OAI.MeasureTheory.Langlands.CastSum

/-!
# Ledger inputs from independent mixture
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Section.Fam
open scoped NNReal ENNReal

namespace Slate

open MeasureTheory.Langlands

variable {D : DivSys} {F : Fam D} [F.Sound] {L} (S : Slate F L)
open HS

private theorem avg_upper {K : Type} [CompleteLattice K] [Ranked K]
    (P : Lottery) (f : P → Degree K) (g : P → ℝ) (x) (h : ∀ k, f k x ≤ g k) :
    P.meanDegree f x ≤ P.avg g := by
  rw [Lottery.meanDegree,Degree.sum_apply, Lottery.avg, ereal_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Degree.smul_apply,Real.coe_toNNReal _ (P.nonneg k),EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (h k) (EReal.coe_nonneg.mpr (P.nonneg k))

private theorem cap_one [AxisAPI] [BasicAPI] (M : F.Model) (i) : Ledger.Capped (M.axis i) := by
  obtain ⟨d,_,l,u⟩ := M.bounds
  refine ⟨D.deg d i,fun x => ⟨F.ax.axis_upper u i x, ?_⟩⟩
  have p := F.ax.axis_upper' l i x
  rw [map_neg,Pi.neg_apply,neg_mul,sub_neg_eq_add] at p
  rw [F.ax.axis_total,F.basic.rk_top]
  exact p

private theorem cap [AxisAPI] [BasicAPI] (i) : Ledger.Capped (S.axis i) := by
  let P := keys L
  let f (k : P) := (S.model k).axis i
  choose C h using fun k => cap_one (S.model k) i
  change Ledger.Capped (P.meanDegree f)
  refine ⟨P.avg C,fun x => ⟨?_, ?_⟩⟩
  · rw [← P.avg_mul]
    exact avg_upper _ _ _ _ fun k => (h k x).1
  · rw [P.total_meanDegree, ← P.avg_mul, ← P.avg_add]
    exact avg_upper _ _ _ _ fun k => (h k x).2

variable [RRAPI] [ReserveAPI] [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]

private theorem cell (h : S.Decoupled) {r : keys L → F.Generic → F.Generic → ℝ}
    (hr : ∀ k, (S.model k).Reserve (r k)) {x y} (xy : F.Cell x y) :
    (((S.axis false).slice' xy.le).pairWith ((S.axis true).slice' xy.le)).HasReserve
      ((keys L).avg fun k => r k x y) := by
  have eq i : (S.axis i).slice' xy.le =
      (keys L).meanDegree (fun k => ((S.model k).axis i).slice' xy.le) :=
    (keys L).meanDegree_slice _ _
      (fun k => (F.rr.axis_regular _ i xy.left).finite)
      (fun k => (F.rr.axis_regular _ i xy.right).finite)
  rw [eq,eq]
  exact Lottery.reserve_independent _ _ _ _
    (fun k => xy.axis_l2 _ false) (fun k => xy.axis_l2 _ true)
    (fun _ _ e => by rw [h.h e]) (fun _ _ e => by rw [h.v e]) _
    (fun k => ReserveAPI.cell (hr k) xy)

theorem ledger_build [AxisAPI] [BasicAPI] {H : Type} [NormedAddCommGroup H]
    {d : F.Generic → H} {c : ℝ} (p : S.Projection) (h : S.Decoupled) (rec : S.Records d c) :
    (S.ledger d c).Valid := by
  obtain ⟨r,hr,g⟩ := rec
  have reserve : S.pair.HasReserve c := by
    refine (S.reserve_avg h fun k => ReserveAPI.whole (hr k)).mono ?_
    have e := g (FlagChain.one) (by
      intro i
      fin_cases i
      · exact F.rr.regular_bot
      · exact F.rr.regular_top)
    simp only [Fin.sum_univ_one, FlagChain.mass,FlagChain.lo_one,FlagChain.hi_one,
      F.basic.rk_top,rk_bot,sub_zero,div_one] at e
    exact le_trans (le_add_of_nonneg_right (by positivity)) e
  exact {
    reg_bot := F.rr.regular_bot
    h_reg := fun hx => (S.regular_axis_iff p _ _).mpr (F.rr.axis_regular _ _ hx)
    v_reg := fun hx => (S.regular_axis_iff p _ _).mpr (F.rr.axis_regular _ _ hx)
    mixed := S.regular_mix_iff p reserve
    h_cap := S.cap _
    v_cap := S.cap _
    d_bot := sub_self _
    reserve := reserve
    grid := by
      intro n C hc
      refine ⟨fun i => (keys L).avg (fun k => r k (C.lo i) (C.hi i)),fun i =>
        S.cell h hr ⟨C.le i,hc _,hc _⟩, ?_⟩
      have l := g C hc
      rw [(keys L).avg_sum] at l
      simpa only [ledger,sub_sub_sub_cancel_right] using l
  }

end Slate

end OAI.NumberTheory.Langlands.BlochKato
