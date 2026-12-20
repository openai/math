module

public import OAI.NumberTheory.EllipticRank.IPC.Collect
public import OAI.NumberTheory.EllipticRank.IPC.Estimate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {S V T : D.Stage}

namespace Arm.Loaded

lemma deal (h : A.Loaded T) (g : S.Draft T A.x) :
    A.cut.Deal S T A.x := ⟨g,rfl,h.sound⟩

lemma estimate (h : A.Loaded T) (g : S.Draft T A.x)
    (has : S.wallet.Has (a.slots.prod ((k.prod i).slots.prod b.slots))) :
    (A.cut.post T).wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      S.wallet.q.minusK b k + S.wallet.wire b i + S.wallet.q.diff a b
        - wr b + we b + 26 * P.s.fee I.vol := by
  rw [Bundle.slots_prod] at has
  obtain ⟨U,x,o,u⟩ := (h.deal g).side has
  have p := (h.deal g).pair o
  obtain ⟨y,ub,d,rfl⟩ := x.unpair
  obtain ⟨uk,ui,f,rfl⟩ := y.unpair
  rw [Draw.pair_box] at d
  rw [Draw.pair_box,Draw.pair_box] at u
  let J : Trio A b k i := ⟨ub,uk,ui,
    d.symm.mono_right Finset.subset_union_left,
    d.symm.mono_right Finset.subset_union_right,f⟩
  obtain ⟨⟨r,s⟩,v⟩ : (uk.box ⊆ A.cut.keep U ∧ ui.box ⊆ A.cut.keep U) ∧
      ub.box ⊆ A.cut.keep U := by simpa only [Finset.union_subset_iff] using u
  have z : J.Runs U := ⟨h.reload p.pre.sound p.toFeasible,v,r,s⟩
  exact z.estimate p

lemma spent (h : A.Loaded T) (g : S.Draft T A.x) :
    (A.cut.post T).wallet.spent ≤ S.wallet.spent + a.slots.total toll -
      S.wallet.q.rebate P.s.B a + P.s.G * P.s.fee (K.prod I).vol := by
  have i := h.rebate g.toModel
  unfold purse at i
  apply le_trans (h.deal g).spent
  unfold Lot.bill
  linarith only [i]

private lemma overhead (a b : Bundle P.W (K.prod I)) (k : Bundle P.W K) (i : Bundle P.W I) :
    we b + 26 * P.s.fee I.vol ≤
      P.s.G * (we a + we b + we k + we i + P.s.fee (K.prod I).vol) := by
  rw [Shape.vol_prod]
  pay [we_nn a,we_nn b,we_nn k,we_nn i,K.vol_nonneg,I.vol_nonneg]

lemma execution (h : A.Loaded T) (g : S.Draft T A.x)
    (has : S.wallet.Has ((a.slots.prod (k.prod i).slots).prod b.slots)) :
    ∃ V W : D.Stage, V.State ∧ W.State ∧
      Execution S.wallet a b k i V.wallet W.wallet A.stamp := by
  have d := h.deal g
  let V := A.cut.post T
  have mint : S.wallet.Mint V.wallet A.port true 1 := d.mint _ _ _ (by decide) rfl rfl (by
    change 1 ≤ stock {A.head.ticket} _
    rw [stock_sum, Finset.sum_singleton, ite_eq_left (by rfl)])
  have use : V.wallet.Has ((A.compare k i).prod (b.proj 0 1)).slots := by
    rw [Block.slots_prod,compare_slots]
    exact d.receipt.with_mint_extra mint has
  obtain ⟨W,s,r,u⟩ := d.state.peel h.R _ _ use
  rw [compare_slots] at r

  refine ⟨V,W,d.state,s,d.receipt.toMove,mint,rfl,le_rfl,h.spent g,
    d.receipt.then_mint mint r, ?_⟩
  change (A.cut.post T).wallet.cold (A.compare k i) ≤
    _ - W.wallet.cold (b.proj 0 1) + _
  have rhs := h.estimate (b := b) (k := k) (i := i) g
    (has.of_bag (by simp [SlotList.bag_prod,add_assoc]))
  linarith only [u,rhs,overhead a b k i]

end Arm.Loaded

lemma Stage.State.execute (R : D.Ready) (g : S.State)
    (a b : Bundle P.W (K.prod I)) (k : Bundle P.W K) (i : Bundle P.W I)
    (size : (K.prod I).vol ≤ P.s.H / 4)
    (has : S.wallet.Has ((a.prod (k.prod i)).slots.prod b.slots)) :
    ∃ V W : D.Stage, ∃ s, V.State ∧ W.State ∧
      Execution S.wallet a b k i V.wallet W.wallet s := by
  rw [Bundle.slots_prod] at has
  obtain ⟨T,x,d⟩ := g.draft R has.left.left
  obtain ⟨A,h,rfl⟩ := Arm.Loaded.load (a := a) R d.sound x d.sub size
  obtain ⟨V,W,q⟩ := h.execution d has
  exact ⟨V,W,_,q⟩

end Expedition
end OAI.NumberTheory.EllipticRank.IPC
