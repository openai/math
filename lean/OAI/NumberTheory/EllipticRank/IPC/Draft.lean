module

public import OAI.NumberTheory.EllipticRank.IPC.Wire
public import OAI.NumberTheory.EllipticRank.IPC.Receipt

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

namespace Stage

/-- Exact purchase: every ticket added in T is consumed by x. -/
structure Draft (S T : D.Stage) {l : P.Lot} (x : D.Draw l) : Prop extends S.Model T where
  sub : x.box ⊆ T.box
  clean : T.box \ x.box ⊆ S.box

variable {S T : D.Stage} {l : P.Lot} {x : D.Draw l}

lemma State.draft (R : D.Ready) (g : S.State) (h : S.wallet.Has l) :
    ∃ T, ∃ x : D.Draw l, S.Draft T x := by
  obtain ⟨a,x,k,s⟩ := ((S.wallet_has _).mp h).draw S.τ.roots
  refine ⟨S.plus (a ∩ x.box), x, ?_, ?_, ?_⟩
  · exact ⟨R,g,S.opens (k.sub Finset.inter_subset_left)⟩
  · intro z m
    simp [box_plus,m]
    exact (Finset.mem_union.mp (s m))
  · rw [box_plus]
    intro z
    simp
    tauto

namespace Draft
lemma precise (d : S.Draft T x) :
    ∃ a, Supply S.τ.roots a ∧ T = S.plus a ∧ a ⊆ x.box := by
  obtain ⟨a,k,rfl⟩ := d.opens
  refine ⟨a,k,rfl,fun z m => by_contra fun n => ?_⟩
  exact Finset.disjoint_right.mp (d.state.dis k) m
    (d.clean (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ m,n⟩))

lemma spent (d : S.Draft T x) : D.spent T.τ ≤ D.spent S.τ + l.bill := by
  obtain ⟨a,k,rfl,s⟩ := d.precise
  refine (spent_plus d.ready k).trans (add_le_add le_rfl ?_)
  refine (Finset.sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => toll_nn _)).trans ?_
  rw [x.sum_box]; exact le_rfl

lemma papers (d : S.Draft T x) : T.ink ≤ S.ink + blanks l := by
  obtain ⟨a,k,rfl,s⟩ := d.precise
  let f (z : D.Ticket) := if owned z.slot then (0 : ℝ) else 1
  refine add_le_add le_rfl ?_
  calc
    (a.card : ℝ) = ∑ _z ∈ a, (1 : ℝ) := by simp
    _ = ∑ z ∈ a, f z := Finset.sum_congr rfl fun z m => (ite_eq_right (k.fresh z m).free).symm
    _ ≤ ∑ z ∈ x.box, f z := Finset.sum_le_sum_of_subset_of_nonneg s fun _ _ _ => by
      unfold f; split <;> simp
    _ = blanks l := x.sum_box f

end Draft
end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
