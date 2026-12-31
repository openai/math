module

public import OAI.NumberTheory.Langlands.BlochKato.StitchView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Coefficient atoms lifted to an ambient space
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {S T : Space}

namespace Square

lemma absorbs (S : Space) : Absorbs S := by
  intro x y h u
  have ix (X : Cut S) : X.In Set.univ := fun _ _ k hk => (hk (Set.mem_univ k)).elim
  have iu : (atom u).In {0} := Cut.in_place_single ..
  simpa [inf_eq_left.mpr h, inf_eq_right.mpr (Cut.le_unit.mpr iu)] using
    (Cut.inf_tensor_inf_of (ix x) Cut.in_unit (ix y) iu (.singleton_right ..)).symm

variable (e : S.NomEmb T)

/-- Placement of a slot marker, lifted to an ambient space. -/
def atomUp (u : (S.pred Mat.one)ᵒᵈ) : Cut T :=
  Cut.place (.single 0) (e (OrderDual.ofDual u))

lemma atomUp_sup (x y) : atomUp e (x ⊓ y) = atomUp e x ⊔ atomUp e y := by
  simp [atomUp,Cut.place_sup]

lemma atomUp_top : atomUp e ⊤ = ⊥ := by simp [atomUp]
lemma atomUp_bot : atomUp e ⊥ = Cut.unit := by simp [atomUp,Cut.unit]

lemma atomUp_act (g : Sym) (u) : atomUp e (g • u) = g • atomUp e u := by
  simp [atomUp]
  rw [show g • Frame.single 0 = _ from Frame.ext (f := Frame.single 0) fun _ => by simp]

private lemma rk_atomUp (u) : (atomUp e u).rk + rk u = 1 := by
  rw [atomUp, Cut.rk_place,e.len_app]
  set x := OrderDual.ofDual u
  change rk x + rk (OrderDual.toDual x) = _
  rw [rk_toDual, Ranked.dualOffset_eq,rk_bot,zero_add,add_sub_cancel]
  exact S.len_one

private lemma rk_top_dual : rk (⊤ : (S.pred Mat.one)ᵒᵈ) = 1 := by
  change rk (OrderDual.toDual (⊥ : S.pred Mat.one)) = _
  rw [rk_toDual, Ranked.dualOffset_eq, rk_bot, zero_add, sub_zero]
  exact S.len_one

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Stitch.lane_partition (l : Stitch G (S.pred Mat.one)ᵒᵈ) (i) :
    (l.lane (atomUp e) i).Partition where
  cover := by
    classical
    have h (s : Finset l.I) :
        s.sup (fun j => atomUp e (l.frame.other j)) = atomUp e (l.frame (sᶜ : Set l.I)) := by
      induction s using Finset.induction_on with
      | empty => simp [atomUp_top]
      | insert j s _ ih =>
        rw [Finset.sup_insert, ih, Finset.coe_insert, Set.insert_eq, Set.compl_union, l.frame.inter,
          atomUp_sup]; rfl
    change Finset.univ.sup (fun j => atomUp e (l.frame.other j)) = _
    simp [h,atomUp_bot]
  size j := by
    have h := rk_sup_add_rk_inf (l.frame.other j) (l.frame.cell j)
    erw [l.frame.other_sup,l.frame.other_inf,rk_top_dual,rk_bot] at h
    change (atomUp e (l.frame.other j)).rk = rk (l.frame.cell j)
    linarith only [h,rk_atomUp e (l.frame.other j)]
  total := l.frame.sum_rk_cell.trans rk_top_dual

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Stitches.motif_partition (l : Stitches G (S.pred Mat.one)ᵒᵈ) (i) :
    (l.motif (atomUp e) i).Partition :=
  fun j => (l.pin j).lane_partition e i

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.Stitches.Based.motif
    {l : Stitches G (S.pred Mat.one)ᵒᵈ} {s} (h : l.Based s) (i) :
    (l.motif (atomUp e) i).Based s := by
  intro j a g hg
  show g • atomUp e ((l.pin j).frame _) = _
  rw [← atomUp_act,h j _ g hg]
  rfl

end Square
end OAI.NumberTheory.Langlands.BlochKato
