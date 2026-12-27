module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat LegTwist

/-! Mapping leg forests. -/

variable {C : Context} (W : WX C)

@[simp] theorem stamp_legCut (i : W.α) (a : W.I) (l : Cut W.L) :
    (W.stamp i).cut (legCut a l) =
      legCut (W.k i a) ⟨l.val i, l.prop i⟩ :=
  Subtype.ext (W.stamp_oneLeg ..)

theorem stamp_forestMap (i : W.α) (b : Bool) {E : Cut W.S → Prop} {E' : Cut Seam → Prop}
    (h : ∀ s, E s → E' ⟨s.val i, s.prop i⟩) :
    ForestMap (Mark b) (Edge E) (Mark b) (Edge E') (W.k i) (W.stamp i).cut where
  mark m := by
    cases m with
    | pin _ => rw [stamp_pinCut]; exact .pin _
    | leg _ h => rw [stamp_legCut]; exact .leg _ h
  edge m := by
    cases m with
    | seam _ k => rw [stamp_edgeCut]; exact .seam _ (h _ k)

namespace Step
variable {V W : WX C} (s : V.Step W)

@[simp] theorem tm_legCut (a : V.I) (l : Cut V.L) :
    s.tm.cut (legCut a l) =
      legCut (s.e a) ⟨s.leg l.val, fun j => l.prop (s.r j)⟩ :=
  Subtype.ext (s.tm_oneLeg ..)


theorem forestMap (b : Bool) {E : Cut V.S → Prop} {E' : Cut W.S → Prop}
    (h : ∀ d, E d → E' ⟨s.ctrl d.val, fun j => d.prop (s.r j)⟩) :
    ForestMap (Mark b) (Edge E) (Mark b) (Edge E') s.e s.tm.cut where
  mark m := by
    cases m with
    | pin _ => rw [tm_pinCut]; exact .pin _
    | leg _ h => rw [tm_legCut]; exact .leg _ h
  edge m := by
    cases m with
    | seam _ k => rw [tm_edgeCut]; exact .seam _ (h _ k)

end Step

namespace Limb
variable {W} (L M : W.Limb)
variable {b : Bool} {E : Cut W.S → Prop}

theorem forestMap (b : Bool) (E : Cut W.S → Prop) :
    ForestMap (Mark b) (Edge E) (Mark b) (Edge E) L.e L.step.tm.cut :=
  L.step.forestMap b (fun _ h => h)

theorem joinMap_cut₁ (e : M.wx.T) :
    ((L.joinMap M).right e).cut = L.step.tm.cut := rfl

theorem joinMap_cut₂ (d : L.wx.T) :
    ((L.joinMap M).left d).cut = M.step.tm.cut := rfl

theorem forest_join (hd : Disjoint (Set.range L.e) (Set.range M.e)) {ps qs}
    (hp : LegTwist.Forest b E ps) (hq : LegTwist.Forest b E qs) :
    LegTwist.Forest b E (ps.map L.step.tm.cut ++ qs.map M.step.tm.cut) :=
  hp.join hq (L.forestMap ..) (M.forestMap ..) hd

end Limb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
