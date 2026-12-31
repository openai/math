module
public import OAI.Geometry.PlaneColoring.Cover.TieSignatures
public import OAI.Geometry.PlaneColoring.Cover.Knot.Neighbors

/-!
# Stars and hairpins

Consider three knots in order. In the star case, their narrow pairs all
share the same color; in the hairpin case the pairs form a triangle.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover.Knot

variable {H : Cover} [H.ChainRules]

theorem star_tips (k : H.Knot) (s : Bool)
    (heq : k.pos s ↔ k.pos (!s)) :
    ∃ a b c d : Color, k.P = {a,b} ∧ k.R = {c,d} ∧
      H.narrow (k.tip s) = {a,c} ∧ H.narrow (k.tip (!s)) = {a,d} := by
  obtain ⟨a,b,c,d,t⟩ := k.table s
  by_cases hs : k.pos s
  · exact ⟨b,d,c,a,t.narrow,t.wide.trans (Finset.pair_comm _ _),t.pos hs,
      t.pos' (heq.mp hs)⟩
  · exact ⟨d,b,a,c,t.narrow.trans (Finset.pair_comm _ _),t.wide,t.neg hs,
      t.neg' (mt heq.mpr hs)⟩

theorem hairpin_tips (k : H.Knot) (s : Bool)
    (hne : k.pos s ↔ ¬k.pos (!s)) :
    ∃ a b c d : Color, k.P = {a,b} ∧ k.R = {c,d} ∧
      H.narrow (k.tip s) = {a,c} ∧ H.narrow (k.tip (!s)) = {b,c} := by
  obtain ⟨a,b,c,d,t⟩ := k.table s
  by_cases hs : k.pos s
  · exact ⟨b,d,c,a,t.narrow,t.wide.trans (Finset.pair_comm _ _),t.pos hs,
      t.neg' (hne.mp hs)⟩
  · exact ⟨d,b,a,c,t.narrow.trans (Finset.pair_comm _ _),t.wide,t.neg hs,
      t.pos' (not_not.mp (mt hne.mpr hs))⟩

variable [H.ArcRules] [H.TieRules]

theorem star {u k v : H.Knot} (h : u.Adj k) (h' : k.Adj v) (hne : u ≠ v)
    (heq : H.NPos u.x k.x ↔ H.NPos k.x v.x) :
    ∃ a b c d : Color, k.P = {a,b} ∧ k.R = {c,d} ∧
      u.P = {a,c} ∧ v.P = {a,d} := by
  rw [h.ntie.toCTie.npos_symm] at heq
  obtain ⟨s,rfl,rfl⟩ := k.nbr_pair h.symm h' hne
  unfold P at *
  simp only [nbr_x] at *
  exact k.star_tips s heq

theorem hairpin {u k v : H.Knot} (h : u.Adj k) (h' : k.Adj v) (hne : u ≠ v)
    (hflip : H.NPos u.x k.x ↔ ¬H.NPos k.x v.x) :
    ∃ a b c d : Color, k.P = {a,b} ∧ k.R = {c,d} ∧
      u.P = {a,c} ∧ v.P = {b,c} := by
  rw [h.ntie.toCTie.npos_symm] at hflip
  obtain ⟨s,rfl,rfl⟩ := k.nbr_pair h.symm h' hne
  unfold P at *
  simp only [nbr_x] at *
  exact k.hairpin_tips s hflip

end OAI.Geometry.PlaneColoring.Cover.Knot
