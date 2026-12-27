module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Arc

/-! Comparison with arc calculus. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Lens

open P2 Rect Arc

variable {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C] [Preadditive C]

variable [Flexible P]
variable {V : Arc P ⥤ C} (hV : Arced 0 V)
variable {S : Lens P} {a b p : P}

/-- Read for a functor on arcs (notation aid). -/
abbrev arcRead (S : Lens P) (V : Arc P ⥤ C) (p : P) :
    V.obj (sec p) ⟶ V.obj (sec S.top) :=
  S.read (secs P ⋙ V) p

include hV

/-- A common evaluation comparison. -/
lemma read_eval {k : a ≤ b} (hp : p ≤ b) (g : S.top ≤ b)
    (h : S.Fits b) (e : b - S.depth ≤ a) :
    S.arcRead V p ≫ V.go (sec_le_slot.mpr g) = V.go
      (show sec p ≤ slot a b k from hp) := by
  have z : V.go (secLE (sub_le_self b S.nonneg)) ≫ V.go (evalLE k) = 0 := by
    rw [V.go_go, V.go_via _ (secLE e) ((secLE k).trans (evalLE k)), hV.eval_zero, comp_zero]
  rw [V.go_via _ (secLE g) (evalLE k), V.go_via (sec b) (secLE hp) (evalLE k)]
  exact factor hV.binary h hp g _ z

omit [Flexible P] in
lemma eval_isIso (h : S.Fits b) (g : S.top ≤ b) :
    IsIso (V.go (show sec S.top ≤ slot _ b (sub_le_self b S.nonneg) from g)) := by
  have t := h.tile g
  rw [V.go_via _ (evalLE t.ab) t.shift]
  have := hV.excision t
  have := hV.eval_iso t.ab (by simp)
  infer_instance

omit hV [Flexible P] in
lemma Matches.tile (h : S.Matches b) :
    Tile (b-S.depth) b ((S.top ⊔ b)-S.depth) (S.top ⊔ b) := by
  have e : ((S.top ⊔ b)-b) ⊓ S.depth = 0 := by
    rw [sup_sub, sub_self]
    exact h.reverse
  constructor
  · rw [← sub_eq_zero, inf_sub, sub_sub_sub_cancel_right, sub_sub_cancel, inf_comm, e]
  · rw [eq_comm, ← sub_eq_zero, sub_sup, sub_sub_cancel, e]

/-- Identification with the arc slot, via a common evaluation. -/
def slotIso (h : S.Matches b) :
    V.obj (sec S.top) ≅ V.obj (slot _ b (sub_le_self b S.nonneg)) := by
  have hfit : S.Fits (S.top ⊔ b) := S.fits_top.sup h.fits
  have := eval_isIso hV hfit le_sup_left
  have := hV.excision h.tile
  exact asIso (V.go (sec_le_slot.mpr le_sup_left)) ≪≫ (asIso (V.go h.tile.shift)).symm

omit [Flexible P] in
lemma slotIso_hom (h : S.Matches b) :
    (slotIso hV h).hom ≫ V.go h.tile.shift = V.go (sec_le_slot.mpr le_sup_left) := by
  have := hV.excision h.tile
  simp [slotIso]

@[reassoc]
lemma read_slotIso (h : S.Matches b) (g : p ≤ b) :
    S.arcRead V p ≫ (slotIso hV h).hom = V.go (sec_le_slot.mpr g) := by
  have := hV.excision h.tile
  rw [← cancel_mono (V.go h.tile.shift), Category.assoc, slotIso_hom, V.go_go]
  exact read_eval hV (g.trans le_sup_right) le_sup_left (S.fits_top.sup h.fits) le_rfl

end BSD.P3.Lens

end OAI.NumberTheory.BirchSwinnertonDyer
