module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Mix.Split
public import OAI.NumberTheory.BSD.RADCOM.Mix.Joint

/-!
# Preliminary stage of construction

Pencil laws with marker identification; no literal action yet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords] {a : ℕ}
    (M : Mix T W a)

class Preliminary : Prop extends M.Laws, M.Linear where
  front (b) : Frame.Valid b → M.pen b.front = W.marker T b.mark

theorem preliminary [M.Core] : M.Preliminary where
  front _ h := M.pen_marker h.apart.left rfl

variable [M.Preliminary]

lemma pen_front {b} : Frame.Valid b → M.pen b.front = W.marker T b.mark :=
  Preliminary.front (M := M) b

/-- Use strict marker identification to upgrade to a product with the marker pen. -/
lemma product_marker {b} (hb : Frame.Valid b) :
    (M.pen b).Product (W.marker T b.mark) (M.pen b.rear) := by
  rw [← M.pen_front hb]; exact M.product_split hb

end OAI.NumberTheory.BSD.RADCOM.Mix
