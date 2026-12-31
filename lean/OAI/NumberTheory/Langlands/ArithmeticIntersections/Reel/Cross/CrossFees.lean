module

public import OAI.NumberTheory.Langlands.CellCoord
import OAI.NumberTheory.Langlands.CForm.CDiagonal

/-!
# Cell crossings and relative fees
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open LForm Filter Set
open scoped Ac ENNReal

namespace Cross

open CategoryTheory.Langlands Geometry.Langlands

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C] [LocalCore C]
    [SemTensor C] [TailTensor C] [GenericKit.{0}]
    {P : FG C} {L M N : LForm P} {A B : Row (FB C)}

section
omit [LocalCore C] [SemTensor C] [TailTensor C]

def merge (x : Cell L) (y : Cell M) : Cell (L ⊔ M) :=
  Cell.project (short_diag P).epic (Cell.sum x y)

def pinch (x : Cell L) (y : Cell M) : Cell (L ⊓ M) :=
  Cell.restrict (short_diag P).monic (Cell.sum x y)

@[simp]
lemma val_merge (x : Cell L) (y : Cell M) :
    (merge x y).val = x.val ⊔ y.val :=
  CForm.diagonal_join ..

@[simp]
lemma val_pinch (x : Cell L) (y : Cell M) :
    (pinch x y).val = x.val ⊓ y.val :=
  CForm.diagonal_meet ..

def fee (x : Cell L) (y : Cell M) := rk (merge x y) - rk y

open EBT (egap egap_chain egap_triangle egap_sup)

lemma finite (x x' : Cell L) (y y' : Cell M) (h : egap x.val y.val ≠ ∞) :
    egap x'.val y'.val ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨x'.finite x,
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h,y.finite y'⟩) (egap_triangle ..)⟩) (egap_triangle ..)

private lemma via (x : Cell L) (y : Cell M) (h : egap x.val y.val ≠ ∞)
    {t : Cell (L ⊔ M)} {b : Cell M} (up : merge x y ≤ t) (lo : b ≤ y) :
    (egap t.val b.val).toReal =
      rk t - rk b + ((egap x.val y.val).toReal - fee x y) := by
  have e : y.val ≤ (merge x y).val := by simp
  have s : egap (merge x y).val y.val = egap x.val y.val := by simp
  rw [egap_chain (show b.val ≤ y.val from lo) (le_trans e up),
    egap_chain e (show (merge x y).val ≤ t.val from up), s,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨t.finite _,h⟩) (y.finite b),
    ENNReal.toReal_add (t.finite _) h, ← EBT.Cell.gap_eq, ← EBT.Cell.gap_eq y b]
  rw [gap, inf_eq_right.mpr up, gap, inf_eq_right.mpr lo, fee]
  ring

lemma fee_delta (x x' : Cell L) (y y' : Cell M) (h : egap x.val y.val ≠ ∞) :
    (egap x'.val y'.val).toReal = fee x' y' + ((egap x.val y.val).toReal - fee x y) := by
  let t := merge x y ⊔ merge x' y'
  let b := y ⊓ y'
  have r := via x y h (t := t) (b := b) le_sup_left inf_le_left
  rw [via x' y' (finite _ _ _ _ h) (t := t) (b := b) le_sup_right inf_le_right] at r
  linarith

/-- Cost agrees up to the cost at origins whenever finite. -/
lemma fee_egap (x : Cell L) (y : Cell M)
    (h : egap (Finish.mk L) (Finish.mk M) ≠ ∞) :
    (egap x.val y.val).toReal = fee x y + (egap (Finish.mk L) (Finish.mk M)).toReal := by
  have z : merge (0 : Cell L) (0 : Cell M) = 0 := by simp [merge]
  simpa [fee,z] using fee_delta 0 x 0 y h

end

variable {Q : FG C} {D : LForm Q}

omit [LocalCore C] [SemTensor C] [TailTensor C] in
lemma rk_eq (h : L = M) {x : Cell L} {y : Cell M} (e : x.val = y.val) : rk x = rk y := by
  cases h
  rw [EBT.Cell.ext e]

variable [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]

lemma rk_tensor (q : 0 < len (FG C) Q) (p : 0 < len (FG C) P)
    (b : Cell D) (x : Cell L) :
    rk (Cell.tensor b x) = len (FG C) P * rk b + len (FG C) Q * rk x := by
  obtain ⟨B,⟨a⟩⟩ := exists_coord D q
  obtain ⟨A,⟨c⟩⟩ := exists_coord L p
  obtain ⟨u,rfl⟩ := a.place.surjective b
  obtain ⟨v,rfl⟩ := c.place.surjective x
  let t : Coord (D.tensor L) (B * A) := ⟨a.toChart.tensor c.toChart⟩
  have e : Cell.tensor (a.place u) (c.place v) = t.place ((FB.system C).mul u v) := by
    apply EBT.Cell.ext
    rw [Cell.val_tensor, Coord.val_place, Coord.val_place, Coord.val_place, Row.val_asCell_mul]
    exact CForm.tensor_reframe ..
  rw [e,t.rk_place,a.rk_place,c.rk_place,a.len_eq_dim,c.len_eq_dim,LMS.rk_mul,Row.dim_mul]
  ring

lemma fee_tensor (q : 0 < len (FG C) Q) (p : 0 < len (FG C) P)
    (b : Cell D) (x : Cell L) (y : Cell M) :
    fee (Cell.tensor b x) (Cell.tensor b y) = len (FG C) Q * fee x y := by
  have r : rk (Cell.tensor b (merge x y)) = rk (merge (Cell.tensor b x) (Cell.tensor b y)) :=
    rk_eq (LForm.tensor_sup ..) (by simp [CForm.tensor_sup])
  rw [fee,fee,← r,rk_tensor q p,rk_tensor q p]
  ring

end Cross

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
