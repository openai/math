module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Leg
import OAI.NumberTheory.Langlands.Port.TensorLaws
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Placing a cut on two ports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Badge

open NumberTheory.Langlands

open scoped Ac
open Filter

variable {W : Ac.{0}} [Tensor W]

open Port

variable (S : WireSys W) {X Y X' Y' X'' Y'' : W}

def seat (p : Port X X') (q : Port Y Y') : S.pred (X ⊗ₒ Y) → S.pred (X' ⊗ₒ Y') :=
  S.ten.port (p.tensor q)

variable (p : Port X X') (q : Port Y Y') (A B : S.pred (X ⊗ₒ Y))

lemma seat_refl : seat S (.refl X) (.refl Y) A = A := by simp [seat]

lemma seat_iso (e : IsoA X X') (d : IsoA Y Y') :
    seat S (.ofIso e) (.ofIso d) A = S.map (e.hom ⊗ₐ d.hom) A := by
  rw [seat, ← ofIso_tensor, S.ten.port_ofIso]
  rfl

lemma seat_seat (p' : Port X' X'') (q' : Port Y' Y'') :
    seat S p' q' (seat S p q A) = seat S (p.trans p') (q.trans q') A := by
  unfold seat
  rw [← S.ten.port_trans, tensor_trans_tensor]

lemma rk_seat (mx : S.mass X = 1) (my : S.mass Y = 1)
    (mx' : S.mass X' = 1) (my' : S.mass Y' = 1) :
    rk (seat S p q A) = rk A :=
  rk_port_one _ (by simp [mx, my]) (by simp [mx', my']) _

lemma dist_seat (mx : S.mass X = 1) (my : S.mass Y = 1)
    (mx' : S.mass X' = 1) (my' : S.mass Y' = 1) :
    dist (seat S p q A) (seat S p q B) = dist A B :=
  dist_port_one _ (by simp [mx, my]) (by simp [mx', my']) _ _

def row (p : Port X X') : S.pred (X ⊗ₒ Y) → S.pred (X' ⊗ₒ Y) :=
  seat S p (.refl Y)

lemma row_refl : row S (.refl X) A = A := seat_refl ..

lemma row_iso (e : IsoA X X') :
    row S (.ofIso e) A = S.map (e.hom ▷ₐ Y) A :=
  seat_iso S A e (.refl Y)

lemma row_mono : Monotone (row S (Y := Y) p) := S.ten.port_mono _

lemma row_cyl (C : S.pred X) :
    row S p (S.ten.cyl Y C) = S.ten.cyl Y (S.ten.port p C) :=
  port_cyl ..

lemma row_row (p' : Port X' X'') :
    row S p' (row S p A) = row S (p.trans p') A := by
  unfold row; rw [seat_seat, refl_trans]

lemma rk_row (mx : S.mass X = 1) (my : S.mass Y = 1) (mx' : S.mass X' = 1) :
    rk (row S p A) = rk A :=
  rk_seat S _ _ _ mx my mx' my

lemma dist_row (mx : S.mass X = 1) (my : S.mass Y = 1) (mx' : S.mass X' = 1) :
    dist (row S p A) (row S p B) = dist A B :=
  dist_seat S _ _ _ _ mx my mx' my

lemma row_inl_iso (e : IsoA X X') (Z : W) :
    row S (.ofIso (e.tensor (.refl Z))) (row S (.inl ..) A) =
      row S (.inl ..) (row S (.ofIso e) A) := by
  rw [row_row, row_row, ofIso_tensor, inl_trans_tensor]

/-- Comparison changing only row host. -/
def Seam (δ : ℝ) (A : S.pred (X ⊗ₒ Y)) (B : S.pred (X' ⊗ₒ Y)) : Prop :=
  ∃ Z, S.mass Z = 1 ∧ ∃ (p : Port X Z) (q : Port X' Z),
    dist (row S p A) (row S q B) ≤ δ

variable {S} {δ δ' : ℝ} {A}

lemma Seam.weaken {C : S.pred (X' ⊗ₒ Y)} (h : Seam S δ A C) (g : δ ≤ δ') :
    Seam S δ' A C := by
  obtain ⟨Z, m, p, q, a⟩ := h; exact ⟨Z, m, p, q, a.trans g⟩

lemma Seam.of_row {Z : W} {C : S.pred (X' ⊗ₒ Y)} {p : Port X Z} {q : Port X' Z}
    (h : Seam S δ (row S p A) (row S q C)) : Seam S δ A C := by
  obtain ⟨T, m, a, b, g⟩ := h
  rw [row_row, row_row] at g
  exact ⟨_, m, _, _, g⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Badge
