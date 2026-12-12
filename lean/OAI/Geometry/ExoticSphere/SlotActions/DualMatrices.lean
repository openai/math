import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions

/-!
Opposite orientations give dual two-dimensional actions. The cup and cap determine a rank-one
operator.
-/

/-! Both orientations coupled as duals. The identities for the rank-one cup-cap witness, and the
discriminant identity. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotActions.DualMatrices
open AnnularWords
open AnnularWords.Word
open Skein.EnhancedSewing

def pair (e : Bool) : Word .bare := (letter e).append (letter (!e))

def line (e) : BasisIndex ≃ (letter e).cols where
  toFun i _ := i
  invFun x := x (0 : Fin 1)
  left_inv _ := rfl
  right_inv x := by
    funext i
    exact congrArg x (Subsingleton.elim (0 : Fin 1) i)

def lines (e) : (BasisIndex × BasisIndex) ≃ (pair e).cols :=
  ((line e).prodCongr (line (!e))).trans (Fin.appendEquiv _ _)

lemma lines_def (e i j) :
    lines e (i, j) = Fin.append (line e i) (line (!e) j) := rfl

def square (e) : RepHom (letter e) (letter e) ≃ₐ[ℂ] Mat2 :=
  Matrix.reindexAlgEquiv _ _ (line e).symm

lemma square_app (e) (A : RepHom (letter e) (letter e)) (i j) :
    square e A i j = A (line e i) (line e j) := rfl

def wire (g : GL₂) (e : Bool) := cond e g.val g.inv.transpose

lemma square_act (g e) : square e (act (letter e) g) = wire g e := by
  ext i j
  rw [square_app, act, Matrix.of_apply]
  change (∏ _ : Fin 1, if e then g.val i j else g.inv j i) = _
  cases e <;> simp [wire]

lemma wire_l (g : GL₂) (e : Bool) :
    wire g e * (wire g (!e)).transpose = 1 := by
  cases e
  · change g.inv.transpose * g.val.transpose = 1
    rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]
  · change g.val * g.inv.transpose.transpose = 1
    rw [Matrix.transpose_transpose, g.val_inv]

lemma wire_r (g : GL₂) (e : Bool) :
    (wire g e).transpose * wire g (!e) = 1 := by
  rw [mul_eq_one_comm]
  simpa only [Bool.not_not] using wire_l g (!e)

lemma act_pair (g e i j k l) :
    act (pair e) g (lines e (i, k)) (lines e (j, l)) =
      wire g e i j * wire g (!e) k l := by
  rw [act, Matrix.of_apply]
  erw [Fin.prod_univ_two]
  change (if e then g.val i j else g.inv j i) *
    (if !e then g.val k l else g.inv l k) = _
  cases e <;> rfl

abbrev Vacancy := (@Word.nil .bare).cols

def star : Vacancy := Fin.elim0

local instance : Unique Vacancy where
  default := star
  uniq _ := funext fun a => Fin.elim0 a

lemma blank_act (g) : act (Word.nil (h := .bare)) g = 1 := by
  ext i j
  rw [act, Matrix.of_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim (α := Vacancy) _ _)]
  exact Fin.prod_univ_zero _

def bow (e : Bool) : RepHom Word.nil (pair e) :=
  Matrix.of fun i _ =>
    if ((lines e).symm i).1 = ((lines e).symm i).2 then 1 else 0

def loop (e : Bool) : RepHom (pair e) Word.nil :=
  (bow e).transpose

lemma bow_app (e i j k) : bow e (lines e (i, j)) k = if i = j then 1 else 0 := by
  simp [bow]

lemma loop_app (e i j k) : loop e k (lines e (i, j)) = if i = j then 1 else 0 :=
  bow_app e i j k

lemma mul_bow {α : Type} (e : Bool) (A : Matrix α (pair e).cols ℂ) (x y) :
    (A * bow e) x y = ∑ i, A x (lines e (i, i)) := by
  rw [Matrix.mul_apply, ← (lines e).sum_comp, Fintype.sum_prod_type]
  simp [bow_app]

lemma loop_mul {α : Type} (e : Bool) (A : Matrix (pair e).cols α ℂ) (x y) :
    (loop e * A) x y = ∑ i, A (lines e (i, i)) y := by
  rw [Matrix.mul_apply, ← (lines e).sum_comp, Fintype.sum_prod_type]
  simp [loop_app]

lemma bow_intertwines (e : Bool) : Intertwines _ _ (bow e) := by
  intro g
  rw [blank_act, Matrix.mul_one]
  ext x y
  obtain ⟨⟨i, j⟩, rfl⟩ := (lines e).surjective x
  rw [bow_app, mul_bow]
  simp only [act_pair]
  change _ = (wire g e * (wire g (!e)).transpose) i j
  rw [wire_l, Matrix.one_apply]

lemma loop_intertwines (e : Bool) : Intertwines _ _ (loop e) := by
  intro g
  rw [blank_act, Matrix.one_mul]
  ext x y
  obtain ⟨⟨i, j⟩, rfl⟩ := (lines e).surjective y
  rw [loop_app, loop_mul]
  simp only [act_pair]
  change ((wire g e).transpose * wire g (!e)) i j = _
  rw [wire_r, Matrix.one_apply]

lemma span {x y : Word .bare} (f : RepHom x y) (h : Intertwines x y f) :
    MatrixCoefficient x y (fun _ => f) where
  regular i j := Regular.algebraMap_mem (f i j)
  conjugation_equivariant g _ := h g
  scale_invariant _ _ _ _ _ := rfl

lemma loop_bow (e : Bool) : loop e * bow e = 1 + 1 := by
  ext i j
  rw [mul_bow, Matrix.add_apply, Matrix.one_apply, ite_eq_left (Subsingleton.elim
        (α := Vacancy) ..)]
  norm_num [loop_app]

lemma via_vac {X Y : Type}
    (A : Matrix X Vacancy ℂ) (B : Matrix Vacancy Y ℂ) (x y) :
    (A*B) x y = A x star * B star y := by
  rw [Matrix.mul_apply, Fintype.sum_unique]; rfl

variable {e : Bool}

def Left (X : RepHom (pair e) (pair e)) (A : Mat2) :=
  ∀ i j k l, X (lines e (i, k)) (lines e (j, l)) = A i j * (1 : Mat2) k l

def Right (Y : RepHom (pair e) (pair e)) (A : Mat2) :=
  ∀ i j k l, Y (lines e (i, k)) (lines e (j, l)) = (1 : Mat2) i j * A k l

variable {X Y : RepHom (pair e) (pair e)} {A : Mat2}

lemma Left.mul_bow (h : Left X A) (i k v) :
    (X * bow e) (lines e (i, k)) v = A i k := by
  rw [DualMatrices.mul_bow]
  simp only [h _ _ _ _, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma Left.loop_mul (h : Left X A) (v j l) :
    (loop e * X) v (lines e (j, l)) = A l j := by
  rw [DualMatrices.loop_mul]
  simp only [h _ _ _ _, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma Left.touches (h : Left X A) (zero : A.trace = 0) :
    loop e * (X * bow e) = 0 := by
  ext i j
  rw [DualMatrices.loop_mul, Matrix.zero_apply]
  simp only [h.mul_bow]
  exact zero

lemma Left.boxes (h : Left X A) (g : Right Y A.transpose) (zero : A.trace = 0) :
    X * (bow e * loop e) + bow e * loop e * X = X + Y := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (bow e)]
  ext x y
  obtain ⟨⟨i, k⟩, rfl⟩ := (lines e).surjective x
  obtain ⟨⟨j, l⟩, rfl⟩ := (lines e).surjective y
  rw [Matrix.add_apply, Matrix.add_apply, via_vac, via_vac,
    h.mul_bow, h.loop_mul, bow_app, loop_app, h _ _ _ _, g _ _ _ _, Matrix.transpose_apply,
    Matrix.one_apply, Matrix.one_apply]
  rw [Matrix.trace_fin_two] at zero
  have r : A 0 0 = -A 1 1 := eq_neg_of_add_eq_zero_left zero
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [r]

def cross (g : GL₂) (e : Bool) := cond e g.val g.val.transpose

lemma cross_pair (g : GL₂) (e : Bool) :
    cross g (!e) = (cross g e).transpose := by cases e <;> rfl

lemma cross_inverse (g : GL₂) :
    wire g false * cross g false = 1 := by
  change g.inv.transpose * g.val.transpose = 1
  rw [← Matrix.transpose_mul, g.val_inv, Matrix.transpose_one]

def scaledCrossing (g : GL₂) (e : Bool) :=
  g.inv.trace • cross g e

lemma localize_trace (g e) : (scaledCrossing g e).trace = traceProduct g := by
  cases e <;> simp [scaledCrossing, cross, traceProduct, mul_comm]

lemma trace_adjugate (A : Mat2) : A.adjugate.trace = A.trace := by
  simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, add_comm]

lemma det_inv_trace (g : GL₂) :
    g.val.det * g.inv.trace = g.val.trace := by
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← trace_adjugate g.val]
  congr 1
  rw [← mul_one g.inv, ← Matrix.mul_smul, ← Matrix.mul_adjugate,
    ← mul_assoc, g.inv_val, one_mul]

lemma localize_det (g e) : (scaledCrossing g e).det = traceProduct g := by
  have c : (cross g e).det = g.val.det := by cases e <;> simp [cross]
  rw [scaledCrossing, Matrix.det_smul, c, traceProduct, ← det_inv_trace]
  simp only [BasisIndex, Fintype.card_fin]
  ring

lemma square_balance (A : Mat2) :
    (2 * A - A.trace • 1)^2 = (A.trace^2 - 4*A.det) • (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, two_mul, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

def tracelessPart (g : GL₂) (e : Bool) :=
  2 * scaledCrossing g e - traceProduct g • (1 : Mat2)

lemma tracelessPart_trace (g e) : (tracelessPart g e).trace = 0 := by
  rw [tracelessPart, two_mul, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, localize_trace]
  simp only [smul_eq_mul, BasisIndex, Fintype.card_fin]
  push_cast
  ring

lemma tracelessPart_sq (g e) :
    (tracelessPart g e)^2 = (traceProduct g * (traceProduct g - 4)) • 1 := by
  have h := square_balance (scaledCrossing g e)
  rw [localize_trace, localize_det] at h
  rw [tracelessPart, h]
  congr 1
  ring

lemma tracelessPart_pair (g e) : tracelessPart g (!e) = (tracelessPart g e).transpose := by
  simp [tracelessPart, two_mul, scaledCrossing, cross_pair]

end SlotActions.DualMatrices

end

end OAI.Geometry.ExoticSphere
