module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Slide.Samples
public import OAI.NumberTheory.Langlands.Tensor.Placement.Exterior

/-!
# Routing the exterior split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Slide

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
  (P : Pre O K s)
variable {α β γ : Type}

variable {ι R U : Type} [Fintype α] [Fintype ι] [Fintype R] [Fintype U]

def board (j : α → ι) (T : α → P.V) (z : s) : P.V :=
  ∑ a, P.t (sticker P z (j a)) (T a)

variable (x y : s) (j : α → ι) (T : α → P.V) (z : s)

abbrev Pattern (ι R : Type) := ι → ι → R → R → ℤ

/-- Add labels at x and y. -/
def garnish (wt : Pattern ι R) (e : α × ι × R × R) : P.V :=
  wt e.2.1 (j e.1) e.2.2.1 e.2.2.2 •
    P.t (sticker P x e.2.2.1) (sticker P y e.2.2.2)

def panel (wt : Pattern ι R) : P.V :=
  board P (fun e => e.2.1) (fun e => P.t (garnish P x y j wt e) (T e.1)) z

def turn (wt : Pattern ι R) : Pattern ι R := fun i k a b => wt i k b a

def elbow (C : ι → R → U → ℤ) : Pattern ι R :=
  fun i k a b => ∑ u, C i a u * C k b u

local notation "S" => sticker P
local notation "D" => cable P

private def node (e : α × ι × R × R) : P.V :=
  P.t (S z e.2.1) (P.t (P.t (S x e.2.2.1) (S y e.2.2.2)) (T e.1))

private lemma panel_sum (wt : Pattern ι R) :
    panel P x y j T z wt = ∑ e : α × ι × R × R,
      wt e.2.1 (j e.1) e.2.2.1 e.2.2.2 • node P x y T z e := by
  simp [panel, board, garnish, node]

lemma panel_turn (wt : Pattern ι R) :
    P.bill (panel P x y j T z (turn wt)) = P.bill (panel P y x j T z wt) := by
  have h : P.note (node P x y T z (R := R) (ι := ι)) =
      P.note (fun e => node P y x T z (e.1,e.2.1,e.2.2.2,e.2.2.1)) := by
    unfold node
    simp only [P.note_t, mul_comm]
  rw [panel_sum, panel_sum]
  apply Pre.bill_lin h
  intro _ _ _ f g e
  simp only [turn, map_sum, map_zsmul, e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro _ _
  apply Finset.sum_congr rfl; intro _ _
  exact Finset.sum_comm

lemma panel_split {d c : ℝ} (s : Tensor.Placement.Split ι d c) :
    P.bill (panel P x y j T z (elbow s.C) + panel P x y j T z (turn (elbow s.D))) =
      P.bill (board P j T z) * P.bill (∑ a : s.R, D x y a) := by
  classical
  have hw (i k) (a b : s.R) :
      elbow s.C i k a b + turn (elbow s.D) i k a b =
        if i = k ∧ a = b then 1 else 0 := by
    rw [← s.identity]
    simp [elbow, turn, mul_comm]
  rw [panel_sum, panel_sum, ← Finset.sum_add_distrib]
  simp only [← add_smul, hw, Fintype.sum_prod_type, ite_smul, one_smul, zero_smul]
  have hs (a : α) :
      (∑ i, ∑ r : s.R, ∑ b, if i = j a ∧ r = b then node P x y T z (a,i,r,b) else 0) =
        ∑ r : s.R, node P x y T z (a,j a,r,r) := by
    rw [Fintype.sum_eq_single (j a)]
    · simp
    · intro i hi; simp [hi]
  simp_rw [hs]
  rw [← P.bill_t]
  have h : P.note (fun e : α × s.R => node P x y T z (e.1,j e.1,e.2,e.2)) =
      P.note (fun e => P.t (P.t (S z (j e.1)) (T e.1)) (D x y e.2)) := by
    simp only [node, cable, P.note_t]
    ac_rfl
  apply Pre.bill_lin h
  intro _ _ _ f g e
  have ee (a) (r) := e (a,r)
  dsimp at ee
  simp [board, ee]
  exact Finset.sum_comm


lemma panel_bound (C : ι → R → U → ℤ) (w : s) :
    P.bill (panel P x y j T z (elbow C)) ≤
      P.bill (∑ u : U, D w z u) *
      P.bill (∑ b : R, D y w b) *
      P.bill (∑ a : R, D x z a) *
      P.bill (∑ i : ι, S z i) * P.bill (board P j T w) := by
  let E := α × ι × R × R × U
  let o (e : E) := e.1
  let i (e : E) := e.2.1
  let a (e : E) := e.2.2.1
  let b (e : E) := e.2.2.2.1
  let u (e : E) := e.2.2.2.2
  let k := j ∘ o
  let f (e) := C (i e) (a e) (u e)
  let g (e) := C (k e) (b e) (u e)
  let N (e) := node P x y T z (o e, i e, a e, b e)
  let F (e) := f e • g e • N e
  let G (e) := P.t (P.t (P.t (P.t (D w z (u e)) (D y w (b e))) (D x z (a e))) (S z (i e)))
    (P.t (S w (k e)) (T (o e)))
  have eq : panel P x y j T z (elbow C) = ∑ e, F e := by
    simp only [panel_sum, elbow, E, Fintype.sum_prod_type, Finset.sum_smul, mul_smul]
    rfl
  rw [eq]
  refine le_trans (b := P.bill (∑ e, G e)) (sum_bill_le P ?_) ?_
  · have hf : ink P f ≤ pin P z (fun e => (i e, a e, u e)) := by
      apply ink_le
      simp only [Prod.mk.injEq]; rintro _ _ ⟨h1,h2,h3⟩; unfold f; rw [h1,h2,h3]
    have hg : ink P g ≤ pin P w (fun e => (k e, b e, u e)) := by
      apply ink_le
      simp only [Prod.mk.injEq]; rintro _ _ ⟨h1,h2,h3⟩; unfold g; rw [h1,h2,h3]
    unfold F
    rw [note_ink, note_ink]
    refine (Pre.Doc.mul_mono hf (Pre.Doc.mul_mono hg le_rfl)).trans_eq ?_
    unfold G N node
    simp only [cable, P.note_t, pin_pair]
    have hi := (pin_copy P z i).symm
    unfold pin at *
    conv_rhs => rw [hi]
    ac_rfl
  · simp only [← P.bill_t]
    apply le_of_eq
    apply congrArg
    simp only [E, Fintype.sum_prod_type, board, map_sum, LinearMap.sum_apply]
    rfl

lemma panel_lives (wt : Pattern ι R) {p}
    (hx : x.val ∈ p) (hy : y.val ∈ p) (hz : z.val ∈ p) (h : ∀ a, P.Lives p (T a)) :
    P.Lives p (panel P x y j T z wt) := by
  unfold panel board
  apply Pre.Lives.sum
  intro e _
  refine (lives_sticker P _ _ hz).t (Pre.Lives.t ?_ (h _))
  unfold garnish
  rw [← Int.cast_smul_eq_zsmul K]
  exact ((lives_sticker P _ _ hx).t (lives_sticker P _ _ hy)).smul _

end Slide
end OAI.NumberTheory.Langlands.BlochKato.Price
