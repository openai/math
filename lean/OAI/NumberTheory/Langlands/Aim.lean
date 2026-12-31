module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking
public import OAI.NumberTheory.Langlands.ED.Shape

/-!
# Aiming at a tensor with a framed point
-/

noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.ED
@[expose] public section

variable {d e E : Type} [AddCommGroup E] [Module ℚ E]
  (v : (d → GaussRat) →ₗ[ℚ] E) (w : (e → GaussRat) →ₗ[ℚ] E)

/-- Combine projections of row spaces at a split. -/
def rowJoin : (d ⊕ e → GaussRat) →ₗ[ℚ] E where
  toFun x := v (x ∘ Sum.inl) + w (x ∘ Sum.inr)
  map_add' x y := by
    change v (x ∘ Sum.inl + y ∘ Sum.inl) + w (x ∘ Sum.inr + y ∘ Sum.inr) = _
    rw [map_add, map_add]
    abel
  map_smul' q x := by
    change v (q • (x ∘ Sum.inl)) + w (q • (x ∘ Sum.inr)) =
      q • (v _ + w _)
    rw [map_smul, map_smul, smul_add]

@[simp]
lemma rowJoin_left (x) : rowJoin v w (leftRow x) = v x := by
  change v x + w 0 = _
  rw [map_zero, add_zero]

@[simp]
lemma rowJoin_right (x) : rowJoin v w (rightRow x) = w x := by
  change v 0 + w x = _
  rw [map_zero, zero_add]

/-- Shape for moving backwards on one track, forwards on the other. -/
def shapeDiff (a : Shape d) (b : Shape e) : Shape (d ⊕ e) :=
  Square.map (rightRowMap ..) b - Square.map (leftRowMap ..) a

lemma shapeWidth_diff (a : Shape d) (b : Shape e) :
    shapeWidth (shapeDiff a b) = (-shapeWidth a).sum (shapeWidth b) := by
  rw [shapeDiff, map_sub, shapeWidth_right, shapeWidth_left, ← Width.sum_sub, zero_sub, sub_zero]

lemma rowJoin_diff (a : Shape d) (b : Shape e) :
    Square.map (rowJoin v w) (shapeDiff a b) = Square.map w b - Square.map v a := by
  have hl : rowJoin v w ∘ₗ leftRowMap d e = v := LinearMap.ext (rowJoin_left v w)
  have hr : rowJoin v w ∘ₗ rightRowMap d e = w := LinearMap.ext (rowJoin_right v w)
  rw [shapeDiff, map_sub, ← LinearMap.comp_apply, ← Square.map_comp, hr,
    ← LinearMap.comp_apply _ (Square.map _), ← Square.map_comp, hl]

end
end OAI.NumberTheory.Langlands.ED

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align
open FundamentalCurve Forms Pairing ED
@[expose] public section

variable [Division] {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n} (m : Marking K b)
variable {d e : Type} [Fintype d] [Fintype e]

/-- Raw point per row representing the frame. -/
def Represents (K : Kit k) (b : Bunch K.G.Z n) (p : Framed k d (K.A b))
    (v : (d → GaussRat) →ₗ[ℚ] K.Raw b) : Prop :=
  ∀ x, K.total b (v x) = p.phi x

/-- A shape represents a target tensor on a given frame, to within the stated error. -/
def Aim (p : Framed k d (K.A b)) (a : Shape d) (t : K.T n) (δ : ℝ) : Prop :=
  ∃ v, Represents K b p v ∧ dist (m.mark (Square.map v a)) (m.goal t) ≤ δ

variable {m} {p : Framed k d (K.A b)} {q : Framed k e (K.A b)}
  {j : Framed k (d ⊕ e) (K.A b)}

lemma Represents.join {v w} (hv : Represents K b p v) (hw : Represents K b q w)
    (hj : j.Splits p q) : Represents K b j (rowJoin v w) := by
  intro x
  change K.total b (v (x ∘ Sum.inl) + w (x ∘ Sum.inr)) = _
  rw [map_add, hv, hw, ← hj.phi]
  congr 1
  funext i
  cases i <;> rfl

lemma Aim.diff {a a' t t' δ δ'} (h : Aim m p a t δ) (h' : Aim m q a' t' δ')
    (hj : j.Splits p q) :
    Aim m j (shapeDiff a a') (t'-t) (δ'+δ) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨w, hw, h'⟩ := h'
  refine ⟨_, hv.join hw hj, ?_⟩
  rw [rowJoin_diff, map_sub, map_sub]
  exact (dist_sub_sub_le ..).trans (add_le_add h' h)

lemma Aim.lift {t δ} (f : Signed d) (h : Aim m p f.shape t δ) :
    ∃ x, dist (m.mark x) (m.goal t) ≤ δ ∧
      Phi.LiftOf (K.total b) x ((p.pathSystem 0 f.rise).term - (p.pathSystem 0 f.fall).term) := by
  obtain ⟨v, hv, hd⟩ := h
  exact ⟨_, hd, p.liftOf_signed _ v hv _⟩

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
