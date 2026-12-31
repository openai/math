module

public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Depth
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! # Assembly of a batch -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

open NumberTheory.Langlands

variable {S F K : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [Field F] [Field K]
    {a : S} {g : Price S F}
open scoped RealInnerProductSpace
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

variable [DecidableEq I] [VolXAPI]

private def castLetters {J A B : Type} (e : (J → A) ≃ B) :
    (J → I → A) ≃ (I → B) where
  toFun f i := e (fun j ↦ f j i)
  invFun f j i := e.symm (f i) j
  left_inv := by intro; ext; simp
  right_inv := by intro; ext; simp

private lemma copies (geo : Geo a g) (y : I → S) (n k : ℕ)
    (σ : Equiv.Perm I) (t : ℝ) :
    cost a g (Format.pi fun _ : Fin (2^k) ↦ slots (Letter n) y)
      (Equiv.arrowCongr (.refl _) (shuffle n σ)) t =
      cost a g (slots (Tape (2^(2*n+k))) y) (roll _ σ) t := by
  let e : (Fin (2^k) → Letter n) ≃ Tape (2^(2*n+k)) :=
    Fintype.equivOfCardEq (by
      simp [Letter,Tape,pow_add,pow_mul 2 2 n]
      rw [← pow_mul])
  refine cost_eqv geo (castLetters e) ?_ (by intro; rfl) _
  intro s i j
  simp [castLetters,funext_iff]

  exact ⟨fun h x i hi ↦ h i hi x, fun h i hi x ↦ h x i hi⟩

variable [ScoreAPI] {q : Price S K} (f : K →+* F)
    (geo : Geo a g) (gq : Geo a q)
    (over : q = g.over f) (hom : g.Homogeneous)
    {r : ℝ} (hr : 0 < r)
include geo gq over hom hr in
private lemma scaled (y : I → S) (j : ℕ) (σ : Equiv.Perm I) (t : ℝ) :
    cost a q (slots (Tape (2^j)) (r • y)) (roll _ σ) (r * root j * t) =
      r * root j * pressure a g y j σ t := by
  rw [pressure, mul_assoc r (root j), mul_assoc r (root j),
    mul_div_cancel₀ _ (root_pos j).ne', ← cost_scale f geo gq over hom hr]
  simp [slots,Format.map_pi,Format.map_single]

omit [VolXAPI] [ScoreAPI] in
private lemma gate_shuffle [CharZero K] {n : ℕ} {D C : Type}
    (X : Tri K (Word n I) D C) (σ : Equiv.Perm I) :
    X.gate (move n σ) = X.move (shuffle n σ) := by
  ext ij k
  · rcases ij with ⟨i,j⟩
    simp [Tri.gate,move,Tri.move,Tri.reindex,Tri.row,MatIso.ofEquiv,shuffle,
      MatIso.refl, MatIso.ofInverse, Matrix.one_apply,← Equiv.symm_apply_eq, apply_ite]
  · rfl

def Live (y : I → E) (i : I) : Prop := y i ≠ 0

include geo gq over hom hr in
lemma batch [CharZero K] {T : E →ₗᵢ[ℝ] S} (ht : ∀ x, ⟪a,T x⟫ = 0) {y : I → E}
    {n : ℕ} {w : Ruler E} {H δ M : ℝ}
    (late : Late w y (pressure a g (T ∘ y)) H δ n)
    (rg : Range (T ∘ y) n (depth n) H δ M) :
    Batch w y (pressure a g (T ∘ y)) H δ M (r * depth n) (start a q)
      (wires (Live y) (Letter n) (r • (T ∘ y)))
      (cable K (join (Letter n) (Live y))) := by
  have hy : ∀ i, ⟪a,(r • (T ∘ y)) i⟫ = 0 := by simp [real_inner_smul_right,ht]
  have hp : ∀ i, ¬Live y i → (r • (T ∘ y)) i = 0 := by
    intro i hi
    simp [Live] at hi
    simp [hi]
  have fit' := join_fit _ (Letter n) _ _ hp
  rw [← center a] at fit'
  refine ⟨rg.cap, late, fit _ gq hy hp (rg.smul hr), fun m hm ↦ passive_free _ ?_,
    fun m x hm ↦ gate _ gq hy hp (rg.smul hr) (fun i ↦ y i ≠ x) (r • T x) ?_ ?_,
    fun σ t ↦ ?_,fun σ t k ↦ ?_⟩
  · simpa [Live]
  · intro i hi
    simp only [not_not] at hi
    simp [hi]
  · simpa

  · rw [gate_shuffle,start,ticket_cable gq.score _ _ _ fit',mul_comm t,
      depth,← scaled f geo gq over hom hr,pow_mul]
    rfl
  · dsimp only
    rw [start,pow_move,pow_cable,ticket_cable gq.score _ _ _ (copy_fit _ _ fit')]
    change cost _ _ _ _ _ = _
    rw [copies gq,depth,mul_assoc r,← root,← root_add]
    exact scaled f geo gq over hom hr ..

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
