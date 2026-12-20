module

public import OAI.NumberTheory.BSD.C05.TensorWall.Basic
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.IsoCut

public section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.Herm

variable {ι σ R : Type*} [Ring R] [StarRing R] [TrivialStar R]

/-- A block of split axes gives a diagonal direct summand. -/
theorem reindex_diag_block (i : ι ↪ σ) (S : Herm σ R) (d : ι → R)
    (h : ∀ j, S.Split (i j) (d j)) :
    ((diag d).block (S.res Subtype.val)).reindex (padEquiv i) = S := by
  classical
  ext x y
  obtain ⟨a, rfl⟩ := (padEquiv i).surjective x
  obtain ⟨b, rfl⟩ := (padEquiv i).surjective y
  rw [reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a|a <;> rcases b with b|b
  · change diag d a b = _
    rw [padEquiv_inl, padEquiv_inl, split_iff.mp (h b), diag_apply]
    simp +contextual [i.injective.eq_iff]
  · rw [padEquiv_inl, padEquiv_inr, (h a).row, ite_eq_right (fun e => b.2 ⟨a,e.symm⟩)]
    rfl
  · rw [padEquiv_inr, padEquiv_inl, (h b).off (fun e => a.2 ⟨b,e.symm⟩)]
    rfl
  · rw [padEquiv_inr, padEquiv_inr]
    rfl

end OAI.NumberTheory.BSD.Herm

namespace OAI.NumberTheory.BSD.TensorWall

open Function

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ]
  {C : Stage} [C.Tensor] (W : TensorWall R C)
  {ι κ σ : Type} [Finite ι] [Finite κ] [Finite σ]
  (e : ι ⊕ κ ≃ σ)
  {A : Herm ι R} {B : Herm κ R} {S : Herm σ R}

/-- Image under splitting of a left wall range. -/
theorem splitEquiv_map_range_left (h : (A.block B).reindex e = S) (p : WallPos ι R) :
    (W.splitEquiv e h).hom.map
      ((W.D (p.pad (Embedding.inl.trans e.toEmbedding))).range S) =
    (W.D p).range A ⊗ₛ (⊤ : (W.obj B).Cut) := by
  let A₀ := A - p.weight
  let S₀ := (A₀.block B).reindex e
  have h₀ : (A₀.block B).reindex e = S₀ := rfl
  have ha : A₀ + (W.D p).deg = A := by simp [A₀]
  have hs : S₀ + (W.D (p.pad (Embedding.inl.trans e.toEmbedding))).deg = S := by
    rw [← h₀, ← h, Herm.reindex_block_pad, Herm.reindex_block_pad, WallAct.deg,
      WallPos.weight_pad, add_right_comm, ← Herm.pad_add, sub_add_cancel]
  rw [GOp.range_eq _ hs, GOp.range_eq _ ha, ← Hom.range_id, ← Hom.range_tens]
  exact Sq.w_range ⟨W.splitEquiv_left e p h₀ h⟩

/-- Triangle on left block transfers to full axes. -/
theorem triangleAt_split_left (h : (A.block B).reindex e = S) {y z : ι}
    (ht : W.D.TriangleAt A y z) :
    W.D.TriangleAt S (e (.inl y)) (e (.inl z)) := by
  intro j s t hs hs' ht₁ ht₂
  obtain ⟨h₁,h₂⟩ := ht j s t hs hs' ht₁ ht₂
  have aux {w u v : Wall ι} {r a b : Thick R}
      (le : (W.D.single w r).range A ≤
        (W.D.single u a).range A ⊔ (W.D.single v b).range A) :
      (W.D.single (w.pad (Embedding.inl.trans e.toEmbedding)) r).range S ≤
        (W.D.single (u.pad (Embedding.inl.trans e.toEmbedding)) a).range S ⊔
        (W.D.single (v.pad (Embedding.inl.trans e.toEmbedding)) b).range S := by
    apply (W.splitEquiv e h).hom_map_le_map.mp
    simp only [WallAct.single, ← WallPos.pad_single, Hom.map_sup,
      W.splitEquiv_map_range_left e h, ← Cut.sup_tens]
    exact Cut.tens_mono le le_rfl
  simpa only [Wall.pad_wall, Col.pad_pair, Col.pad_axis] using! And.intro (aux h₁) (aux h₂)

/-- Triangle on all wall systems. -/
theorem triangle_sys (ht : W.Triangle) (ι : Type) [Finite ι] :
    (W.sys ι).Triangle := by
  intro A y z hyz hy hz
  let i : Fin 2 ↪ ι := ⟨![y,z], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hyz, Ne.symm hyz]⟩
  have hs (j : Fin 2) : A.SplitFour (i j) := by
    fin_cases j
    · exact hy
    · exact hz
  have h := W.triangleAt_split_left _ (Herm.reindex_diag_block i A _ hs) ht
  rw [Herm.padEquiv_inl, Herm.padEquiv_inl] at h
  exact h

end OAI.NumberTheory.BSD.TensorWall
