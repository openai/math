module

public import OAI.NumberTheory.Langlands.DG.Shape.ShapeJoin
import OAI.NumberTheory.Langlands.GA.SGShuffle

/-! Keeping track of a single trailing shape slot ("mark"). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.DG.Shape

variable {I J K L M N : Shape}

/-- No mark. -/
abbrev plainK (I : Shape) : Spl I one I := I.inl one.v

/-- The mark. -/
abbrev markK (I : Shape) : Spl one I I := one.inc I

open GA.Route in
theorem zip_mark (I J K : Shape) :
    𝟙ₖ (I ⋄ₖ J) ⊗ₖ markK K ≫ₖ zipK .. =
      assoc I J K ≫ₖ plainK I ⊗ₖ 𝟙ₖ _ :=
  of_sg (check
    (((i (.pair (.leaf (sgK I)) (.leaf J))).tensor (l (.leaf (sgK K))).inv).seq (s _ _ _ _))
    ((a _ _ _).seq ((r _).inv.tensor (i _))) (by rintro ((_|_)|_) <;> rfl))

theorem Coassoc.splines_mark {σ : Spl I J L} {τ : Spl L K N} {υ : Spl J K M} {ϕ : Spl I M N}
    (h : Coassoc σ τ υ ϕ) : Splines ϕ (σ ⊠ₖ markK K) (plainK I) υ τ := by
  unfold Coassoc at h
  have e : σ ⊗ₖ markK K = σ ⊗ₖ 𝟙ₖ K ≫ₖ 𝟙ₖ _ ⊗ₖ markK K := by
    rw [← t_seq, seq_id, id_seq]
  rw [Splines, Slide, tensorSpl, e, seq_assoc, zip_mark,
    ← seq_assoc (σ ⊗ₖ _), ← seq_assoc, h, seq_assoc, ← t_seq, id_seq, seq_id]

theorem splines_plain (σ : Spl I J K) :
    Splines σ (σ ⊠ₖ diagOne) (plainK I) (plainK J) (plainK K) := by
  have e : plainK K ≫ₖ σ ⊗ₖ diagOne =
      σ ≫ₖ (I ⋄ₖ J).inl (L := one ⋄ₖ one) (one.v, one.v) :=
    Hom.tensor_inl ..
  rw [Splines, Slide, tensorSpl, ← seq_assoc, e, seq_assoc, inl_zip]

open GA.Route in
theorem coassoc_mark (K : Shape) :
    Coassoc diagOne (markK K) (markK K) (markK K) :=
  of_sg (check
    ((l (.leaf (sgK K))).inv.seq (((r _).inv.tensor (i _)).seq (a _ _ _)))
    ((l _).inv.seq ((i _).tensor (l _).inv)) (by intro; rfl))

end OAI.NumberTheory.Langlands.DG.Shape
