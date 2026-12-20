module

public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Weighs
public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Word

/-!
# Slot repeats preserve splits
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Split

variable {C D E : Type}

theorem ofEquiv (e : C ⊕ D ≃ E) :
    Split (Function.Embedding.inl.trans e.toEmbedding)
          (Function.Embedding.inr.trans e.toEmbedding) where
  disj _ _ h := Sum.inl_ne_inr (e.injective h)
  cover a := by
    obtain ⟨b, rfl⟩ := e.surjective a
    cases b with
    | inl c => exact .inl ⟨c, rfl⟩
    | inr d => exact .inr ⟨d, rfl⟩

variable {l : C ↪ E} {r : D ↪ E}

theorem prodMap (s : Split l r) (I : Type) :
    Split (l.prodMap (.refl I)) (r.prodMap (.refl I)) where
  disj ci dj h := s.disj ci.1 dj.1 (congrArg Prod.fst h)
  cover := by
    rintro ⟨e, i⟩
    rcases s.cover e with ⟨c, rfl⟩|⟨d, rfl⟩
    · exact .inl ⟨⟨c, i⟩, rfl⟩
    · exact .inr ⟨⟨d, i⟩, rfl⟩

variable {I J : Type} [Finite I] [Finite J]

theorem «repeat» [Fintype C] [Fintype D] [Fintype E] (s : Split l r) (P : Pins I) :
    PinSum (P.repeatEmb l) (P.repeatEmb r) :=
  ⟨s.prodMap I, s.prodMap _⟩

variable [Finite C] [Finite D] [Finite E]

theorem select_prod_mul_blockDiag (l : C ↪ E) (A : E → QMat I J) :
    QMat.select (l.prodMap (.refl I)) * QMat.blockDiag A =
    QMat.blockDiag (A ∘ l) * QMat.select (l.prodMap (.refl J)) := by
  -- Same slot check as for Pins.repeatEmb compatibility.
  apply QMat.ext_slot
  intro c
  have h (ι : Type) [Finite ι] :
      QMat.slot ι c * QMat.select (l.prodMap (.refl ι)) = QMat.slot ι (l c) := by
    unfold QMat.slot; rw [QMat.select_mul]; rfl
  rw [← QMat.mul_assoc, h, QMat.slot_mul_blockDiag, ← QMat.mul_assoc,
    QMat.slot_mul_blockDiag, QMat.mul_assoc, h]
  rfl

theorem qblock_blockDiag (s : Split l r) (A : E → QMat I J) :
    (s.prodMap I).qblock (s.prodMap J) (QMat.blockDiag (A ∘ l)) (QMat.blockDiag (A ∘ r)) =
    QMat.blockDiag A := by
  apply (s.prodMap I).row_ext
  · rw [left_qblock, select_prod_mul_blockDiag]
  · rw [right_qblock, select_prod_mul_blockDiag]

theorem block_blockDiag (s : Split l r) (X : E → HMat I) :
    (s.prodMap I).block (HMat.blockDiag (X ∘ l)) (HMat.blockDiag (X ∘ r)) =
    HMat.blockDiag X :=
  HMat.ext (s.qblock_blockDiag (fun e => (X e).mat))

end OAI.NumberTheory.BSD.RADCOM.C10.Split
