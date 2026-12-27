module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TintPeel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TransferImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat.Mix

variable {I : Type*} [LinearOrder I] {J K : Finset I}
  {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  {B : Type*} {T : B → C}

/-- Tower lemma for a deleted join. `X` is a tower with successive maps
`v`, and `w` their composites. If each transition on each row cube is
nullhomotopic (through input degree k+1 after shifting by row size
and offset), then we get a lift out of the pure source at stage zero
into the full join at stage N, as an actual partial chain map through k.
Here we take N as the total number of rows with nonempty target.

For `Peels` see `TintPeel`. The statement also folds in:
1. a homotopy between projection-followed-by-lift and transition;
2. exact agreement for lift-followed-by-projection;
3. taint tracking (colors) through the whole argument, enabling the
   construction of delayed and/or equivariant transfers.

Only the stages through N matter. -/
theorem peels_source (r k : ℤ) {N : ℕ} (hN : N = Nat.card (Faces K))
    (X : ℕ → Mix J K ⥤ C) (x : ∀ i, Tint T (X i))

    (v : ∀ i, X i ⟶ X (i+1)) (w : ∀ i, X 0 ⟶ X i)
    (w0 : w 0 = 𝟙 _) (wsucc : ∀ i < N, w (i+1) = w i ≫ v i)
    (good : ∀ i < N, Tint.Good (x i) (x (i+1)) (v i))
    (row : ∀ i < N, ∀ A : Faces K,
      (cubeFr (J \ A.1)).Null (k + 1 - r - A.1.card)
        ((x i).pull (rowFunctor J A))
        ((x (i+1)).pull (rowFunctor J A))
        (Functor.whiskerLeft (rowFunctor J A) (v i))) :
    Peels k
      (((cell J K).offset r).palette (x 0))
      (((simplex J).offset r).palette ((x 0).pull ((sourceMap J K).offset r).functor))
      (((cell J K).offset r).palette (x N))
      (((sourceMap J K).offset r).res (X 0))
      (((sourceMap J K).offset r).res (X N))
      (((cell J K).offset r).cochainMap (w N))
      (((simplex J).offset r).cochainMap
        (Functor.whiskerLeft ((sourceMap J K).offset r).functor (w N))) := by
  exact transfer_impl r k hN X x v w w0 wsucc good row

variable (r k : ℤ) {X : Mix J K ⥤ C}

/-- Stationary version of the tower lemma. -/
theorem peels_source_id (x : Tint T X)
    (row : ∀ A : Faces K, (cubeFr (J \ A.1)).Contractible
      (k + 1 - r - A.1.card) (x.pull (rowFunctor J A))) :
    Peels k
      (((cell J K).offset r).palette x)
      (((simplex J).offset r).palette (x.pull ((sourceMap J K).offset r).functor))
      (((cell J K).offset r).palette x)
      (((sourceMap J K).offset r).res X)
      (((sourceMap J K).offset r).res X)
      (𝟙 _) (𝟙 _) := by
  have h := peels_source r k rfl (fun _ => X) (fun _ => x)
    (fun _ => 𝟙 _) (fun _ => 𝟙 _) rfl (fun _ _ => (Category.id_comp _).symm)
    (fun _ _ => Tint.Good.id) (fun _ _ A =>
      (Cell.null_id_iff _).mpr (row A))
  have h1 : ((cell J K).offset r).cochainMap (𝟙 X) = 𝟙 _ :=
    ((cell J K).offset r).cochainFunctor.map_id X
  have h2 : ((simplex J).offset r).cochainMap
        (Functor.whiskerLeft ((sourceMap J K).offset r).functor (𝟙 X)) = 𝟙 _ :=
    ((simplex J).offset r).cochainFunctor.map_id _
  erw [h1,h2] at h
  exact h

/-- Thus restriction to source is invertible in the partial homotopy category. -/
theorem isIso_source (x : Tint T X)
    (row : ∀ A : Faces K, (cubeFr (J \ A.1)).Contractible
      (k + 1 - r - A.1.card) (x.pull (rowFunctor J A))) :
    IsIso ((HPartial.of k).map (((sourceMap J K).offset r).res X)) := by
  obtain ⟨l,_,h,h'⟩ := peels_source_id r k x row
  refine ⟨l.classOf, ?_, ?_⟩
  · simpa using h.class_eq
  · simpa using congrArg PMor.classOf h'

end BSD.SharedCat.Mix

end OAI.NumberTheory.BirchSwinnertonDyer
