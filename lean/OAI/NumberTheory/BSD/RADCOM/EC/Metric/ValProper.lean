module
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Space
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Valuative extension property
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Space

open CategoryTheory Function

variable {A : Type} [CommRing A]
variable {X Y : Space A}

/-- Every field-valued point extends uniquely to valuation subrings (over the base). -/
class ValProper (X : Space A) : Prop where
  bijective {K : Type} [Field K] (O : ValuationSubring K)
    [Algebra A O] [Algebra A K] (f : O →ₐ[A] K) (hf : ∀ x, f x = x) :
    Bijective (X.mapOne (R := LR.of A O) (S := LR.of A K) f)

instance : (pt A).ValProper where
  bijective _ _ _ _ _ := ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩

instance [X.ValProper] [Y.ValProper] : (X.prod Y).ValProper where
  bijective O _ _ f hf := (ValProper.bijective (X := X) O f hf).prodMap
    (ValProper.bijective (X := Y) O f hf)

instance {ι : Type} {F : ι → Space A} [∀ i, (F i).ValProper] :
    (pi F).ValProper where
  bijective O _ _ f hf := by
    have h i := ValProper.bijective (X := F i) O f hf
    constructor
    · intro _ _ he
      exact funext fun i => (h i).1 (congrFun he i)
    · intro y
      choose x hx using fun i => (h i).2 (y i)
      exact ⟨x, funext hx⟩

instance [X.ValProper] {B : Type} [CommRing B] (φ : A →+* B) :
    (X.base φ).ValProper where
  bijective {K} _ O _ _ f hf := by
    let : Algebra A O := ((LR.of B O).restrict φ).alg
    let : Algebra A K := ((LR.of B K).restrict φ).alg
    let g : O →ₐ[A] K := ⟨f.toRingHom, fun x => f.commutes (φ x)⟩
    exact ValProper.bijective (X := X) O g hf

end OAI.NumberTheory.BSD.RADCOM.AG.Space
