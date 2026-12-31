module

public import OAI.NumberTheory.Langlands.Change
public import OAI.NumberTheory.Langlands.IsBC.Square

/-!
# Functoriality of extension of scalars
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
variable {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']

variable {B B' : Type} [CommRing B] [CommRing B']
variable {π : R →+* B} {π' : S →+* B'} {τ : B →+* B'}

/-- Semilinear map on change of scalars over a commuting square. -/
def Change.map (e : τ.comp π = π'.comp σ) (f : M →ₛₗ[σ] M') :
    Change π M →ₛₗ[τ] Change π' M' :=
  (isBC_toChange π M).liftSquare τ f (toChange π' M') e

@[simp]
lemma Change.map_toChange (e : τ.comp π = π'.comp σ) (f : M →ₛₗ[σ] M') (m : M) :
    map e f (toChange π M m) = toChange π' M' (f m) :=
  (isBC_toChange π M).liftSquare_apply τ f (toChange π' M') e m

lemma IsBC.change {f : M →ₛₗ[σ] M'} (hf : IsBC f) (e : τ.comp π = π'.comp σ) :
    IsBC (Change.map e f) :=
  (isBC_toChange π M).square hf (isBC_toChange π' M') e (Change.map_toChange e f)

end OAI.NumberTheory.Langlands
