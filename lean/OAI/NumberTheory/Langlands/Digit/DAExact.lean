module

public import OAI.NumberTheory.Langlands.Digit.Physical
public import OAI.NumberTheory.Langlands.Digit.LocBasic
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Exactness on labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open Function

variable (p : ℕ) [Fact p.Prime]
variable {D E F : Type} [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

private theorem flat : Module.Flat ℤ (AinfC p) := by
  have : CharZero (AinfC p) := by
    refine ⟨fun m n h => ?_⟩
    replace h := congrArg (Ainf.theta p (Cp p)) h
    rw [map_natCast, map_natCast] at h
    exact Nat.cast_injective h
  have : Module.IsTorsionFree ℤ (AinfC p) := by infer_instance
  infer_instance

namespace DA

private lemma map_eq (f : D →+ E) :
    map p f = f.toIntLinearMap.baseChange (AinfC p) := by
  apply DA.ext
  intro d
  rw [map_ι]
  exact (f.toIntLinearMap.baseChange_tmul (1 : AinfC p) d).symm

lemma map_injective {f : D →+ E} (hf : Injective f) : Injective (map p f) := by
  let := flat p
  rw [map_eq]
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := AinfC p) f.toIntLinearMap hf

lemma map_surjective {f : D →+ E} (hf : Surjective f) : Surjective (map p f) := by
  rw [map_eq]
  exact LinearMap.lTensor_surjective (AinfC p) (g := f.toIntLinearMap) hf

lemma map_exact {f : D →+ E} {g : E →+ F} (h : Exact f g) : Exact (map p f) (map p g) := by
  let := flat p
  rw [map_eq, map_eq]
  have h' : Exact f.toIntLinearMap g.toIntLinearMap := h
  exact Module.Flat.lTensor_exact (AinfC p) h'

lemma loc_inc (f : D →+ E) (x : DA p D) : loc p f (inc p _ x) = inc p _ (map p f x) :=
  locMap_inc ..

lemma loc_id : loc p (AddMonoidHom.id D) = LinearMap.id := by
  rw [loc, map_id, locMap_id]

lemma loc_comp (f : E →+ F) (g : D →+ E) : loc p (f.comp g) = loc p f ∘ₗ loc p g := by
  rw [loc, map_comp, locMap_comp]; rfl

lemma loc_injective {f : D →+ E} (hf : Injective f) : Injective (loc p f) :=
  locMap_injective (map_injective p hf)

lemma loc_surjective {f : D →+ E} (hf : Surjective f) : Surjective (loc p f) :=
  locMap_surjective (map_surjective p hf)

lemma loc_exact {f : D →+ E} {g : E →+ F} (h : Exact f g) : Exact (loc p f) (loc p g) :=
  IsLocalizedModule.map_exact (denoms p) _ _ _ _ _ (map_exact p h)

end DA
end OAI.NumberTheory.Langlands.Digit
