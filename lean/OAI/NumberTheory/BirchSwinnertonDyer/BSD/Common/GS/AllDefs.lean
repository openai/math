module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff

/-!
# Tate realization into intertwining maps

This is just (`vpcCoeff`).act with a more precise codomain.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation

namespace BSD.Common.GS
variable {K : Type} [Field K] {A B C : GS K}

def vpcHom (A B : GS K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ] :
    ℂ ⊗[ℤ] (A ⟶ B) →ₗ[ℂ] (A.ρVC p →ᵣ B.ρVC p) where
  toFun f := .ofLinearMap _ (vpcCoeff_comm p f)
  map_add' f g := Representation.IntertwiningMap.ext (map_add (vpcCoeff p).act f g)
  map_smul' c f := Representation.IntertwiningMap.ext (map_smul (vpcCoeff p).act c f)

variable (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

lemma vpcHom_toLinearMap (f : ℂ ⊗[ℤ] (A ⟶ B)) :
    (A.vpcHom B p f).toLinearMap = (vpcCoeff p).act f :=
  rfl

lemma vpcHom_apply (f : ℂ ⊗[ℤ] (A ⟶ B)) (x : A.VpC p) :
    A.vpcHom B p f x = (vpcCoeff p).act f x :=
  rfl

lemma vpcHom_endAsHom (f : ℂ ⊗[ℤ] End A) :
    (A.vpcHom A p (endAsHom f)).toLinearMap = A.actVpC p f :=
  rfl

lemma vpcHom_tmul (c : ℂ) (f : A ⟶ B) :
    (A.vpcHom B p (c ⊗ₜ f)).toLinearMap = c • f.onVpC p :=
  (vpcCoeff p).act_tmul c f

lemma vpcHom_tmul_apply (c : ℂ) (f : A ⟶ B) (x : A.VpC p) :
    A.vpcHom B p (c ⊗ₜ f) x = c • f.onVpC p x :=
  DFunLike.congr_fun (vpcHom_tmul p c f) x

lemma vpcHom_tcomp (f : ℂ ⊗[ℤ] (B ⟶ C)) (g : ℂ ⊗[ℤ] (A ⟶ B)) :
    A.vpcHom C p (tcomp f g) = (B.vpcHom C p f).comp (A.vpcHom B p g) :=
  Representation.IntertwiningMap.ext ((vpcCoeff p).act_comp f g)

lemma vpcHom_id :
    A.vpcHom A p ((1 : ℂ) ⊗ₜ 𝟙 A) = .id _ :=
  Representation.IntertwiningMap.ext (vpcCoeff p).act_id

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
