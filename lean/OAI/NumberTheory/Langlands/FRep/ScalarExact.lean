module

public import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Exactness and faithfulness of extension of scalars
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {k l m : Type} {G : Type*} [Field k] [Field l] [Field m] [Group G]
  {X Y Z : FRep k G}

open Function

section Algebra

variable (l) [Algebra k l]

theorem injective_toBaseChange (X : FRep k G) : Injective (X.toBaseChange l) :=
  Module.Flat.tensorProduct_mk_injective k X l

theorem Hom.baseChange_injective : Injective (Hom.baseChange l (X := X) (Y := Y)) := by
  intro f g h
  ext x
  change f x = g x
  apply Y.injective_toBaseChange l
  rw [← Hom.baseChange_toBaseChange, ← Hom.baseChange_toBaseChange, h]

theorem ker_baseChange (X : FRep k G) :
    (X.baseChange l).ρ.ker = X.ρ.ker := by
  ext g
  change Module.End.baseChangeHom k l X (X.ρ g) = 1 ↔ _
  rw [← map_one (Module.End.baseChangeHom k l X)]
  exact (LinearMap.baseChangeHom_injective k X l).eq_iff

variable (f : X.Hom Y) (g : Y.Hom Z)

theorem Hom.injective_baseChange_iff : Injective (f.baseChange l) ↔ Injective f :=
  Module.FaithfullyFlat.lTensor_injective_iff_injective k l f.toLinearMap

theorem Hom.surjective_baseChange_iff : Surjective (f.baseChange l) ↔ Surjective f :=
  Module.FaithfullyFlat.lTensor_surjective_iff_surjective k l f.toLinearMap

theorem Hom.exact_baseChange_iff :
    Exact (f.baseChange l) (g.baseChange l) ↔ Exact f g :=
  Module.FaithfullyFlat.lTensor_exact_iff_exact k l f.toLinearMap g.toLinearMap

theorem shortExact_baseChange_iff :
    ShortExact (f.baseChange l) (g.baseChange l) ↔ ShortExact f g :=
  ⟨fun h => ⟨(f.injective_baseChange_iff l).mp h.injective,
    (g.surjective_baseChange_iff l).mp h.surjective, (f.exact_baseChange_iff l g).mp h.exact⟩,
   fun h => ⟨(f.injective_baseChange_iff l).mpr h.injective,
    (g.surjective_baseChange_iff l).mpr h.surjective, (f.exact_baseChange_iff l g).mpr h.exact⟩⟩

variable {f g} in
theorem ShortExact.baseChange (h : ShortExact f g) :
    ShortExact (f.baseChange l) (g.baseChange l) :=
  (shortExact_baseChange_iff ..).mpr h

theorem SES.baseChange :
    X.SES Y Z → (X.baseChange l).SES (Y.baseChange l) (Z.baseChange l)
  | ⟨_, _, h⟩ => ⟨_, _, h.baseChange l⟩

theorem Embeds.baseChange : X.Embeds Y → (X.baseChange l).Embeds (Y.baseChange l)
  | ⟨f, h⟩ => ⟨_, (f.injective_baseChange_iff l).mpr h⟩

end Algebra

variable (σ : k →+* l)

theorem injective_toMap (X : FRep k G) : Injective (X.toMap σ) :=
  letI := σ.toAlgebra
  injective_toBaseChange l X

theorem Hom.map_injective : Injective (Hom.map σ (X := X) (Y := Y)) :=
  letI := σ.toAlgebra
  Hom.baseChange_injective l

theorem ker_map (X : FRep k G) :
    (X.map σ).ρ.ker = X.ρ.ker :=
  letI := σ.toAlgebra
  ker_baseChange l X

variable (f : X.Hom Y) (g : Y.Hom Z)

theorem Hom.injective_map_iff : Injective (f.map σ) ↔ Injective f :=
  letI := σ.toAlgebra
  Hom.injective_baseChange_iff l f

theorem Hom.surjective_map_iff : Surjective (f.map σ) ↔ Surjective f :=
  letI := σ.toAlgebra
  Hom.surjective_baseChange_iff l f

theorem Hom.exact_map_iff :
    Exact (f.map σ) (g.map σ) ↔ Exact f g :=
  letI := σ.toAlgebra
  Hom.exact_baseChange_iff l f g

theorem shortExact_map_iff :
    ShortExact (f.map σ) (g.map σ) ↔ ShortExact f g :=
  letI := σ.toAlgebra
  shortExact_baseChange_iff l f g

variable {f g} in
theorem ShortExact.map (h : ShortExact f g) :
    ShortExact (f.map σ) (g.map σ) :=
  letI := σ.toAlgebra
  ShortExact.baseChange l h

theorem SES.map :
    X.SES Y Z → (X.map σ).SES (Y.map σ) (Z.map σ) :=
  letI := σ.toAlgebra
  SES.baseChange l

theorem Embeds.map : X.Embeds Y → (X.map σ).Embeds (Y.map σ) :=
  letI := σ.toAlgebra
  Embeds.baseChange l

end OAI.NumberTheory.Langlands.FRep
