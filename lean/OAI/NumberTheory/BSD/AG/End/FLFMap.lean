module
public import OAI.NumberTheory.BSD.AG.End.FLF
public import OAI.NumberTheory.BSD.AG.Space.Limits
import OAI.NumberTheory.BSD.AG.End.FLFMore

/-!
# Finite locally free morphisms of constant rank

`Hom.FLF` is tested after all affine base changes via coordinate rings.
-/

@[expose] public section
set_option autoImplicit false

namespace RingHom

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Finite locally free of constant rank as module. -/
def FLF (f : R →+* S) (n : ℕ) : Prop :=
  letI := f.toAlgebra
  OAI.NumberTheory.BSD.AG.FLF R S n

variable {m n : ℕ}

theorem flf_algebraMap_iff [a : Algebra R S] :
    (algebraMap R S).FLF n ↔ OAI.NumberTheory.BSD.AG.FLF R S n := by
  have h : (algebraMap R S).toAlgebra = a := Algebra.algebra_ext _ _ fun _ => rfl
  unfold FLF
  rw [h]

namespace FLF

open Function

variable {f : R →+* S} {g : S →+* T}

theorem module (hf : f.FLF m) : letI := f.toAlgebra; OAI.NumberTheory.BSD.AG.FLF R S m :=
  hf

theorem finite (hf : f.FLF m) : f.Finite :=
  letI := f.toAlgebra
  hf.module.finite

theorem injective (hf : f.FLF m) (pos : 0 < m) : Injective f :=
  letI := f.toAlgebra
  hf.module.algebraMap_injective pos

theorem comp (hg : g.FLF n) (hf : f.FLF m) : (g.comp f).FLF (m * n) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  exact hf.module.trans hg.module

theorem of_bijective (hf : Bijective f) : f.FLF 1 :=
  letI := f.toAlgebra
  (OAI.NumberTheory.BSD.AG.FLF.self R).equiv (.ofBijective (Algebra.linearMap R S) hf)

theorem bijective (hf : f.FLF 1) : Bijective f :=
  letI := f.toAlgebra
  hf.module.algebraMap_bijective

theorem comp_of_bijective (hg : g.FLF n) (hf : Bijective f) : (g.comp f).FLF n :=
  one_mul n ▸ hg.comp (of_bijective hf)

theorem of_bijective_comp (hf : f.FLF m) (hg : Bijective g) : (g.comp f).FLF m :=
  mul_one m ▸ (of_bijective hg).comp hf

end FLF

open Function

theorem flf_comp_left_iff {g : S →+* T} (hg : Bijective g) {f : R →+* S} :
    (g.comp f).FLF n ↔ f.FLF n := by
  refine ⟨fun h => ?_, fun h => h.of_bijective_comp hg⟩
  let e := RingEquiv.ofBijective g hg
  have : e.symm.toRingHom.comp g = RingHom.id S := ext fun _ => e.symm_apply_apply _
  rw [← id_comp f, ← this, comp_assoc]
  exact h.of_bijective_comp e.symm.bijective

theorem flf_comp_right_iff {f : R →+* S} (hf : Bijective f) {g : S →+* T} :
    (g.comp f).FLF n ↔ g.FLF n := by
  refine ⟨fun h => ?_, fun h => h.comp_of_bijective hf⟩
  let e := RingEquiv.ofBijective f hf
  have : f.comp e.symm.toRingHom = RingHom.id S := ext fun _ => e.apply_symm_apply _
  rw [← comp_id g, ← this, ← comp_assoc]
  exact h.comp_of_bijective e.symm.bijective

end RingHom

namespace OAI.NumberTheory.BSD.AG.Hom

variable {P Q X Y : Space}

/-- A finite locally free morphism of constant rank `n`. -/
def FLF (f : Hom X Y) (n : ℕ) : Prop :=
  ∀ ⦃P Q : Space⦄ {a : Hom P Q} {b : Hom P X} {c : Hom Q Y},
    Cart a b c f → Affine Q → Affine P ∧ a.reg.FLF n

namespace FLF

variable {f : Hom X Y} {n : ℕ}

theorem isAff (hf : f.FLF n) : f.IsAff := by
  intro A _ c
  exact (hf (FP.cart c f) inferInstance).1

private theorem cart_id (f : Hom X Y) : Cart f (Hom.id X) (Hom.id Y) f where
  comm := rfl
  lifts _ v h := ⟨v, ⟨h.symm,rfl⟩, fun _ h' => h'.2⟩

theorem affine [Affine Y] (hf : f.FLF n) : Affine X :=
  (hf (cart_id f) inferInstance).1

theorem reg [Affine Y] (hf : f.FLF n) : f.reg.FLF n :=
  (hf (cart_id f) inferInstance).2

theorem fromSpec {A : Type} [CommRing A] {f : Hom X (Spec A)} (hf : f.FLF n) :
    (fromSpec f).FLF n :=
  hf.reg.comp_of_bijective (Spec.equiv A).bijective

theorem module {A : Type} [CommRing A] [Over A X] (hf : (base A X).FLF n) :
    BSD.AG.FLF A (O X) n :=
  RingHom.flf_algebraMap_iff.mp hf.fromSpec

end FLF
end OAI.NumberTheory.BSD.AG.Hom
