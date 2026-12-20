module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
# Isogenies

`Isogeny f` denotes finite flat surjective. (Here used over
noetherian bases.) `f.degree` for an isogeny over a field is
its finite-flat rank at the origin.

See IsogenySpec for theory conclusions including degree multiplicativity,
quasi-inverse and image factorization. See DualSpec for multiplication.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {A B C : AGp S}

structure Isogeny (f : A ⟶ B) : Prop where
  finite : IsFinite f.alg.hom
  flat : Flat f.alg.hom
  surj : Surjective f.alg.hom

def Hom.degree {k : Type} [Field k] {A B : AGp (Sp k)} (f : A ⟶ B) : ℕ :=
  f.alg.hom.finrank (0 : B.ratPt).val.support

namespace Isogeny

variable {f : A ⟶ B}

lemma of_isIso (f : A ⟶ B) [IsIso f] : Isogeny f where
  finite := by infer_instance
  flat := by infer_instance
  surj := by infer_instance

lemma comp {g : B ⟶ C} (h : Isogeny f) (j : Isogeny g) : Isogeny (f ≫ g) := by
  obtain ⟨_,_,_⟩ := h
  obtain ⟨_,_,_⟩ := j
  constructor <;> rw [comp_alg, SFT.comp_hom] <;> infer_instance

lemma of_cart {A' B' : AGp T} {f' : A' ⟶ B'} {u : T ⟶ S} {a : Cart u A' A} {b : Cart u B' B}
    (h : Isogeny f) (e : a.Comm b f' f) : Isogeny f' where
  finite := MorphismProperty.of_isPullback e.alg.pb h.finite
  flat := MorphismProperty.of_isPullback e.alg.pb h.flat
  surj := MorphismProperty.of_isPullback e.alg.pb h.surj

lemma finite_kernel (h : Isogeny f) : IsFinite (kernel f).alg.π :=
  MorphismProperty.of_isPullback (isKernel_ι f).pb h.finite

lemma flat_kernel (h : Isogeny f) : Flat (kernel f).alg.π :=
  MorphismProperty.of_isPullback (isKernel_ι f).pb h.flat

end Isogeny
end OAI.NumberTheory.Transcendence.AGp
