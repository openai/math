module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import Mathlib.Algebra.Category.Ring.Epi

/-!
# Finite monomorphisms
-/

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space
variable {k : Type} [CommRing k]

private lemma epi_ring {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (h : Mono (Spec.map φ)) :
    Epi (CommRingCat.ofHom φ.hom.toRingHom) := by
  constructor
  intro R f g e
  let : Algebra k R := (f.hom.comp (algebraMap k B)).toAlgebra
  let F : B ⟶ CommAlgCat.of k R :=
    CommAlgCat.ofHom ⟨f.hom, fun _ => rfl⟩
  let G : B ⟶ CommAlgCat.of k R :=
    CommAlgCat.ofHom ⟨g.hom, fun x => by
      change g (algebraMap k B x) = f (algebraMap k B x)
      rw [← φ.hom.commutes]
      exact ConcreteCategory.congr_hom e.symm _⟩
  have : F = G := (Space.mono_iff_injective _).mp h _ (by
    change φ ≫ F = φ ≫ G
    ext x
    exact ConcreteCategory.congr_hom e x)
  ext x
  exact ConcreteCategory.congr_hom this x

public lemma FiniteMap.closedImm_of_mono {X Y : Space k} {f : X ⟶ Y} [Mono f]
    (h : FiniteMap f) : ClosedImm f := by
  refine ⟨h.affine, ?_⟩
  intro A B φ i j sq
  have := epi_ring φ sq.mono_snd_of_mono
  exact RingHom.surjective_of_epi_of_finite (CommRingCat.ofHom φ.hom.toRingHom) (h.ring sq)

end OAI.NumberTheory.Langlands.AG
