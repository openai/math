module

public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

/-!
# Perfection of an affine

For an affine space (or any affine scheme), precomposition with the core
functor on rings realizes its perfection, on the nose up to isomorphism:
no sheafification necessary.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {X Y : Space k}

lemma PerfectEquiv.isIso_onCore {f : X ⟶ Y} (h : PerfectEquiv p f) :
    IsIso (f.onCore p) :=
  (Space.isIso_iff_bijective _).mpr (fun _ => h _)

lemma Space.Hom.onCore_coreProj (f : X ⟶ Y) :
    f.onCore p ≫ Y.coreProj p = X.coreProj p ≫ f :=
  hom_ext fun _ _ => (f.naturality _ _).symm

lemma isIso_coreProj_spec (A : CommAlgCat.{0} k) [PerfectRing A p] :
    IsIso ((Spec A).coreProj p) := by
  refine (Space.isIso_iff_bijective _).mpr (fun B => ⟨?_, ?_⟩)
  · exact fun _ _ h => core.ext p h
  · exact fun y => ⟨core.lift p y, core.lift_proj ..⟩

lemma IsAffine.isIso_coreProj (h : IsAffine X) [IsPerfect p X] :
    IsIso (X.coreProj p) := by
  obtain ⟨A, ⟨e⟩⟩ := h
  have := (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  have := isIso_coreProj_spec p A

  have := (PerfectEquiv.of_isIso p e.hom).isIso_onCore p
  have : IsIso (e.hom.onCore p ≫ X.coreProj p) := by
    rw [Hom.onCore_coreProj]; infer_instance
  exact IsIso.of_isIso_comp_left (e.hom.onCore p) _

namespace Space

variable (X)

/-- The comparison from evaluating on cores. -/
def corePerfection : X.onCore p ⟶ X.perfection p :=
  perfection.homLift p (X.coreProj p)

lemma corePerfection_proj :
    corePerfection p X ≫ perfection.proj p X = X.coreProj p := rfl

lemma corePerfection_eq :
    (perfection.proj p X).onCore p ≫ corePerfection p X =
      (X.perfection p).coreProj p :=
  perfection.hom_ext p ((Category.assoc ..).trans (Hom.onCore_coreProj ..))

end Space

lemma IsAffine.isIso_corePerfection (h : IsAffine X) :
    IsIso (X.corePerfection p) := by
  have := (PerfectEquiv.proj p X).isIso_onCore p
  have : IsIso ((perfection.proj p X).onCore p ≫ corePerfection p X) := by
    rw [corePerfection_eq]
    exact (h.perfection p).isIso_coreProj p
  exact IsIso.of_isIso_comp_left ((perfection.proj p X).onCore p) _

end OAI.NumberTheory.Langlands.AG
