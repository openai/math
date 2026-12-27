module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny

/-!
# Isogeny conditions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

namespace Points

open BSD.Common CategoryTheory

variable {R K : Type} [CommRing R] [Field K]

lemma pi_spec {ι : Type} [Finite ι] (A : ι → GS R) :
    pi (fun i => (A i).spec) = (GS.pi A).spec := rfl

lemma IsAV.pi {ι : Type} [Finite ι] {A : ι → Points K}
    (h : ∀ i, (A i).IsAV) : (pi A).IsAV :=
  (AV.pi fun i => (h i).av).spec_isAV

lemma spec_isIsogeny_iff (A B : GS R) (f : A ⟶ B) :
    ((homEquiv A B).symm f).IsIsogeny ↔ f.IsIsogeny := by
  constructor
  · rintro ⟨n, hn, g, h, h'⟩
    exact ⟨n, hn, homEquiv _ _ g, GS.hom_ext h, GS.hom_ext h'⟩
  · rintro ⟨n, hn, g, h, h'⟩
    exact ⟨n, hn, (homEquiv _ _).symm g,
      fun i x => congr($(h).app i x), fun i x => congr($(h').app i x)⟩

lemma spec_isogenous_iff (A B : GS R) :
    A.spec.Isogenous B.spec ↔ A.Isogenous B := by
  unfold Isogenous GS.Isogenous
  rw [← (homEquiv A B).symm.exists_congr_right]
  exact exists_congr (spec_isIsogeny_iff A B)

lemma spec_geomIsogenous_iff (A B : GS K) :
    A.spec.GeomIsogenous B.spec ↔ A.GeomIsogenous B :=
  spec_isogenous_iff (A.bc (algebraMap K (AlgebraicClosure K)))
    (B.bc (algebraMap K (AlgebraicClosure K)))

end Points

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
