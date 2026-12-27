module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeSpan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected

/-!
# Surjectivity of the complex exponential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

open scoped Analytic

lemma surjective_exp_complex (G : GS ℂ) [G.IsSmooth] [G.GeomConnected] :
    Function.Surjective G.exp := by
  have := G.connected_pt (.id ℂ)
  rw [← Set.range_eq_univ, range_exp]
  exact Set.eq_univ_of_univ_subset
    (isPreconnected_univ.subset_connectedComponent (Set.mem_univ _))

lemma surjective_expOver_complex {R : Type} [CommRing R] [Algebra R ℂ]
    (G : GS R) [G.IsSmooth] [G.GeomConnected] :
    Function.Surjective (G.expOver ℂ) :=
  surjective_exp_complex (G.bc (algebraMap R ℂ))

lemma SmoothExact.surjective_onLattice_complex
    {G H I : GS ℂ} [G.IsSmooth] [H.IsSmooth] [I.IsSmooth] [G.GeomConnected]
    {u : G ⟶ H} {v : H ⟶ I} (h : SmoothExact u v) :
    Function.Surjective v.onLattice :=
  h.surjective_onLattice (surjective_exp_complex G)

lemma SmoothExact.surjective_onBetti {R : Type} [CommRing R] [Algebra R ℂ]
    {G H I : GS R} [G.IsSmooth] [H.IsSmooth] [I.IsSmooth] [G.GeomConnected]
    {u : G ⟶ H} {v : H ⟶ I} (h : SmoothExact u v) :
    Function.Surjective v.onBetti :=
  (h.bc (algebraMap R ℂ)).surjective_onLattice_complex

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
