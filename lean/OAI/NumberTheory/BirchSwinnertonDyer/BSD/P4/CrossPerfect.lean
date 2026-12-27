module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CrossZ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.Perfect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.MatLattice

/-!
# Perfect pairing on a matrix representation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Common _root_.Matrix Matrix

namespace MatRep

lemma Paired.bijective_map {R G ι : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    {X Y : MatRep R G ι} {t : G →ₜ* R} {J : Matrix ι ι R}
    (h : X.Paired Y t J) (hu : IsUnit J.det) :
    Function.Bijective h.pair.map := by
  have u : IsUnit Jᵀ := by rwa [Matrix.isUnit_iff_isUnit_det, det_transpose]
  let e := (Jᵀ.toLinearEquiv' u.invertible).trans (dotProductEquiv _ _)
  have he : h.pair.map = e.toLinearMap := LinearMap.ext fun x => LinearMap.ext fun y => by
    change x ⬝ᵥ J *ᵥ y = _
    rw [dotProduct_mulVec, ← mulVec_transpose]
    rfl
  rw [he]
  exact e.bijective

end MatRep

namespace Coeff.CrossZ

variable {p : Nat.Primes} {X Y : Coeff}

lemma pairQ_inc {J : Matrix X.ι Y.ι ℤ_[p]} (h : CrossZ p X Y J) (x y) :
    h.pairQ.map ((X.matRep p).inc x) ((Y.matRep p).inc y) =
      algebraMap ℤ_[p] ℚ_[p] (h.pair.map x y) := by
  let i := algebraMap ℤ_[p] ℚ_[p]
  change i ∘ x ⬝ᵥ J.map i *ᵥ (i ∘ y) = i (x ⬝ᵥ J *ᵥ y)
  have q : i ∘ (J *ᵥ y) = J.map i *ᵥ (i ∘ y) := funext (i.map_mulVec _ _)
  rw [i.map_dotProduct, q]

variable {J : Matrix X.ι X.ι ℤ_[p]}

lemma perfect (h : CrossZ p X X J) (hu : IsUnit J.det) :
    h.pairQ.PerfectOn (X.matRep p).zLattice (X.matRep p).zLattice :=
  ⟨h.pair, h.paired.bijective_map hu, h.pairQ_inc⟩

variable {K : Type} [Field K] [CharZero K]

lemma perfectAt (h : CrossZ p X X J) (hu : IsUnit J.det)
    (i : AlgebraicClosure ℚ →+* AlgebraicClosure K) :
    (h.pairQAt i).PerfectOn (X.over p i).zLattice (X.over p i).zLattice :=
  ⟨h.pairAt i, (h.pairedAt i).bijective_map hu, h.pairQAt_inc i⟩

end Coeff.CrossZ
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
