module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cup

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair
open Function Module

variable {K : Type} [Field K] {p : Nat.Primes}
    {V W : CRep ℚ_[p] (GalAbs K)} {n : ℤ}

@[expose] def PerfectOn (P : Pair V W (tateQ K p n))
    (L : V.ZLattice p) (M : W.ZLattice p) : Prop :=
  ∃ Q : Pair L.T M.T (tateZ K p n), Bijective Q.map ∧
    ∀ x y, P.map (L.inc x) (M.inc y) = algebraMap ℤ_[p] ℚ_[p] (Q.map x y)

namespace PerfectOn

variable {P : Pair V W (tateQ K p n)}
    {L : V.ZLattice p} {M : W.ZLattice p}

lemma flip (h : P.PerfectOn L M) : P.flip.PerfectOn M L := by
  obtain ⟨Q,hQ,e⟩ := h
  exact ⟨Q.flip, ((evalEquiv ℤ_[p] M.T).trans (LinearEquiv.ofBijective Q.map hQ).dualMap).bijective,
    fun y x => e x y⟩

lemma injective (h : P.PerfectOn L M) : Injective P.map := by
  obtain ⟨Q,hQ,e⟩ := h
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨r,u,hu⟩ := L.invertsP.surj x
  have hz : u = 0 := by
    apply hQ.1
    rw [map_zero]
    ext y
    change Q.map u y = (0 : ℤ_[p])
    have hi : Injective (algebraMap ℤ_[p] ℚ_[p]) := Subtype.val_injective
    apply hi
    rw [← e, hu, map_nsmul, hx, smul_zero, LinearMap.zero_apply, map_zero]
  rw [hz, map_zero, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at hu
  exact (smul_eq_zero.mp hu.symm).resolve_left
    (Nat.cast_ne_zero.mpr (pow_ne_zero r p.2.ne_zero))

private lemma le (h : P.PerfectOn L M) : finrank ℚ_[p] V ≤ finrank ℚ_[p] W := by
  have := M.invertsP.finite
  exact (LinearMap.finrank_le_finrank_of_injective h.injective).trans_eq Subspace.dual_finrank_eq

lemma finrank_eq (h : P.PerfectOn L M) : finrank ℚ_[p] V = finrank ℚ_[p] W :=
  le_antisymm (le h) (le h.flip)

lemma bijective (h : P.PerfectOn L M) : Bijective P.map := by
  have := L.invertsP.finite
  have := M.invertsP.finite
  exact ⟨h.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h.finrank_eq.trans Subspace.dual_finrank_eq.symm)).mp h.injective⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Pair.PerfectOn
