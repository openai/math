module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SelmerGm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ST
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateProduct

/-!
# Unbounded points

Kummer primitives over B_st from the Lie criterion (bounded case)
and the cyclotomic primitive (torus case).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open Hodge CategoryTheory
open scoped BSD.ModuleTop TensorProduct

variable {p : Nat.Primes}

namespace Hodge
variable (K : Base p) (V : CRep ℚ_[p] (GalAbs K))

lemma primitive_cyclotomic [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
    (h : ∀ g x, V.ρ g x = chiQp p (K.iota g) • x)
    (z : V.Z1) :
    HasPrimitive .st K V z := by
  let b := Module.finBasis ℚ_[p] V
  choose a ha ea using fun i => chi_primitive K (fun g => b.coord i (z g))
    ((IsModuleTopology.continuous_of_linearMap (b.coord i)).comp z.continuous)
    (fun g j => by rw [z.mul,h,map_add,map_smul]; rfl)
  refine ⟨∑ i, a i • Periods.pure p V (b i),fun l => ?_, fun g => ?_⟩
  · rw [Periods.sum_apply]
    exact (BDR.st p).sum_mem (fun i _ => (BDR.st p).mul_mem (ha i)
      ((BDR.st p).algebraMap_mem _))
  · rw [← b.sum_repr (z g),map_sum,map_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Periods.gal_smul,Periods.gal_pure,h,map_smul,
      smul_comm _ (chiQp p _), ← smul_assoc, ← sub_smul,ea,
      IsScalarTower.algebraMap_smul,map_smul]
    rfl

end Hodge
namespace GS

public lemma exists_standard_extension {F : Type} [Field F]
    (Y : GS F) [h : Y.IsSplitSemiAV] :
    ∃ (n : ℕ) (A : AV F) (i : splitTorus F (Fin n) ⟶ Y)
      (j : Y ⟶ A.toGS), SmoothExact i j := by
  obtain ⟨T,A,i,j,s,e⟩ := h.exists_split_extension
  obtain ⟨n,⟨u⟩⟩ := s.split
  exact ⟨n,A,u.inv ≫ i,j,e.of_iso u (.refl _) (.refl _) (by simp) (by simp)⟩

public lemma splitTorus_rho (K : Base p) (ι : Type) [Finite ι]
    (g : GalAbs K) (x : (splitTorus K ι).Vp p) :
    ((splitTorus K ι).VpRep p).ρ g x = chiQp p (K.iota g) • x := by
  apply (piVp p (fun _ : ι => Gm K)).injective
  funext i
  refine (piVp_apply p (fun _ : ι => Gm K) _ _).trans (Eq.trans ?_ (piVp_apply p (fun _ : ι => Gm K) _ _).symm)
  rw [map_smul]
  exact ((piπ _ i).onVpRep p |>.comm g x).trans (gm_rho K g _)

variable {K : Base p} {Y : GS K}

private lemma kummer_smul {x c} (h : Y.IsKummer p x c) (n : ℕ) :
    Y.IsKummer p (n • x) (n • c) := by
  induction n with
  | zero => simpa using isKummer_zero
  | succ _ ih => simpa only [succ_nsmul] using ih.add h

public lemma IsLieChart.hasPrimitive_st [Y.IsSplitSemiAV]
    {L} (h : Y.IsLieChart K L) (x c) (hc : Y.IsKummer p x c) :
    HasPrimitive .st K (Y.VpRep p) (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g) := by
  obtain ⟨r,A,i,j,e⟩ := Y.exists_standard_extension
  obtain ⟨n,hn,hb⟩ := e.exists_nsmul_sub_mem_bounded
  obtain ⟨t,ht⟩ := hb x
  let T := splitTorus K (Fin r)
  obtain ⟨z,hz⟩ := T.exists_isKummer p t
  have hp := (h ⟨_,ht⟩ _ ((kummer_smul hc n).sub (hz.map i))).hasPrimitive.st.add
    ((primitive_cyclotomic K (T.VpRep p) (splitTorus_rho K _)
      ((T.TpRep p).vpZ1 z)).map (i.onVpRep p))
  have hp' : HasPrimitive .st K (Y.VpRep p)
      ((n : ℚ_[p]) • (fun g => (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] c g)) := by
    convert hp using 1
    funext g
    change _ = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (n • c g - i.onTp p (z g)) +
      ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] i.onTp p (z g))
    rw [TensorProduct.tmul_sub,sub_add_cancel,Nat.cast_smul_eq_nsmul]
    exact (map_nsmul (TensorProduct.mk ℤ_[p] ℚ_[p] (Y.Tp p) 1) _ _).symm
  have := hp'.smul (n : ℚ_[p])⁻¹
  rwa [inv_smul_smul₀ (by exact_mod_cast hn)] at this

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
