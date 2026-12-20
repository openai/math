module
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowAPI
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandJets

/-! # Generic stack service from model jet interpolation -/

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open scoped Matrix

public theorem rowStack [BandStack] : RowStackThm where
  surjective {ι} _ {E P} hp {n J} hJ {k} hk y := by
    have hk' (i) : k i < n :=
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (k j))
        (Finset.mem_univ i)) hk
    have surj (i) : ∃ x, cutRows (k i) (J i) *ᵥ x = fun j => y ⟨i,j⟩ := by
      obtain ⟨x,hx⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr (hJ i).unit)
        (fun j => if h : j.val < k i then y ⟨i,⟨j,h⟩⟩ else 0)
      refine ⟨x, funext fun j => ?_⟩
      rw [cutRows_mulVec_le _ _ (hk' i).le, hx]
      simp
    choose x hx using surj
    obtain ⟨a,ha⟩ := E.bandJets_stack_surjective (fun i => (P i).toProj)
      (fun _ _ he => hp ((E.project KB).injective
        (Proj.map_injective (IsLocalRing.residue KB).injective he)))
      k hk (fun i => E.bandJets (P i).toProj n (k i) *ᵥ x i)
    refine ⟨a, ?_⟩
    funext ⟨i,j⟩
    have hz : cutRows (k i) (J i) *ᵥ (a - x i) = 0 := by
      rw [(hJ i).van (hk' i), ← bandJets_van, Matrix.mulVec_sub, ha, sub_self]
    rw [Matrix.mulVec_sub, sub_eq_zero, hx] at hz
    exact congrFun hz j

end OAI.NumberTheory.BSD.RADCOM.Curve
