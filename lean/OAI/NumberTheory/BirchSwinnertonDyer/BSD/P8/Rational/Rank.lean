module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.PermFixed
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Fixed-field formula for virtual multiplicity

We pair the relation of characters with the representation on points.
The permutation pairing is computed by Frobenius reciprocity, Galois descent
on points and averaging after extending scalars.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common _root_.Representation Representation
open scoped TensorProduct RepNotation

private theorem finrank_fixed {G V W : Type} [Group G] [Finite G]
    [AddCommGroup V] [AddCommGroup W]
    (ρ : Representation ℤ G V) (i : W →ₗ[ℤ] V) (hi : Function.Injective i)
    (fi : ∀ g y, ρ g (i y) = i y)
    (surj : ∀ x : V, (∀ g, ρ g x = x) → ∃ y, i y = x) :
    Module.finrank ℂ (ρ.baseChange ℂ).invariants =
      Module.finrank ℂ (ℂ ⊗[ℤ] W) := by
  classical
  let := Fintype.ofFinite G
  let j := i.baseChange ℂ
  have fj (z) : j z ∈ (ρ.baseChange ℂ).invariants := by
    intro g
    induction z using _root_.TensorProduct.inductionOn with
    | tmul => simp [j, fi]
    | add => simp_all only [map_add]
  symm
  refine (LinearEquiv.ofBijective (j.codRestrict _ fj) ⟨?_, ?_⟩).finrank_eq
  · have hj : Function.Injective j :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := ℂ) i hi
    exact fun _ _ e => hj (congrArg Subtype.val e)
  · have h (z) : ∑ g, ρ.baseChange ℂ g z ∈ LinearMap.range j := by
      induction z using _root_.TensorProduct.inductionOn with
      | tmul a x =>
        obtain ⟨y, hy⟩ := surj (∑ g, ρ g x) (fun g => by
          simp only [map_sum, ← Module.End.mul_apply, ← map_mul]
          exact Equiv.sum_comp (Equiv.mulLeft g) (fun h => ρ h x))
        exact ⟨a ⊗ₜ y, by simp [j, hy, TensorProduct.tmul_sum]⟩
      | add z w ih jh =>
        simp only [map_add, Finset.sum_add_distrib]
        exact add_mem ih jh
    rintro ⟨z, hz⟩
    rw [mem_invariants] at hz
    obtain ⟨w, hw⟩ := h z
    refine ⟨(Fintype.card G : ℂ)⁻¹ • w, Subtype.ext ?_⟩
    change j _ = z
    simp [hw, hz, ← Nat.cast_smul_eq_nsmul ℂ]

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [NumberField F] [NumberField K] [IsGalois K F]

open IntermediateField

theorem fixed_rank (A : AV K) (H : Subgroup Gal(F/K)) :
    Module.finrank ℂ ((A.ptsRep ℂ F).pull H.subtype).invariants =
      (A.bc (algebraMap K (fixedField H))).rank := by
  let E := fixedField H
  let i := (A.extend E F).toIntLinearMap
  let ρ := (ofDistribMulAction ℤ Gal(F/K) (A.pts F)).pull H.subtype
  rw [← AV.finrank_tensor_pts _ ℂ]
  refine finrank_fixed ρ i (A.extend_injective E F) ?_ ?_
  · intro g y
    let e := IsScalarTower.toAlgHom K E F
    have eq : g.val.toAlgHom.comp e = e := AlgHom.ext (fun x =>
      (mem_fixedField_iff H _).mp x.property g g.property)
    change A.mapPts g.val.toAlgHom (A.mapPts e y) = A.mapPts e y
    rw [GS.mapPts_mapPts, eq]
  · intro x hx
    refine A.gal_descend_of_tower x (fun σ => ?_)
    have hs : σ.restrictScalars K ∈ E.fixingSubgroup :=
      (mem_fixingSubgroup_iff E _).mpr (fun x hx => σ.commutes ⟨x, hx⟩)
    rw [show E.fixingSubgroup = H from fixingSubgroup_fixedField H] at hs
    exact hx ⟨_, hs⟩

theorem perm_multiplicity (A : AV K) (H : Subgroup Gal(F/K)) :
    A.twistMultiplicity 1 (perm ℂ H) =
      (A.bc (algebraMap K (fixedField H))).rank := by
  rw [AV.twistMultiplicity_one, ← fixed_rank]
  exact (permFixed H (A.ptsRep ℂ F)).finrank_eq

attribute [local instance] AV.fg

/-- Pair a rational expression for the virtual character with the
character on points. -/
theorem multiplicity (A : AV K) (U V : FiniteRep ℂ Gal(F/K))
    {ι : Type*} [Fintype ι] (H : ι → Subgroup Gal(F/K)) (b : ι → ℚ)
    (h : ∀ g, U.character g - V.character g =
      ∑ i, (b i : ℂ) * (perm ℂ (H i)).character g) :
    (A.twistMultiplicity 1 U.ρ : ℂ) - (A.twistMultiplicity 1 V.ρ : ℂ) =
      ∑ i, (b i : ℂ) * (A.bc (algebraMap K (fixedField (H i)))).rank := by
  classical
  let := Fintype.ofFinite Gal(F/K)
  simp_rw [← perm_multiplicity, AV.twistMultiplicity_one, ← character_hom_dim]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  unfold FiniteRep.character at h
  simp_rw [← mul_sub, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun g _ => ?_))
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
