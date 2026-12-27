module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExtResidue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# An étale direction at an odd prime
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open CategoryTheory AlgebraicGeometry
open Common.Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open IsLocalRing

variable {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra ℚ K]

local notation "O" => LocalInt K
local notation "ι" => algebraMap (LocalInt K) K

open Complex (I)

omit [IsUltrametricDist K] in
private theorem y_turn {i : K} (hi : i^2 = -1) (P : refE.pts K) : y (turn hi P) = i * y P := by
  rw [turn, y_twist, show 3=2+1 from rfl, pow_succ, neg_sq, hi]; ring

private theorem map_turn {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    {i : K} (hi : i^2 = -1) (P : refE.pts K)
    (f : K →ₐ[ℚ] L) (j : L) (hj : j^2 = -1) (he : f i = j) :
    refE.mapPts f (turn hi P) = turn hj (refE.mapPts f P) := by
  unfold turn
  rw [map_twist]; simp [he]

private theorem turn_gI (P : refE.pts Qa) : turn iQbar_sq P = cm gI P := by
  apply refE.mapPts_injective qbarComplex
  rw [map_turn _ _ _ _ Complex.I_sq qbarComplex_iQbar, map_cm]
  obtain ⟨z,hz⟩ := wave_surjective (refE.mapPts qbarComplex P)
  rw [← hz, turn_wave, cmC_wave, gArch_gI, West.gRoot_ref]

namespace Special
variable [Fact (IsUnit (2 : LocalInt K))]
local notation "G" => grp (curve K)

variable (e : Qa →ₐ[ℚ] K)

omit [Fact (IsUnit (2 : O))] in
private theorem find : ∃ u : Oˣ, ι u.val = -(e iQbar) ∧ u.val^4 = 1 := by
  have h : (-e iQbar)^4 = 1 := by
    rw [show 4=2*2 from rfl, pow_mul, neg_sq, ← map_pow, iQbar_sq]; simp
  have n : ‖-e iQbar‖ = 1 :=
    IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h⟩)
  let t : O := ⟨-e iQbar, n.le⟩
  have ht : IsUnit t := LocalInt.isUnit_iff.mpr n
  exact ⟨ht.unit, rfl, Subtype.ext h⟩

variable {e} {u : (LocalInt K)ˣ} (hu : algebraMap (LocalInt K) K u.val = -(e iQbar)) (h : u.val^4 = 1)

private def tau (h : u.val^4 = 1) : G ≅ G := Change.iso (V:=curve K) (W:=curve K) _ (smul_modelR 1 u h)

include hu in
private theorem eqn (P : (G).pt ι) :
    norm ((tau h).hom.app ι P) = turn (i:=e iQbar)
      (by rw [←map_pow, iQbar_sq, map_neg, map_one]) (norm P) := by
  have hs : (e iQbar)^2 = -1 := by rw [←map_pow, iQbar_sq, map_neg, map_one]
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  have ht : (tau h).hom.app ι P ≠ 0 := by
    change (GS.isoPt (tau h) ι) P ≠ 0; simpa
  have m : x ((tau h).hom.app ι P) = _ ∧ y ((tau h).hom.app ι P) = _ :=
    xy_scale (U:=curve K) (V:=curve K) _ (smul_modelR 1 u h) ι P
  have coords (Q : (G).pt ι) : x (norm Q) = x Q ∧ y (norm Q) = y Q :=
    cast_xy (modelR_eq 1 ι) Q
  refine xy_ext ?_ ?_ ?_ ?_
  · exact EmbeddingLike.map_ne_zero_iff.mpr ht
  · exact EmbeddingLike.map_ne_zero_iff.mpr (EmbeddingLike.map_ne_zero_iff.mpr hne)
  · rw [x_turn, (coords _).1, (coords P).1, m.1, hu, neg_sq, hs, neg_one_mul]
  · rw [y_turn, (coords _).2, (coords P).2, m.2, hu, pow_succ, neg_sq, hs]
    ring

omit [Algebra ℚ K] in
private theorem etale (n : ℤ) (hn : IsUnit ((u⁻¹).val - n)) :
    Etale ((tau h).hom - n • 𝟙 G).scheme.left := by
  rw [GS.NatHom.etale_iff_lie, GS.sub_lie, GS.zsmul_lie, GS.id_lie]
  let L := dt (curve K)
  suffices ⇑(((tau h).hom.lie - n • LinearMap.id) : (G).Lie →ₗ[O] (G).Lie) =
      L.symm ∘ hn.unit.mulLeft ∘ L by
    rw [this]
    exact L.symm.bijective.comp (hn.unit.mulLeft.bijective.comp L.bijective)
  funext v
  apply L.injective
  rw [Function.comp_apply, L.apply_symm_apply]
  change L ((tau h).hom.lie v - n • v) = ((u⁻¹).val - n)*L v
  rw [map_sub, map_zsmul, sub_mul, zsmul_eq_mul]
  congr 1
  exact dt_change (U:=curve K) (V:=curve K) _ (smul_modelR 1 u h) v

include hu h in
private theorem survives (n : ℤ) (hn : IsUnit ((u⁻¹).val - n))
    (T : refE.pts Qa) (ht : cm gI T = n • T) (hne : T ≠ 0) :
    red (refE.mapPts e T) ≠ 0 := by
  let f := (tau h).hom - n • 𝟙 G
  have : Etale f.space.scheme.left := etale h n hn
  intro h0
  apply hne
  apply refE.mapPts_injective e
  apply integral.injective
  rw [map_zero, map_zero]
  refine f.space.ext_residue ?_ ?_
  · change red _ = (G).map _ _ 0
    rw [h0, map_zero]
  · change f.app _ _ = f.app _ 0
    apply extend.injective
    rw [map_zero, map_zero]
    change (G).map (g:=ι) ι rfl _ = _
    rw [← f.naturality]
    unfold f
    rw [GS.sub_app, GS.zsmul_app, GS.id_app, sub_eq_zero]
    apply norm.injective
    erw [eqn hu h, norm_integral, map_zsmul, norm_integral]
    rw [← map_turn iQbar_sq _ e _ _ rfl, turn_gI]
    rw [ht, map_zsmul]

theorem visible (e : Qa →ₐ[ℚ] K) (p : Primes)
    (hs : IsSquare (-1 : ZMod p)) :
    ∃ x, red (refE.mapPts e (tor p x)) ≠ 0 := by
  obtain ⟨u, hu, h⟩ := find e
  obtain ⟨n, hn, hv⟩ : ∃ n : ℤ, (n : ZMod p)^2=-1 ∧ IsUnit ((u⁻¹).val - n) := by
    obtain ⟨r, hr⟩ := hs
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
    have : IsUnit (((u⁻¹).val - n) + ((u⁻¹).val - (-n:ℤ))) := by
      rw [Int.cast_neg, sub_neg_eq_add]
      convert (Fact.out : IsUnit (2:O)).mul u⁻¹.isUnit using 1
      ring
    rcases isUnit_or_isUnit_of_isUnit_add this with e|e
    · exact ⟨n, by rw [hr, sq], e⟩
    exact ⟨-n, by rw [Int.cast_neg, neg_sq, hr, sq], e⟩
  refine ⟨gI + (n:Gd p), survives hu h n hv _ ?_ ?_⟩
  · rw [cm_tor, ←map_zsmul, zsmul_eq_mul, gCast_gI]
    congr 1
    ext <;> simp [←sq, hn]
  · intro he
    have hi := tor_injective p.prop.ne_zero (he.trans (map_zero _).symm)
    simpa using congrArg QuadraticAlgebra.im hi

end Special

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
