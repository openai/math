module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OneMotive.MarkAway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NoSmallTor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MapTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Analytic.TopGroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded

/-!
# Small endpoints at the fixed place

For an integral vector whose division endpoint over Cp is small,
the residual vector is invariant. For boundary a multiple of
a bounded mark, it is thus the corresponding multiple of the invariant
marking lift (at large coefficient primes).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common

open Hodge
open scoped Analytic

variable (p : Nat.Primes)

def cpProlong : AlgebraicClosure ℚ →ₐ[ℚ] Cp p :=
  (IsScalarTower.toAlgHom ℚ (PadicAlgCl p) (Cp p)).comp (ratPlace p).prolong

lemma norm_cpProlong (z) : ‖cpProlong p z‖ = @norm (PadicAlgCl p) _ ((ratPlace p).prolong z) :=
  norm_algebraMap' (Cp p) _

namespace GS

variable (Y : GS ℚ) [Y.IsSemiAV]

private lemma exists_free_nbhd :
    ∃ H : AddSubgroup (Y.pts (Cp p)), IsOpen (H : Set (Y.pts (Cp p))) ∧
      Module.IsTorsionFree ℤ H := by
  unfold pts
  rw [IsScalarTower.algebraMap_eq ℚ ℚ_[p] (Cp p)]
  exact (Y.bc _).no_small_torsion _
    (AddMonoidHomClass.isometry_of_norm _ (norm_algebraMap' (Cp p)))

omit [Y.IsSemiAV] in
private lemma cp_gal (g : Gp p) (x : Y.pts (AlgebraicClosure ℚ)) :
    Y.mapPts (cpProlong p) ((ratPlace p).loc g • x) =
      Y.mapPts (MulSemiringAction.toAlgHom ℚ (Cp p) g) (Y.mapPts (cpProlong p) x) := by
  rw [smul_pts, mapPts_mapPts, mapPts_mapPts]
  apply congrArg (fun i => Y.mapPts i x)
  ext z
  change algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong ((ratPlace p).loc g z)) =
    g • algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong z)
  rw [Cp.smul_algebraMap]
  exact congrArg _ (GalAbs.restrict_apply ..)

/-- In a small neighborhood in Cp, any algebraic point dividing a
rational point is already fixed at the given place. -/
theorem tiny_invariant :
    ∃ U ∈ 𝓝 (0 : Y.pts (Cp p)), ∀ x : Y.pts (AlgebraicClosure ℚ),
      Y.mapPts (cpProlong p) x ∈ U → ∀ n : ℕ, n ≠ 0 → ∀ y,
      n • x = Y.extend ℚ (AlgebraicClosure ℚ) y →
      ∀ g : Gp p, (ratPlace p).loc g • x = x := by
  obtain ⟨H,hH,hT⟩ := Y.exists_free_nbhd p
  let a := fun z : Gp p × Y.pts (Cp p) =>
    Y.mapPts (MulSemiringAction.toAlgHom ℚ (Cp p) z.1) z.2
  have hc : Continuous a := Y.space.continuous_map_varying _
    (fun z => (MulSemiringAction.toAlgHom ℚ (Cp p) z.1).comp_algebraMap)
    (continuous_fst.fst.smul continuous_snd) continuous_snd
  have hp : Set.univ ×ˢ {0} ⊆ a ⁻¹' (H : Set (Y.pts (Cp p))) := by
    rintro ⟨g,x⟩ ⟨-,hx⟩
    change x = 0 at hx
    subst x
    simp [a]
  obtain ⟨_,U,_,ho,he,h0,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (hH.preimage hc) hp
  refine ⟨U, ho.mem_nhds (h0 rfl), fun x hx n hn y hy g => ?_⟩
  have hm (σ : Gp p) : Y.mapPts (cpProlong p) ((ratPlace p).loc σ • x) ∈ H := by
    rw [cp_gal]
    exact @hsub (σ,_) ⟨he (Set.mem_univ _), hx⟩
  apply Y.mapPts_injective (cpProlong p)
  let z : H := ⟨_, hm g⟩
  let w : H := ⟨Y.mapPts (cpProlong p) x, by simpa only [map_one, one_smul] using hm 1⟩
  change z.val = w.val
  apply congrArg Subtype.val
  apply smul_right_injective _ (show (n : ℤ) ≠ 0 by exact_mod_cast hn)
  apply Subtype.ext
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  change n • Y.mapPts _ _ = n • Y.mapPts _ _
  rw [← map_nsmul, ← map_nsmul, smul_comm n, hy, smul_extend]

end GS

namespace OneMotive

variable {Y : GS ℚ} [Y.IsSemiAV] {a : Shape} (M : OneMotive Y a)

open _root_.Matrix Matrix

/-- Tiny endpoints force the vector to be the residual invariant lift of
its boundary. Used with `Columns.TinySpec`. -/
lemma tiny_primAway :
    ∃ U ∈ 𝓝 (0 : Y.pts (Cp p)),
      ∀ᶠ ℓ : Nat.Primes in cofinite, ∀ i, M.point i ∈ Y.boundedAt p →
      ∀ n (r : ℤ) (v : M.shape → ℤ), M.proj v = Pi.single i r →
      Y.mapPts (cpProlong p) (M.endpoint (ℓ.val ^ n) v) ∈ U →
      ∀ j, (v j : ZMod (ℓ.val ^ n)) = r * PadicInt.toZModPow n (M.primAwayInt p ℓ i j) := by
  obtain ⟨U,hU,h⟩ := Y.tiny_invariant p
  refine ⟨_, hU, ?_⟩
  filter_upwards [M.eventually_primAwayInt_mod p] with ℓ hℓ i hi n r v hp hx j
  have hn := pow_ne_zero n ℓ.prop.ne_zero
  have he := h (M.endpoint (ℓ.val ^ n) v) hx _ hn _ (M.smul_endpoint hn v)
  refine congrFun (hℓ i hi n r (fun j => v j) ?_ ?_) j
  · ext k
    change ((M.proj v k : ℤ) : ZMod (ℓ.val ^ n)) = _
    rw [hp]
    by_cases hk : k = i <;> simp [hk]
  · intro g
    have hh : M.Transform ((ratPlace p).loc g) (ℓ.val ^ n) v v :=
      ⟨rfl, (he g).symm⟩
    ext k
    have hk := ((transform_iff ℓ).mp hh).2 k
    rw [RingHom.map_mulVec] at hk
    simpa only [Function.comp_def, map_intCast] using! hk

lemma exists_tiny_multiple (i : a) (hi : M.point i ∈ Y.boundedAt p)
    (V : Set (Y.pts (Cp p))) (hV : V ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧
      Y.extend ℚ (Cp p) (M.points (Pi.single i (n : ℤ))) ∈ V := by
  let Y' := Y.bc (algebraMap ℚ ℚ_[p])
  let x : Y'.bounded := ⟨Y.extend ℚ ℚ_[p] (M.point i), hi⟩
  have hc : Continuous (fun y : Y'.bounded => Y.extend ℚ_[p] (Cp p) y.val) :=
    Y.continuous_extend.comp continuous_subtype_val
  have h : ∀ᶠ y : Y'.bounded in 𝓝 0, Y.extend ℚ_[p] (Cp p) y.val ∈ V :=
    hc.continuousAt (by simpa only [AddSubgroup.coe_zero, map_zero] using! hV)
  obtain ⟨n,hn,hx⟩ :=
    (((mapClusterPt_zero_atTop_nsmul x).frequently h).and_eventually
      (eventually_gt_atTop 0)).exists
  refine ⟨n,hx.ne', ?_⟩
  change Y.extend ℚ_[p] (Cp p) (n • Y.extend ℚ ℚ_[p] (M.point i)) ∈ V at hn
  rw [map_nsmul, GS.extend_extend, ← map_nsmul] at hn
  simpa using hn

end OneMotive
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
