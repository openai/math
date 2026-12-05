module

public import OAI.DifferentialTopology.OrientedSphereCharts
public import OAI.DifferentialTopology.Homotheties
public import Mathlib.Analysis.Normed.Module.Connected

/-! Orientations and isometries of Euclidean spheres. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X D : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

lemma diffeo_sphereIsometry {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (t : E ≃ₗᵢ[ℝ] F) :
    IsDiffeomorphism (sphereIsometry t) :=
  ⟨fun x => (inverseGerms_sphereIsometry t x).localDiffeoAt, ⟨(show LeftInverse _ _ from sphereIsometry_symm t).injective,
    (show LeftInverse _ _ from sphereIsometry_symm t.symm).surjective⟩⟩

lemma connected_unitSphere (h : 1 < finrank ℝ E) : ConnectedSpace (unitSphere E) :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere
    (by rw [← finrank_eq_rank]; exact_mod_cast h) _ zero_le_one)

variable {x : D} {K : Set D} {f g : D → unitSphere E}

lemma unitSphere_star
    (k : IsCompact K) (q : StarConvex ℝ x K) (m : x ∈ K)
    (a : DiffeoOn f K) (b : DiffeoOn g K) (d : 1 < finrank ℝ E) :
    ∃ e : unitSphere E ≃ₜ unitSphere E, IsDiffeomorphism ⇑e ∧ (⇑e ∘ f) =ᶠ[𝓝ˢ K] g := by
  let t : E ≃L[ℝ] D × ℝ := .ofFinrankEq (by
    have r := (a.localDiffeoAt x m).same
    rw [finrank_prod, finrank_self,← localDim_eq_finrank x, r, size_unitSphere])
  have := nontrivial_of_finrank_pos (lt_trans zero_lt_one d)
  have := connected_unitSphere d
  let r := outward t
  let l := orientationSign (Orientation.std D) r f x
  let u := orientationSign (Orientation.std D) r g x
  obtain ⟨w,z⟩ : ∃ w : E ≃ₗᵢ[ℝ] E,
      detSign w.toContinuousLinearEquiv.toContinuousLinearMap = l * u := by
    rcases Int.units_eq_one_or (l*u) with e|e
    · exact ⟨.refl ℝ E, by rw [e]; exact detSign_one E⟩
    obtain ⟨w, h⟩ := flip_det (E := E)
    exact ⟨w, (detSign_minus h).trans e.symm⟩
  let j := diffeo_sphereIsometry w
  let c := a.join (j.diffeoOn univ) (mapsTo_univ _ _)
  have eq : r.frameSign ((sphereIsometry w ∘ f) x) (differential (sphereIsometry w ∘ f) x) = r.frameSign (g x) (differential g x) := by
    rw [← orientationSign_read _ (b.localDiffeoAt _ m),← orientationSign_read _ (c.localDiffeoAt _ m),
      orientationSign_join _ r _ (a.localDiffeoAt _ m) (inverseGerms_sphereIsometry _ _).localDiffeoAt,
      show r = outward t from rfl, orientationSign_sphereIsometry, z,← mul_assoc]
    change l*l*u = u
    rw [Int.units_mul_self, one_mul]
  obtain ⟨s, n,-, h⟩ := move_starConvex k q m c b isPreconnected_univ univ_mem
    (mapsTo_univ _ _) (mapsTo_univ _ _) r eq
  exact ⟨j.toHomeomorph.trans s, j.join n.diffeo, h⟩

end DifferentialTopology

end

end

end OAI
