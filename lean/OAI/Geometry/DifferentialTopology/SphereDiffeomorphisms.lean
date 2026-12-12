import Mathlib.Analysis.Normed.Module.Connected
import OAI.Geometry.DifferentialTopology.SphereCharts

/-!
Two regular embeddings of a compact star-convex set into a unit sphere agree near that set after an
ambient diffeomorphism.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {X D : Type}
 [TopologicalSpace X] [SmoothRetract X]
 [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]

lemma isDiffeomorphism_sphereIsometry {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (t : E ≃ₗᵢ[ℝ] F) :
    IsDiffeomorphism (sphereIsometry t) :=
  ⟨fun x => (smoothInverseAt_sphereIsometry t x).regularAt,
      ⟨(show LeftInverse _ _ from sphereIsometry_symm t).injective,
    (show LeftInverse _ _ from sphereIsometry_symm t.symm).surjective⟩⟩

lemma connected_unitSphere (h : 1 < finrank ℝ E) : ConnectedSpace (UnitSphere E) :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere
    (by rw [← finrank_eq_rank]; exact_mod_cast h) _ zero_le_one)

variable {x : D} {K : Set D} {f g : D → UnitSphere E}

lemma exists_diffeomorphism_sphere
    (k : IsCompact K) (q : StarConvex ℝ x K) (m : x ∈ K)
    (a : InjectiveRegularOn f K) (b : InjectiveRegularOn g K) (d : 1 < finrank ℝ E) :
    ∃ e : UnitSphere E ≃ₜ UnitSphere E, IsDiffeomorphism ⇑e ∧ (⇑e ∘ f) =ᶠ[𝓝ˢ K] g := by
  let t : E ≃L[ℝ] D × ℝ := .ofFinrankEq (by
    have r := (a.regularAt x m).dim_eq
    rw [finrank_prod, finrank_self, ← localDim_low x, r, localDim_unitSphere])
  have := nontrivial_of_finrank_pos (lt_trans zero_lt_one d)
  have := connected_unitSphere d
  let r := outward t
  let l := localSign (Orientation.std D) r f x
  let u := localSign (Orientation.std D) r g x
  obtain ⟨w, z⟩ : ∃ w : E ≃ₗᵢ[ℝ] E,
      detSign w.toContinuousLinearEquiv.toContinuousLinearMap = l * u := by
    rcases Int.units_eq_one_or (l*u) with e|e
    · exact ⟨.refl ℝ E, by rw [e]; exact detSign_one E⟩
    obtain ⟨w, h⟩ := exists_isometry_det_neg (E := E)
    exact ⟨w, (detSign_minus h).trans e.symm⟩
  let j := isDiffeomorphism_sphereIsometry w
  let c := a.compWith (j.injectiveRegularOn univ) (mapsTo_univ _ _)
  have eq :
      r.read ((sphereIsometry w ∘ f) x) (ambientDeriv (sphereIsometry w ∘ f) x) =
        r.read (g x) (ambientDeriv g x) := by
    rw [← localSign_read _ (b.regularAt _ m), ← localSign_read _ (c.regularAt _ m),
      localSign_compWith _ r _ (a.regularAt _ m) (smoothInverseAt_sphereIsometry _ _).regularAt,
      show r = outward t from rfl, localSign_sphereIsometry, z, ← mul_assoc]
    change l*l*u = u
    rw [Int.units_mul_self, one_mul]
  obtain ⟨s, n, -, h⟩ := isotopicOn_star_of_sign k q m c b isPreconnected_univ univ_mem
    (mapsTo_univ _ _) (mapsTo_univ _ _) r eq
  exact ⟨j.homeomorph.trans s, j.compWith n.isDiffeomorphism, h⟩

end

end OAI.Geometry.DifferentialTopology
