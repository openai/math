import Mathlib.Topology.MetricSpace.HausdorffDimension
import OAI.Geometry.Manifold.PartialDiffeomorph

/-!
For a smooth map between finite-dimensional real spaces, the Hausdorff dimension of the set of
regular zeros is at most the dimension of the source minus that of the target.
-/

namespace OAI.Analysis.Transversality.JetInterpolation

set_option maxRecDepth 8000
open scoped ContDiff _root_.Topology Manifold NNReal
open Filter Set Function OAI.Geometry.Manifold.PartialDiffeomorph
noncomputable section

open Module

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {S : Set E}

lemma dimH_le_of_locally {n}
    (h : ∀ x ∈ S, ∃ u ∈ 𝓝 x, dimH (S ∩ u) ≤ n) :
    dimH S ≤ n := by
  choose u i j using h
  obtain ⟨t, c, k⟩ := IsLindelof.elim_nhds_subcover' .of_coe u i
  let f := fun x : S => S ∩ u x x.prop
  calc dimH S ≤ dimH (⋃ x ∈ t,f x) := dimH_mono fun _ hx =>
           let ⟨v, w, m⟩ := mem_iUnion₂.mp (k hx)
           mem_iUnion₂.mpr ⟨v, w, hx, m⟩
       _ ≤ n := (dimH_bUnion c f).le.trans <| iSup₂_le fun x _ => j x x.prop

lemma dimH_le_of_regular_equations
    (f : E → F)
    (sm : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (a : ∀ x ∈ S, Surjective (fderiv ℝ f x))
    (u : ∀ x ∈ S, f x = 0) :
    dimH S ≤ (↑(finrank ℝ E - finrank ℝ F)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  apply dimH_le_of_locally
  intro x hx
  obtain ⟨R, k⟩ := (fderiv ℝ f x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (a x hx))
  let d := (fderiv ℝ f x).toLinearMap
  let r : E →ₗ[ℝ] E := LinearMap.id - R ∘ₗ d
  have dk (w) : d (R w) = w := DFunLike.congr_fun k w
  let s := r.codRestrict d.ker (fun v => by
    change d (v - R (d v)) = 0
    rw [map_sub, dk, sub_self])
  let p := s.toContinuousLinearMap
  let T := fun v => (f v, p v)
  let J := (fderiv ℝ f x).prod p
  have mem_inv : (fderiv ℝ T x).IsInvertible := by
    have i : HasFDerivAt T J x :=
      (((sm _ hx).self_of_nhds.differentiableAt (by simp)).hasFDerivAt).prodMk p.hasFDerivAt
    rw [i.fderiv]
    refine ⟨ContinuousLinearEquiv.ofBijective J
      (LinearMap.ker_eq_bot.mpr ?_) (LinearMap.range_eq_top.mpr ?_), rfl⟩
    · apply injective_iff_map_eq_zero _ |>.mpr
      intro y h
      have t : y - R (d y) = 0 := congrArg Subtype.val (congrArg Prod.snd h)
      rwa [show d y = 0 from congrArg Prod.fst h, map_zero, sub_zero] at t
    · rintro ⟨v, w, hw⟩
      refine ⟨w+R v, Prod.ext ?_ (Subtype.ext ?_)⟩
      · change d (w+R v) = v
        rw [map_add, LinearMap.mem_ker.mp hw, zero_add, dk]
      · change w+R v - R (d (w+R v)) = w
        rw [d.map_add, LinearMap.mem_ker.mp hw, zero_add, dk, add_sub_cancel_right]
  obtain ⟨Φ, j, ρ⟩ := Geometry.Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (E := E)
    ((sm x hx).mono fun y z => z.prodMk p.contDiff.contDiffAt) mem_inv
  let L : d.ker → F × d.ker := Prod.mk 0
  refine ⟨Φ.source, Φ.open_source.mem_nhds j, ?_⟩
  apply (dimH_mono (t := (Φ.symm ∘ L) '' (L ⁻¹' Φ.target)) ?_).trans
  · refine (dimH_image_le_of_locally_lipschitzOn ?_).trans
      ((dimH_mono (subset_univ _)).trans ?_)
    · intro y hy
      obtain ⟨C, K, k, z⟩ := (((Φ.symm.contMDiffAt hy).contDiffAt.comp y
        (contDiffAt_const.prodMk contDiffAt_id)).of_le
        (by simp : 1 ≤ (∞ : WithTop ENat))).exists_lipschitzOnWith
      exact ⟨C, K, mem_nhdsWithin_of_mem_nhds k, z⟩
    · have y := d.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (a x hx), finrank_top] at y
      rw [Real.dimH_univ_eq_finrank]
      exact_mod_cast (by omega : finrank ℝ d.ker ≤ _)
  · rintro y ⟨hy, r⟩
    have g : L (p y) = Φ y := by
      rw [← ρ r]
      exact Prod.ext (u y hy).symm rfl
    exact ⟨_, g.symm ▸ Φ.mem_target r, by rw [comp_apply, g, Φ.symm_apply_apply r]⟩

end

end OAI.Analysis.Transversality.JetInterpolation
