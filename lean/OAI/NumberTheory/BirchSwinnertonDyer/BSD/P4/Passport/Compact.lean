module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Layout

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open Topology CategoryTheory Filter Common TruncPath P2
open scoped Analytic

private theorem Safe.point_set (D : Desk) {s : Set (D.XΩ.pts Ω)} (h : Safe s) :
    ∃ K : Set D.Pt, IsCompact K ∧ ∀ γ x, x ∈ s → D.spot γ x ∈ K := by
  have bound (a : D.X.Func) :
      ∃ B : ℝ, ∀ γ x, x ∈ s → ‖D.X.eval (D.spot γ x) a‖ ≤ B := by
    obtain ⟨b, hb⟩ := h (D.X.funcBc D.toΩ a)
    obtain ⟨B, -, hB⟩ := b.exists_bound
    refine ⟨Real.exp B, fun γ x hx => ?_⟩
    rw [D.spot_eq, Sch.eval_map_apply, ← Sch.eval_funcBc D.toΩ x a]
    apply le_trans (b := (ArchSector.toPlace γ).1.abs _)
    · exact (ArchSector.toPlace_abs γ _).ge
    exact (hb x hx _).trans (Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _)))
  choose B hb using bound
  have : D.X.Aff := ⟨AlgebraicGeometry.isAffine_of_isAffineHom D.X.scheme.hom⟩
  -- Take product coordinates on a spectrum as in [`LogNormUnique`](../../Common/LogNormUnique.lean).
  let Y := Sch.spec (algebraMap D.k D.X.Func)
  have cont : Continuous (fun y : Y.pt D.inc => D.X.map y.val y.property D.X.gpt) :=
    (D.X.ofPt D.X.gpt).continuous_app _
  refine ⟨_, (Sch.isClosedEmbedding_spec.isCompact_preimage
    (isCompact_pi_infinite fun a => isCompact_closedBall (0 : ℂ) (B a))).image cont, ?_⟩
  intro γ x hx
  refine ⟨⟨D.X.eval _, Sch.eval_over _⟩, fun a => ?_, Sch.map_eval_gpt _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hb a γ x hx

theorem Desk.pose_cover (D : Desk) :
    IsQuotientCoveringMap (Univ.proj (a := D.src)) (Loop D.src) := by
  let := D.pathConnected
  let := D.X.locallyPathConnected_pt D.inc
  apply Univ.covering
  intro x
  obtain ⟨e, hx, -⟩ := D.X.exists_chart_one x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  refine ⟨_, ?_, e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hsub, ?_⟩
  · exact ⟨_, Metric.mem_ball_self hr, e.left_inv hx⟩
  · have := (convex_ball (e x) r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
    exact (e.symm.homeomorphOfImageSubsetSource hsub rfl).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Safe vertices admit poses in a common compact across sectors. -/
theorem Safe.exists_compact (D : Desk) {s : Set (D.XΩ.pts Ω)} (h : Safe s) :
    ∃ K : Set D.Pose, IsCompact K ∧
      ∀ γ x, x ∈ s → ∃ u ∈ K, u.proj = D.spot γ x := by
  obtain ⟨K, hc, hK⟩ := h.point_set D
  let := D.pathConnected
  let := D.X.locallyCompact_pt D.inc
  suffices ∃ L : Set D.Pose, IsCompact L ∧ K ⊆ Univ.proj '' L by
    obtain ⟨L, hL, h⟩ := this
    exact ⟨L, hL, fun γ x hx => h (hK _ _ hx)⟩
  clear hK
  apply hc.induction_on (p := fun K => ∃ L : Set D.Pose, IsCompact L ∧ K ⊆ Univ.proj '' L)
  · exact ⟨∅, isCompact_empty, Set.empty_subset _⟩
  · rintro _ _ h ⟨L, hL, h'⟩
    exact ⟨L, hL, h.trans h'⟩
  · rintro _ _ ⟨L, hL, h⟩ ⟨L', hL', h'⟩
    refine ⟨_, hL.union hL', ?_⟩
    rw [Set.image_union]
    exact Set.union_subset_union h h'
  · intro x _
    obtain ⟨u, rfl⟩ := Univ.surjective_proj (a := D.src) x
    obtain ⟨e, he, heq⟩ := D.pose_cover.isCoveringMap.isLocalHomeomorph u
    rw [heq]
    obtain ⟨t, ht, hu, ht'⟩ := exists_compact_subset e.open_target (e.map_source he)
    refine ⟨t, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hu), _,
      ht.image_of_continuousOn (e.continuousOn_symm.mono ht'), fun x hx => ?_⟩
    exact ⟨_, Set.mem_image_of_mem _ hx, e.right_inv (ht' hx)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
