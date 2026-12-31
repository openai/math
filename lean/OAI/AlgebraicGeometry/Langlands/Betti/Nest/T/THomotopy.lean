module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TLow
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TPort
public import OAI.AlgebraicGeometry.Langlands.Betti.Window
public import Mathlib.Analysis.Convex.Contractible

/-! # Homotopy invariance of T on compacta -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

namespace T
open EtaleTheory Function Set Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Ab} {n : ℕ}

section
variable [T2Space X] [CompactSpace X]

def edge (u : (T (Y × X) A).H n) (y : Y) : (T X A).H n :=
  (pull A (show Continuous (fun x => (y, x)) by fun_prop)).H n u

omit [T2Space X] [CompactSpace X] in
lemma pull_congr_H {f g : X → Y} {cf : Continuous f} {cg : Continuous g}
    (u : (T Y A).H n) (e : ∀ x, f x = g x) :
    (pull A cf).H n u = (pull A cg).H n u := by
  rw [pull_congr (cf' := cg) e]

/-- Restricting a class on Y × X along {y} × X gives a class
locally constant in y. Indeed near such a compact slice the original
class agrees with that pulled from X. -/
lemma constant_edge [T2Space Y] (u : (T (Y × X) A).H n) :
    IsLocallyConstant (edge u) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have cf : Continuous (fun z : Y × X => (y, z.2)) := by fun_prop
  let v := (pull A cf).H n u
  let K : Set (Y × X) := {y} ×ˢ univ
  have e : restrict u K = restrict v K := by
    unfold restrict v
    rw [pull_pull]
    exact pull_congr_H _ fun z => Prod.ext z.2.1 rfl
  obtain ⟨U, o, h, E⟩ := restrict_near _ _ (isCompact_singleton.prod isCompact_univ) e
  obtain ⟨V, W, oV, -, hy, hW, g⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ o h
  filter_upwards [oV.mem_nhds (hy rfl)] with z hz
  have cj : Continuous (fun x => (⟨(z, x), g ⟨hz, hW trivial⟩⟩ : U)) := by fun_prop
  have d := congrArg ((pull A cj).H n) E
  unfold restrict v at d
  rw [pull_pull, pull_pull, pull_pull] at d
  exact d

lemma homotopy {f g : C(X, Y)} (h : f.Homotopic g) (u : (T Y A).H n) :
    (pull A f.continuous).H n u = (pull A g.continuous).H n u := by
  obtain ⟨H⟩ := h
  have e := (constant_edge ((pull A H.continuous).H n u)).apply_eq_of_preconnectedSpace 0 1
  unfold edge at e
  rw [pull_pull, pull_pull] at e
  exact (pull_congr_H u fun x => (H.apply_zero x).symm).trans
    (e.trans (pull_congr_H u fun x => H.apply_one x))

omit [T2Space X] [CompactSpace X] in
lemma constant_pull (y : Y) (u : (T Y A).H (n + 1)) :
    (pull A (ContinuousMap.const X y).continuous).H (n + 1) u = 0 := by
  let i := ContinuousMap.const X ()
  let j := ContinuousMap.const Unit y
  refine (pull_congr_H (cg := j.continuous.comp i.continuous) u fun _ => rfl).trans ?_
  rw [← pull_pull j.continuous i.continuous, pos_pt ((pull A j.continuous).H _ u), map_zero]

lemma contractible [ContractibleSpace X] (u : (T X A).H (n + 1)) : u = 0 := by
  obtain ⟨x, h⟩ := id_nullhomotopic X
  have d := (homotopy h u).trans (constant_pull ..)
  change (pull A continuous_id).H _ u = _ at d
  rw [pull_id, Cx.Hom.id_H] at d
  exact d

end

open Metric

lemma box [PlotSpace X] [Nice X] (x : X) (U : Set X) (h : U ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCompact K ∧ ContractibleSpace K := by
  obtain ⟨m, e, hx⟩ := Nice.patch x
  let z := e.symm x
  have hz : z ∈ e.source := e.map_target hx
  have eq : e z = x := e.right_inv hx
  rw [← eq] at h ⊢
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (e.open_source.mem_nhds hz) ((e.continuousAt hz).preimage_mem_nhds h))
  have sub := hs.trans inter_subset_left
  refine ⟨_, e.image_mem_nhds hz (closedBall_mem_nhds _ hr),
    image_subset_iff.mpr (hs.trans inter_subset_right),
    (isCompact_closedBall ..).image_of_continuousOn (e.continuousOn.mono sub), ?_⟩
  exact (e.homeomorphOfImageSubsetSource sub rfl).contractibleSpace_iff.mp
    ((convex_closedBall z r).contractibleSpace ⟨z, mem_closedBall_self hr.le⟩)

lemma restrict_positive [T2Space Y] {K : Set Y} (hk : IsCompact K) [ContractibleSpace K]
    {f : X → Y} (cf : Continuous f) (g : ∀ x, f x ∈ K)
    (u : (T Y A).H (n + 1)) : (pull A cf).H (n + 1) u = 0 := by
  have := isCompact_iff_compactSpace.mp hk
  refine (pull_congr_H
    (cg := continuous_subtype_val.comp (cf.subtype_mk g)) u (fun _ => rfl)).trans ?_
  rw [← pull_pull continuous_subtype_val (cf.subtype_mk g)]
  rw [contractible ((pull A continuous_subtype_val).H _ u), map_zero]

/-- H¹ vanishes on ℂ by exhaustion. -/
lemma complex (u : (T ℂ A).H 1) : u = 0 := by
  apply directed_open (fun n : ℕ => ball 0 (n + 1)) (fun _ => isOpen_ball) ?_ ?_ ?_
    0 (fun n => mem_ball_self (by positivity)) u
  · intro i
    have : ContractibleSpace (closedBall (0 : ℂ) (i + 1)) :=
      (convex_closedBall ..).contractibleSpace ⟨_, mem_closedBall_self (by positivity)⟩
    exact restrict_positive (isCompact_closedBall _ _) continuous_subtype_val
      (fun x => ball_subset_closedBall x.2) u
  · exact Monotone.directed_le (fun _ _ e => ball_subset_ball (by gcongr))
  · intro x
    obtain ⟨n, h⟩ := exists_nat_gt (dist x 0)
    exact ⟨n, h.trans (lt_add_one _)⟩
  · exact fun _ => isPreconnected_iff_preconnectedSpace.mp (convex_ball ..).isPreconnected

end T
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
