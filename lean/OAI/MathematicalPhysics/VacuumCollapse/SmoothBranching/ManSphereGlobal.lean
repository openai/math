module

public import Mathlib.Topology.IsLocalHomeomorph
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Local diffeomorphisms onto a sphere

A local diffeomorphism from a compact connected manifold to the sphere
of dimension at least two is a diffeomorphism. To see this without
calculating homotopy groups, pass to a covering and lift both
stereographic parametrizations; they can be made to agree over
the (connected) overlap. This gives a continuous section, enough
to conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false

open Set Function
open scoped ContDiff

variable {n : ℕ}

public theorem connected_overlap (hn : 2 ≤ n) :
    IsPathConnected ((stereo (n := n) true).source ∩ (stereo false).source) := by
  have h : 1 < Module.rank ℝ (V n) := by
    rw [← Module.finrank_eq_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact_mod_cast hn
  let e := stereo (n := n) true
  suffices (e.source ∩ (stereo false).source) = e.symm '' {0}ᶜ by
    rw [this]
    exact (isPathConnected_compl_singleton_of_one_lt_rank h _).image (continuous_stereo_symm _)
  ext x
  rw [mem_inter_iff, mem_stereo_iff_ne_pole false]
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨e x, fun he : e x = 0 => hx' ((e.left_inv hx).symm.trans (congrArg _ he)), e.left_inv hx⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.map_target (mem_univ y), fun he => hy (e.symm.injOn (mem_univ y) (mem_univ 0) he)⟩

theorem cover_section {X : Type*} [TopologicalSpace X] {p : X → sph n}
    (hn : 2 ≤ n) (cov : IsCoveringMap p) (hs : Surjective p) :
    ∃ g, Continuous g ∧ RightInverse g p := by
  classical
  obtain ⟨x, hx⟩ := (connected_overlap hn).nonempty
  obtain ⟨y, hy⟩ := hs x
  have lift (b : Bool) (hb : x ∈ (stereo b).source) :
      ∃ f, f x = y ∧ EqOn (p ∘ f) id (stereo b).source ∧ ContinuousOn f (stereo b).source := by
    obtain ⟨F, he, hf⟩ := (cov.existsUnique_continuousMap_lifts
      ⟨_, continuous_stereo_symm b⟩ (stereo b x) y (hy.trans ((stereo b).left_inv hb).symm)).exists
    exact ⟨F ∘ stereo b, he,
      fun z hz => (congrFun hf (stereo b z)).trans ((stereo b).left_inv hz),
      F.continuous.comp_continuousOn (stereo b).continuousOn⟩
  obtain ⟨f, fx, pf, cf⟩ := lift true hx.1
  obtain ⟨g, gx, pg, cg⟩ := lift false hx.2
  have he := cov.eqOn_of_comp_eqOn (connected_overlap hn).isConnected.isPreconnected
    (cf.mono inter_subset_left) (cg.mono inter_subset_right)
    (fun z hz => (pf hz.1).trans (pg hz.2).symm) hx (fx.trans gx.symm)
  let k z := if z ∈ (stereo true).source then f z else g z
  have kf : EqOn k f (stereo true).source := fun _ hz => ite_eq_left hz
  have kg : EqOn k g (stereo false).source := by
    intro z hz
    unfold k
    split
    · exact he ⟨‹_›, hz⟩
    · rfl
  have cover (z : sph n) : z ∈ (stereo true).source ∪ (stereo false).source :=
    stereo_cover.ge (mem_univ z)
  refine ⟨k, continuous_iff_continuousAt.mpr fun z => ?_, fun z => ?_⟩
  · rcases cover z with hz | hz
    · exact (cf.congr kf).continuousAt ((stereo _).open_source.mem_nhds hz)
    · exact (cg.congr kg).continuousAt ((stereo _).open_source.mem_nhds hz)
  · rcases cover z with hz | hz
    · exact (congrArg _ (kf hz)).trans (pf hz)
    · exact (congrArg _ (kg hz)).trans (pg hz)

public theorem bijective_of_local {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {p : X → sph n} (hn : 2 ≤ n) (hl : IsLocalHomeomorph p) : Bijective p := by
  have : NeZero n := ⟨by omega⟩
  have hc : IsClopen (range p) :=
    ⟨(isCompact_range hl.continuous).isClosed, hl.isOpenMap.isOpen_range⟩
  have hs : Surjective p := range_eq_univ.mp (hc.eq_univ (range_nonempty p))
  have cov := isLocalHomeomorph_iff_isCoveringMap.mp hl
  obtain ⟨g, cg, pg⟩ := cover_section hn cov hs
  have he : g ∘ p = id :=
    cov.eq_of_comp_eq (cg.comp hl.continuous) continuous_id
      (funext fun _ => pg _) (g (pole true)) (congrArg g (pg _))
  exact ⟨LeftInverse.injective (g := g) (congrFun he), hs⟩

public theorem global_inverse {M : Mfd n} [CompactSpace M] [ConnectedSpace M]
    {k : ℕ∞ω} {f : M → sph n} (hn : 2 ≤ n) (hk : 1 ≤ k) (hf : Cd M (sph n) k f)
    (hd : ∀ x, (jac M (sph n) f x).det ≠ 0) :
    Bijective f ∧ Cd (sph n) M k (invFun f) := by
  have hb : Bijective f := bijective_of_local hn fun x => by
    obtain ⟨e, he, he', -⟩ := (hf x).local_inverse' hk (hd x)
    exact ⟨e, he, he'⟩
  refine ⟨hb, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hb.2 y
  exact (hf x).cdAt_left_inverse hk (hd x) (.of_forall (leftInverse_invFun hb.1))

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph
