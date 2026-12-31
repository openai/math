module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools -- internal
import Mathlib.Topology.Homotopy.Lifting -- internal
import Mathlib.Analysis.Convex.Contractible

-- internal

/-!
# The sphere covering argument in V B3 (dimension two)

The compact local homeomorphism gives a covering. Lift from both
stereographic charts using the same basepoint. Their overlap is
connected so lifts agree there, giving a global right inverse. By
uniqueness again (and connectedness upstairs) it's also a left inverse.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set

-- begin internal

open Filter Function Topology

private lemma coverSphere {f : X 3 → X 3}
    (hf : MapsTo f (shell 3) (shell 3)) (hr : COn 1 f (shell 3))
    (hs : ∀ p ∈ shell 3, SkyRank f p) :
    IsCoveringMap (hf.restrict _ _ _) := by
  let F := hf.restrict _ _ _
  have loc := fun p : shell 3 => (hs p p.property).localMap p.property (hr p p.property)
    (eventually_mem_nhdsWithin.mono fun _ hx => hf hx)
  have mapEq (p) : map F (𝓝 p) = 𝓝 (F p) := by
    apply map_injective Subtype.val_injective
    rw [map_map, map_nhds_subtype_val]
    change map (f ∘ Subtype.val) _ = _
    rw [← map_map, map_nhds_subtype_val]
    exact (loc p).2
  have op : IsOpenMap F := isOpenMap_iff_nhds_le.mpr fun p => (mapEq p).ge
  have co : Continuous F := continuous_iff_continuousAt.mpr fun p => (mapEq p).le
  have := isCompact_iff_compactSpace.mp (isCompact_shell 3)
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro p
  obtain ⟨s, sm, si⟩ := (loc p).1
  rw [← map_nhds_subtype_val, mem_map] at sm
  obtain ⟨u, su, ou, pu⟩ := mem_nhds_iff.mp sm
  refine ⟨u, ou.mem_nhds pu, .of_continuous_injective_isOpenMap
    (co.comp continuous_subtype_val) ?_ (op.domRestrict ou)⟩
  intro x y he
  exact Subtype.ext (Subtype.ext (si (su x.2) (su y.2) (congrArg Subtype.val he)))

private lemma connected_both (b c : Bool) :
    IsPreconnected (stereoDom (d := 2) b ∩ stereoDom c) := by
  let D : Set (X 2) := unstereo b ⁻¹' {stereoPole c}
  have hi : Injective (unstereo b : X 2 → _) := LeftInverse.injective (stereo_unstereo b)
  have hd : D.Countable := (countable_singleton _).preimage hi
  have hn : 1 < Module.rank ℝ (X 2) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simp [X]
  rw [show stereoDom b ∩ stereoDom c = unstereo b '' Dᶜ from ?_]
  · exact (hd.isConnected_compl_of_one_lt_rank hn).isPreconnected.image _
      (continuous_unstereo b).continuousOn
  ext x
  constructor
  · rintro ⟨h, h', ne⟩
    exact ⟨_, (show unstereo b (stereo b x) ≠ _ from by rwa [unstereo_stereo h]),
      unstereo_stereo h⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨unstereo_mem b y, (unstereo_mem b y).1, hy⟩

private lemma covBij {F : shell 3 → shell 3} (cov : IsCoveringMap F) : Bijective F := by
  have : ConnectedSpace (shell 3) :=
    isConnected_iff_connectedSpace.mp (isPathConnected_shell (by decide)).isConnected
  have := isCompact_iff_compactSpace.mp (isCompact_shell 3)
  have surj : Surjective F := range_eq_univ.mp (IsClopen.eq_univ
    ⟨(isCompact_range cov.continuous).isClosed, cov.isOpenMap.isOpen_range⟩ (range_nonempty F))
  -- Lift inverse in the two charts, matching over basepoint x.
  let x : shell 3 := ⟨_, axis_mem_shell 1⟩
  have hx (b) : x.val ∈ stereoDom (d := 2) b := by
    refine mem_stereoDom.mpr ⟨x.property, ?_⟩
    change 0 < 1 - _ * (Pi.single (1 : Fin 3) (1 : ℝ) : X 3) 0
    simp
  obtain ⟨e, he⟩ := surj x
  have loc (b : Bool) : ∃ g : X 3 → shell 3, g x = e ∧
      ∀ y ∈ stereoDom (d := 2) b, ContinuousAt g y ∧ (F (g y)).val = y := by
    let i : C(X 2, shell 3) := ⟨fun y => ⟨_, (unstereo_mem b y).1⟩,
      (continuous_unstereo b).subtype_mk _⟩
    obtain ⟨lift, h0, h⟩ := (cov.existsUnique_continuousMap_lifts i (stereo b x.val) e
      (he.trans (Subtype.ext (unstereo_stereo (hx b)).symm))).exists
    refine ⟨lift ∘ stereo b, h0, fun y hy => ⟨lift.continuous.continuousAt.comp
      (continuousAt_stereo hy), ?_⟩⟩
    exact (congrArg Subtype.val (congrFun h (stereo b y))).trans (unstereo_stereo hy)
  choose g g₀ hg using loc
  have match_g (b c) : EqOn (g b) (g c) (stereoDom (d := 2) b ∩ stereoDom c) :=
    cov.eqOn_of_comp_eqOn (connected_both b c)
      (fun y hy => (hg b y hy.1).1.continuousWithinAt)
      (fun y hy => (hg c y hy.2).1.continuousWithinAt)
      (fun y hy => Subtype.ext ((hg b y hy.1).2.trans (hg c y hy.2).2.symm))
      ⟨hx _, hx _⟩ ((g₀ b).trans (g₀ c).symm)
  let G (y : shell 3) := g (stereoBest (d := 2) y.val) y.val
  have hy (y : shell 3) := stereoBest_mem (d := 2) y.property
  have cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hc := (hg _ _ (hy y)).1.comp continuous_subtype_val.continuousAt
    apply hc.congr
    have h := stereoDom_mem_nhds (hy y)
    rw [← map_nhds_subtype_val, mem_map] at h
    filter_upwards [h] with z hz using match_g _ _ ⟨hz, hy z⟩
  have key : G ∘ F = id :=
    cov.eq_of_comp_eq (cont.comp cov.continuous) continuous_id
      (funext fun y => Subtype.ext (hg _ _ (hy (F y))).2) e
      (by rw [comp_apply, he]; exact g₀ _)
  exact ⟨LeftInverse.injective (fun y => congrFun key y), surj⟩

-- end internal

/-- Immersion of the sphere into itself is bijective. -/
theorem SkyRank.bijOn {f : X 3 → X 3}
    (hf : MapsTo f (shell 3) (shell 3)) (hr : COn 1 f (shell 3))
    (hs : ∀ p ∈ shell 3, SkyRank f p) :
    BijOn f (shell 3) (shell 3) := /-impl-/ by
  obtain ⟨hi, hs⟩ := covBij (coverSphere hf hr hs)
  refine ⟨hf, fun x hx y hy e => ?_, fun y hy => ?_⟩
  · exact congrArg Subtype.val (@hi ⟨x, hx⟩ ⟨y, hy⟩ (Subtype.ext e))
  · obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
    exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
