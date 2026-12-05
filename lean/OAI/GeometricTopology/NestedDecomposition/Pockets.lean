module

public import OAI.GeometricTopology.NestedDecomposition.Contact

namespace OAI

@[expose] public section

namespace GeometricTopology.NestedDecomposition
open _root_.OAI.GeometricTopology.Shrinking Set Function Topology TopologicalSpace Metric Filter
set_option autoImplicit false
noncomputable section
open Classical
attribute [local instance] propDecidable

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {K U : Set Y} {f : Y → Z}

local notation "cK" => ((Subtype.val : U → Y) ⁻¹' K)
local notation "ConfigurationFiber" => connectedComponentIn ((Subtype.val : U → Y) ⁻¹' K)ᶜ

/-- Conditions on a *partial* projection explored over K only. `U` is the complement of
some trouble near the ends. Explore all of `Uᶜ` in K, but make only relative assumptions about
neighborhood charts off this singular compact set. -/
structure AccessibleFibers (f : Y → Z) (K U : Set Y) : Prop where
  closed : IsClosed K
  cont : ContinuousOn f K
  countable_frontier : (f '' (frontier K ∩ U)).Countable
  openU : IsOpen U
  compl_subset : Kᶜ ⊆ U
  connected : IsConnected ((Subtype.val : U → Y) ⁻¹' K)
  /-- E.g. deleting a tame Cantor set should allow this. -/
  access (y : Y) (h : y ∈ K) (N : Set Y) (m : N∈𝓝 y) : ∀ᶠ z in 𝓝 y, ∀ e : z∉K,
    ∃ A : Set U, (⟨z, compl_subset e⟩ : U) ∈ A ∧ IsPreconnected A ∧ A ⊆ Subtype.val ⁻¹' N ∧
      (A ∩ (Subtype.val ⁻¹' K)).Nonempty

lemma mem_front_of_open {x : U} (h : IsOpen U) (v : x ∈ frontier cK) : x.val ∈ frontier K := by
  rw [← h.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val] at v
  exact v

namespace AccessibleFibers
variable [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (p : AccessibleFibers f K U)

include p

theorem exists_contact (x : U) (h : x.val ∉ K) : ∃ y : U, y.val ∈ K ∧ y ∈ closure
    (ConfigurationFiber x) := by
  have i : (univ ∩ cK).Nonempty := by rw [univ_inter]; exact p.connected.1
  obtain ⟨y,-, u, b⟩ := exists_accessible_point (p.closed.preimage continuous_subtype_val) isPreconnected_univ
    (x := x) (mem_univ x) h i
  exact ⟨y, b, u⟩

/-- The projection on *all* points of Y. -/
def proj (y : Y) := if h : y ∈ K then f y else f (p.exists_contact ⟨y, p.compl_subset h⟩ h).choose.val

@[simp] theorem use_proj (x : Y) (h : x ∈ K) : p.proj x = f x := by simp [proj, h]

theorem projection_value {x y : U} (t : x.val ∉ K) (m : y ∈ closure (ConfigurationFiber x))
    (b : y.val ∈ K) : p.proj x.val = f y.val := by
  let l := (Subtype.val : U → Y)
  unfold proj; rw [dite_eq_right t]
  exact front_const (f := f ∘ l) (K := cK) p.connected.2 (p.closed.preimage continuous_subtype_val)
    (p.cont.comp continuous_subtype_val.continuousOn (fun _ h => h)) (p.countable_frontier.mono (by
      rintro _ ⟨x, h, rfl⟩; exact ⟨x.val, ⟨mem_front_of_open p.openU h, x.prop⟩, rfl⟩))
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (p.exists_contact x t).choose_spec.2 m
    (p.exists_contact x t).choose_spec.1 b

theorem projection_eq {x y : U} (t : y ∈ ConfigurationFiber x) : p.proj x.val = p.proj y.val := by
  have a : x.val ∉ K := connectedComponentIn_nonempty_iff.mp ⟨_, t⟩
  have b : y.val ∉ K := connectedComponentIn_subset _ _ t
  obtain ⟨z, v, g⟩ := p.exists_contact x a
  rw [p.projection_value a g v, p.projection_value b (connectedComponentIn_eq t ▸ g) v]

theorem image_frontier {x : U} (t : x.val ∉ K) : p.proj x.val ∈ f '' (frontier K ∩ U) := by
  obtain ⟨y, k, d⟩ := p.exists_contact x t
  have h : y ∈ frontier cK := by
    rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure k, closure_mono
      (connectedComponentIn_subset ..) d⟩
  exact ⟨_, ⟨mem_front_of_open p.openU h, y.prop⟩, (p.projection_value t d k).symm⟩

lemma locallyConstant_off {y : Y} (h : y∉K) : ∀ᶠ z in 𝓝 y, p.proj y = p.proj z := by
  let x : U := ⟨_, p.compl_subset h⟩
  have k := (p.openU.isOpenMap_subtype_val _
    ((p.closed.preimage continuous_subtype_val).isOpen_compl.connectedComponentIn)).mem_nhds
    (mem_image_of_mem Subtype.val (show x ∈ ConfigurationFiber x from mem_connectedComponentIn h))
  refine mem_of_superset k ?_; rintro _ ⟨v, t, rfl⟩; exact p.projection_eq t

theorem at_design {x : Y} (h : x ∈ K) (N : Set Y) (m : N ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 x, ∃ y∈ K ∩ N, f y = p.proj z := by
  filter_upwards [m, p.access x h N m] with z hz t
  by_cases g : z ∈ K; exact ⟨z, ⟨g, hz⟩, (p.use_proj z g).symm⟩
  obtain ⟨A, w, H, e, F⟩ := t g
  obtain ⟨y, b, l, i⟩ := exists_accessible_point (p.closed.preimage continuous_subtype_val) H w g F
  exact ⟨(y : Y), ⟨i, e b⟩, (p.projection_value (x := ⟨z, p.compl_subset g⟩) g l i).symm⟩

theorem continuous : Continuous p.proj := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases h : x ∈ K
  · refine tendsto_def.mpr (fun V k => ?_)
    obtain ⟨U, m, t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((p.cont x h).preimage_mem_nhdsWithin ((p.use_proj x h) ▸ k))
    filter_upwards [p.at_design h U m] with z e
    obtain ⟨b, c, w⟩ := e
    change p.proj z ∈ V
    exact w ▸ (show f b ∈ V from t ⟨c.2, c.1⟩)
  apply continuousAt_const.congr_of_eventuallyEq
  exact (p.locallyConstant_off h).mono fun z k => k.symm

theorem null_fibers [CompactSpace Y] (d : HasNullFibers (K.domRestrict f)) :
    HasNullFibers p.proj := by
  intro ε h
  let u := ε / 4
  have i : 0 < u := by unfold u; positivity
  let V := {x : Y | ∃ y ∈ K, dist x y < u ∧ f y = p.proj x}
  have W : V ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr (by
    intro x hx; filter_upwards [ball_mem_nhds x (half_pos i), p.at_design hx _ (ball_mem_nhds x (ε := u/2) (half_pos i))]
      with y d k
    obtain ⟨z, h, e⟩ := k
    exact ⟨z, h.1, (dist_triangle_right y z x).trans_lt ((add_halves u) ▸ add_lt_add d h.2), e⟩)
  have c : (p.proj '' (interior V)ᶜ).Finite := by
    obtain ⟨t,-, H⟩ := isOpen_interior.isClosed_compl.isCompact.elim_nhds_subcover (fun y => p.proj ⁻¹' {p.proj y})
      (fun x hx => (p.locallyConstant_off (notMem_subset (subset_interior_iff_mem_nhdsSet.mpr W) hx)).mono fun z h => h.symm)
    refine (t.finite_toSet.image p.proj).subset ?_
    rintro _ ⟨k, v, rfl⟩; obtain ⟨x, a, m⟩ := mem_iUnion₂.mp (H v); exact ⟨x, a, Eq.symm m⟩
  apply (c.union (d u i)).subset
  rintro x ⟨y, z, k, e, r⟩
  by_cases m : x ∈ p.proj '' (interior V)ᶜ; exact Or.inl m
  obtain ⟨a, b, q, f'⟩ := (show y ∈ V from interior_subset (by by_contra h; exact m ⟨y, h, k⟩))
  obtain ⟨c, d, v, w⟩ := (show z ∈ V from interior_subset (by by_contra h; exact m ⟨z, h, e⟩))
  refine Or.inr ⟨⟨a, b⟩, ⟨c, d⟩, f'.trans k, w.trans e, show u ≤ dist a c from ?_⟩
  unfold u at q v ⊢; linarith [dist_triangle_right y z c, dist_triangle y a c]

end AccessibleFibers

end
end GeometricTopology.NestedDecomposition

end

end OAI
