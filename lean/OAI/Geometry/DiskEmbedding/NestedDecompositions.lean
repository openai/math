import Mathlib.Topology.Covering.AddCircle
import OAI.Topology.InvarianceOfDomain.NestedBalls

/-!
Extend a map from a closed set over complementary components. Compatible compact graphs on
successive stages then give two projections onto a common decomposition space.
-/

namespace OAI.Geometry.DiskEmbedding.NestedDecompositions

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

section Test
variable {Y Z : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace Y] [NormalSpace Y]
    [MetricSpace Z] {K A : Set Y} {f : Y → Z} {x y : Y}

theorem constant_on_frontier (p : IsPreconnected K) (k : IsClosed K) (h : ContinuousOn f K)
    (q : (f '' frontier K).Countable) (c : IsPreconnected A) (b : A ⊆ Kᶜ)
    (l : x ∈ closure A) (r : y ∈ closure A) (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  classical
  by_contra e
  let d (u : Y) := dist (f u) (f x)
  have C : (d '' frontier K).Countable := by
    change Set.Countable (((fun u : Z => dist u (f x)) ∘ f) '' frontier K)
    rw [image_comp]; exact q.image _
  have E : frontier K = K ∩ closure Kᶜ := by rw [frontier_eq_closure_inter_closure,k.closure_eq]
  have X : x ∈ frontier K := E.symm ▸ (show x ∈ K ∩ closure Kᶜ from ⟨hx, closure_mono b l⟩)
  have Y1 : y ∈ frontier K := E.symm ▸ (show y ∈ K ∩ closure Kᶜ from ⟨hy, closure_mono b r⟩)
  obtain ⟨a, v, m⟩ := (Set.Countable.dense_compl ℝ C).inter_open_nonempty
    (Ioo 0 (d y)) isOpen_Ioo (nonempty_Ioo.mpr (dist_pos.mpr (Ne.symm e)))
  let L := frontier K ∩ d ⁻¹' Iic a
  let R := frontier K ∩ d ⁻¹' Ici a
  have H : ContinuousOn d (frontier K) :=
    ((continuous_id.dist (continuous_const (y := f x))).comp_continuousOn
        (h.mono k.frontier_subset))
  obtain ⟨g, G, G', -⟩ := exists_continuous_zero_one_of_isClosed (s := L) (t := R)
    (H.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Iic)
    (H.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici)
    (disjoint_left.mpr fun z hz h => m ⟨z, h.1, le_antisymm hz.2 h.2⟩)
  let t := ((↑) : ℝ → AddCircle (1 : ℝ)); have P : IsCoveringMap t := AddCircle.isCoveringMap_coe _
  have u (z : Y) (h : z ∈ frontier K) : t (g z) = 0 := by
    rcases le_total (d z) a with i|i
    · rw [show g z = 0 from G ⟨h, i⟩]; rfl
    rw [show g z = 1 from G' ⟨h, i⟩]; exact AddCircle.coe_period _
  let β := K.piecewise (fun _ => 0) (t ∘ g)
  have T (x) (hx : x ∈ K) : β x = 0 := piecewise_eq_of_mem _ _ _ hx
  have w (z : Y) (hz : z ∈ closure Kᶜ) : β z = t (g z) := by
    by_cases b : z ∈ K
    · exact (T _ b).trans (u z (E.symm ▸ (show z ∈ K ∩ closure Kᶜ from ⟨b, hz⟩))).symm
    simp [β, b]
  have a0 : Continuous β :=
    Continuous.piecewise ?_ continuous_const (P.continuous.comp g.continuous)
  · obtain ⟨F, ⟨W, U⟩, -⟩ := P.existsUnique_continuousMap_lifts ⟨β, a0⟩ x 0 (by exact (T x hx).symm)
    have j (x) : t (F x) = β x := congrFun U x
    have D : EqOn ⇑F (fun _ => 0) K := P.eqOn_of_comp_eqOn p F.continuous.continuousOn
      continuousOn_const (fun z h => (j z).trans (T z h)) hx W
    have L' : EqOn ⇑F ⇑g (closure A) :=
      P.eqOn_of_comp_eqOn c.closure F.continuous.continuousOn g.continuous.continuousOn
      (fun z h => (j z).trans (w _ (closure_mono b h))) l (W.trans (G (show x ∈ L from
        ⟨X, show d x ≤ a from by unfold d; rw [dist_self]; exact v.1.le⟩)).symm)
    exact zero_ne_one (((D hy).symm.trans (L' r)).trans (G' (show y ∈ R from ⟨Y1, v.2.le⟩)))
  exact fun z e => (u z e).symm

end Test

variable {Y : Type*} [TopologicalSpace Y] [LocallyConnectedSpace Y]
    {K V A : Set Y} {x y : Y}

theorem mem_component (p : IsOpen V) (e : x ∈ closure (connectedComponentIn V y)) (v : x ∈ V) :
    x ∈ connectedComponentIn V y := by
  let U := connectedComponentIn V x
  obtain ⟨z, t, u⟩ :=
    mem_closure_iff_nhds.mp e U (p.connectedComponentIn.mem_nhds (mem_connectedComponentIn v))
  rw [connectedComponentIn_eq u, ← connectedComponentIn_eq (show z ∈
        connectedComponentIn V x from t)]
  exact mem_connectedComponentIn v

theorem closure_component_inter (k : IsClosed K) (q : IsPreconnected A) (h : x ∈ A) (a : x ∉ K)
    (s : (A∩K).Nonempty) :
    ∃ y ∈ A, y ∈ closure (connectedComponentIn Kᶜ x) ∧ y ∈ K := by
  by_contra c
  push Not at c
  let V := connectedComponentIn Kᶜ x
  have d : A ⊆ V := q.subset_of_closure_inter_subset k.isOpen_compl.connectedComponentIn
    ⟨x, h, mem_connectedComponentIn a⟩ (fun y i => mem_component k.isOpen_compl i.1 (c y i.2 i.1))
  obtain ⟨y, i, j⟩ := s
  exact connectedComponentIn_subset Kᶜ x (d i) j

end

end OAI.Geometry.DiskEmbedding.NestedDecompositions

namespace OAI.Geometry.DiskEmbedding.NestedDecompositions

open OAI.Topology.Shrinking Set Function _root_.Topology TopologicalSpace Metric Filter

noncomputable section
open Classical
attribute [local instance] propDecidable

variable {Y Z : Type*} [MetricSpace Y] [MetricSpace Z] {K U : Set Y} {f : Y → Z}

local notation "cK" => ((Subtype.val : U → Y) ⁻¹' K)
local notation "CC" => connectedComponentIn ((Subtype.val : U → Y) ⁻¹' K)ᶜ

structure ComplementExtension (f : Y → Z) (K U : Set Y) : Prop where
  closed : IsClosed K
  cont : ContinuousOn f K
  countable_image : (f '' (frontier K ∩ U)).Countable
  openU : IsOpen U
  contains_compl : Kᶜ ⊆ U
  connected : IsConnected ((Subtype.val : U → Y) ⁻¹' K)

  access (y : Y) (h : y ∈ K) (N : Set Y) (m : N∈𝓝 y) : ∀ᶠ z in 𝓝 y, ∀ e : z ∉ K,
    ∃ A : Set U, (⟨z, contains_compl e⟩ : U) ∈ A ∧ IsPreconnected A ∧ A ⊆ Subtype.val ⁻¹' N ∧
      (A ∩ (Subtype.val ⁻¹' K)).Nonempty

lemma mem_frontier_of_open {x : U} (h : IsOpen U) (v : x ∈ frontier cK) : x.val ∈ frontier K := by
  rw [← h.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage continuous_subtype_val] at v
  exact v

namespace ComplementExtension
variable [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (p : ComplementExtension f K U)

include p

theorem closure_meets (x : U) (h : x.val ∉ K) : ∃ y : U, y.val ∈ K ∧ y ∈ closure (CC x) := by
  have i : (univ ∩ cK).Nonempty := by rw [univ_inter]; exact p.connected.1
  obtain ⟨y, -, u, b⟩ :=
    closure_component_inter (p.closed.preimage continuous_subtype_val) isPreconnected_univ
    (x := x) (mem_univ x) h i
  exact ⟨y, b, u⟩

/-- Extend the projection constantly over each complementary component. -/
def extend (y : Y) :=
  if h : y ∈ K then f y else f (p.closure_meets ⟨y, p.contains_compl h⟩ h).choose.val

@[simp] theorem extend_on (x : Y) (h : x ∈ K) : p.extend x = f x := by simp [extend, h]

theorem extend_at_contact {x y : U} (t : x.val ∉ K) (m : y ∈ closure (CC x)) (b : y.val ∈ K) :
    p.extend x.val = f y.val := by
  let l := (Subtype.val : U→Y)
  unfold extend; rw [dite_eq_right t]
  exact constant_on_frontier (f := f ∘ l) (K := cK) p.connected.2
    (p.closed.preimage continuous_subtype_val)
    (p.cont.comp continuous_subtype_val.continuousOn (fun _ h => h)) (p.countable_image.mono (by
      rintro _ ⟨x, h, rfl⟩; exact ⟨x.val, ⟨mem_frontier_of_open p.openU h, x.prop⟩, rfl⟩))
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (p.closure_meets x t).choose_spec.2 m
    (p.closure_meets x t).choose_spec.1 b

theorem constant_on_component {x y : U} (t : y ∈ CC x) : p.extend x.val = p.extend y.val := by
  have a : x.val ∉ K := connectedComponentIn_nonempty_iff.mp ⟨_, t⟩
  have b : y.val ∉ K := connectedComponentIn_subset _ _ t
  obtain ⟨z, v, g⟩ := p.closure_meets x a
  rw [p.extend_at_contact a g v, p.extend_at_contact b (connectedComponentIn_eq t ▸ g) v]

theorem mem_frontier_image {x : U} (t : x.val ∉ K) : p.extend x.val ∈ f '' (frontier K ∩ U) := by
  obtain ⟨y, k, d⟩ := p.closure_meets x t
  have h : y ∈ frontier cK := by
    rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure k, closure_mono
      (connectedComponentIn_subset ..) d⟩
  exact ⟨_, ⟨mem_frontier_of_open p.openU h, y.prop⟩, (p.extend_at_contact t d k).symm⟩

lemma locally_constant_off {y : Y} (h : y ∉ K) : ∀ᶠ z in 𝓝 y, p.extend y = p.extend z := by
  let x : U := ⟨_, p.contains_compl h⟩
  have k := (p.openU.isOpenMap_subtype_val _
    ((p.closed.preimage continuous_subtype_val).isOpen_compl.connectedComponentIn)).mem_nhds
    (mem_image_of_mem Subtype.val (show x ∈ CC x from mem_connectedComponentIn h))
  refine mem_of_superset k ?_; rintro _ ⟨v, t, rfl⟩; exact p.constant_on_component t

private theorem local_values {x : Y} (h : x ∈ K) (N : Set Y) (m : N ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 x, ∃ y ∈ K ∩ N, f y = p.extend z := by
  filter_upwards [m, p.access x h N m] with z hz t
  by_cases g : z ∈ K; exact ⟨z, ⟨g, hz⟩, (p.extend_on z g).symm⟩
  obtain ⟨A, w, H, e, F⟩ := t g
  obtain ⟨y, b, l, i⟩ := closure_component_inter (p.closed.preimage continuous_subtype_val) H w g F
  exact ⟨(y : Y), ⟨i, e b⟩, (p.extend_at_contact (x := ⟨z, p.contains_compl g⟩) g l i).symm⟩

theorem continuous : Continuous p.extend := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases h : x ∈ K
  · refine tendsto_def.mpr (fun V k => ?_)
    obtain ⟨U, m, t⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((p.cont x h).preimage_mem_nhdsWithin ((p.extend_on x h) ▸ k))
    filter_upwards [p.local_values h U m] with z e
    obtain ⟨b, c, w⟩ := e
    change p.extend z ∈ V
    exact w ▸ (show f b ∈ V from t ⟨c.2, c.1⟩)
  apply continuousAt_const.congr_of_eventuallyEq
  exact (p.locally_constant_off h).mono fun z k => k.symm

theorem nullFibers [CompactSpace Y] (d : HasNullFibers (K.domRestrict f)) :
    HasNullFibers p.extend := by
  intro ε h
  let u := ε / 4
  have i : 0 < u := by unfold u; positivity
  let V := {x : Y | ∃ y ∈ K, dist x y < u ∧ f y=p.extend x}
  have W : V ∈ 𝓝ˢ K := mem_nhdsSet_iff_forall.mpr (by
    intro x hx; filter_upwards [ball_mem_nhds x (half_pos i), p.local_values hx _ (ball_mem_nhds x (ε := u/2) (half_pos i))]
      with y d k
    obtain ⟨z, h, e⟩ := k
    exact ⟨z, h.1, (dist_triangle_right y z x).trans_lt ((add_halves u) ▸ add_lt_add d h.2), e⟩)
  have c : (p.extend '' (interior V)ᶜ).Finite := by
    obtain ⟨t, -, H⟩ :=
      isOpen_interior.isClosed_compl.isCompact.elim_nhds_subcover (fun y => p.extend ⁻¹'
          {p.extend y})
      (fun x hx => (p.locally_constant_off (notMem_subset (subset_interior_iff_mem_nhdsSet.mpr W) hx)).mono fun z h => h.symm)
    refine (t.finite_toSet.image p.extend).subset ?_
    rintro _ ⟨k, v, rfl⟩; obtain ⟨x, a, m⟩ := mem_iUnion₂.mp (H v); exact ⟨x, a, Eq.symm m⟩
  apply (c.union (d u i)).subset
  rintro x ⟨y, z, k, e, r⟩
  by_cases m : x ∈ p.extend '' (interior V)ᶜ; exact Or.inl m
  obtain ⟨a, b, q, f'⟩ := (show y ∈ V from interior_subset (by by_contra h; exact m ⟨y, h, k⟩))
  obtain ⟨c, d, v, w⟩ := (show z ∈ V from interior_subset (by by_contra h; exact m ⟨z, h, e⟩))
  refine Or.inr ⟨⟨a, b⟩, ⟨c, d⟩, f'.trans k, w.trans e, show u ≤ dist a c from ?_⟩
  unfold u at q v ⊢; linarith [dist_triangle_right y z c, dist_triangle y a c]

end ComplementExtension

end

end OAI.Geometry.DiskEmbedding.NestedDecompositions

namespace OAI.Geometry.DiskEmbedding.NestedDecompositions

open Set Function _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking

attribute [local instance] Classical.propDecidable
noncomputable section

variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  {G : Set X} {K U : Set Y} {ι : Type*} {A : ι → Set X}

structure CommonQuotientData (A : ι → Set X) (U : Set Y) {G : Set X} {K : Set Y}
    (b : Topology.CompactGraph G K) :
    Prop where
  openU : IsOpen U
  contains_compl : Kᶜ ⊆ U
  nullFamily : NullFamily A
  shrinkable (i) : Shrinkable (A i)
  nontrivial (i) : (A i).Nontrivial
  covers_compl : Gᶜ ⊆ ⋃ i, A i
  meets_dom (i) : (A i ∩ G).Nonempty
  meets_outer_closure (i) : (A i ∩ closure (closure (⋃ j, A j))ᶜ).Nonempty
  frontier_covered (x : X) (y : Y) (h : b.rel x y) : y ∈ frontier K ∩ U → x∈⋃ i, A i

  connected : IsConnected ((Subtype.val : U → Y) ⁻¹' K)
  access (y : Y) (h : y ∈ K) (N : Set Y) (m : N∈𝓝 y) : ∀ᶠ z in 𝓝 y, ∀ e : z ∉ K,
    ∃ s : Set U, (⟨z, contains_compl e⟩ : U) ∈ s ∧ IsPreconnected s ∧ s ⊆ Subtype.val ⁻¹' N ∧
      (s ∩ (Subtype.val ⁻¹' K)).Nonempty

open scoped OAI.Topology.Shrinking.NullFamily

namespace CommonQuotientData
variable {b : Topology.CompactGraph G K} (p : CommonQuotientData A U b)

abbrev Space := p.nullFamily.Space

abbrev leftProj := p.nullFamily.proj

omit [CompactSpace X] [CompactSpace Y] in
theorem mem_fiber {i : ι} {x y} (h : x ∈ A i) : p.leftProj y = p.leftProj x ↔ y ∈ A i := by
  change y ∈ p.leftProj ⁻¹' {p.leftProj x} ↔ _
  rw [p.nullFamily.fiber_eq h]

omit [CompactSpace X] [CompactSpace Y] in
lemma multiple_left_iff (x) : p.leftProj x ∈ multipleValues p.leftProj ↔ x∈⋃ i, A i := by
  constructor
  · rintro ⟨y, z, a, r, m⟩
    obtain ⟨i, T, H⟩ := ((p.nullFamily.proj_eq_iff y z).1 (a.trans r.symm)).resolve_left m
    exact mem_iUnion.mpr ⟨i, (p.mem_fiber T).1 a.symm⟩
  intro h; obtain ⟨i, t⟩ := mem_iUnion.mp h; obtain ⟨a, r, b, h, u⟩ := p.nontrivial i
  exact ⟨a, b, (p.mem_fiber t).mpr r, (p.mem_fiber t).mpr h, u⟩

private def partialInv (y : Y) : G := if h : y ∈ K then b.map.symm ⟨y, h⟩ else
  b.map.symm ⟨p.connected.1.choose.val, p.connected.1.choose_spec⟩

omit [CompactSpace X] [CompactSpace Y] in
private theorem partialInv_eq {x y} (h : b.rel x y) : (p.partialInv y).val = x := by
  unfold partialInv; rw [dite_eq_left (b.mem_ran h)]
  let Y := (⟨y, b.mem_ran h⟩ : K)
  apply b.left_unique _ h
  change b.rel (b.map.symm Y).val Y.val
  nth_rw 2 [← b.map.apply_symm_apply Y]; exact b.rel_map (b.map.symm Y)

def onRight (y : Y) : p.Space := p.leftProj (p.partialInv y).val

omit [CompactSpace X] [CompactSpace Y] in
theorem onRight_eq {x y} (h : b.rel x y) : p.onRight y = p.leftProj x := by
  rw [onRight, p.partialInv_eq h]

omit [CompactSpace X] [CompactSpace Y] in
private theorem nullFibers_onRight : HasNullFibers (K.domRestrict p.onRight) := by
  let := isCompact_iff_compactSpace.mp b.dom_compact
  intro ε h
  obtain ⟨δ, q, v⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous
    b.map.continuous) ε h
  refine (p.nullFamily.nullFibers δ q).subset ?_
  rintro z ⟨y, l, a, r, h⟩; obtain ⟨y, rfl⟩ := b.map.surjective y; obtain ⟨l, rfl⟩ := b.map.surjective l
  exact ⟨y.val, l.val, (p.onRight_eq (b.rel_map y)).symm.trans a,
      (p.onRight_eq (b.rel_map l)).symm.trans r,
    le_of_not_gt (fun t => not_lt_of_ge h (v (show dist y l < δ from t)))⟩

omit [CompactSpace X] [CompactSpace Y] in
private lemma image_frontier_subset :
    p.onRight '' (frontier K ∩ U) ⊆ multipleValues p.leftProj := by
  rintro _ ⟨y, h, rfl⟩; obtain ⟨x, t⟩ := b.ran.mpr (b.ran_compact.isClosed.frontier_subset h.1)
  rw [p.onRight_eq t]; exact (p.multiple_left_iff x).2 (p.frontier_covered x y t h)

omit [CompactSpace Y] in
private theorem complementExtension : ComplementExtension p.onRight K U := {
  closed := b.ran_compact.isClosed
  cont := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (p.nullFamily.cont.comp (continuous_subtype_val.comp b.map.symm.continuous)).congr
    intro y; obtain ⟨x, rfl⟩ := b.map.surjective y;
    change p.leftProj (b.map.symm (b.map x)).val = _; rw [Homeomorph.symm_apply_apply]; exact (p.onRight_eq (b.rel_map x)).symm
  countable_image := (p.nullFamily.nullFibers.countable).mono p.image_frontier_subset
  openU := p.openU
  contains_compl := p.contains_compl
  connected := p.connected
  access := p.access }

-- Common quotient projection and its exact relative fibers.
variable [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]

def rightProj := p.complementExtension.extend

omit [CompactSpace Y] in
@[simp] theorem continuous_rightProj : Continuous p.rightProj := p.complementExtension.continuous

theorem nullFibers_right : HasNullFibers p.rightProj :=
  p.complementExtension.nullFibers p.nullFibers_onRight

omit [CompactSpace Y] in
theorem proj_eq {x y} (h : b.rel x y) : p.leftProj x = p.rightProj y :=
  ((p.complementExtension.extend_on y (b.mem_ran h)).trans (p.onRight_eq h)).symm

def TouchesFiber (y : Y) (i : ι) : Prop := (∃ x ∈ A i, b.rel x y) ∨
  (∃ e : y ∉ K, ∃ z : U, ∃ x ∈ A i,
    z ∈ closure (connectedComponentIn ((Subtype.val : U→Y) ⁻¹' K)ᶜ ⟨y, p.contains_compl e⟩) ∧ b.rel x z.val)

omit [CompactSpace Y] in
theorem proj_eq_iff_touches {x : X} {i} (t : x ∈ A i) (y) :
    p.leftProj x = p.rightProj y ↔ p.TouchesFiber y i := by
  constructor
  · intro v; by_cases d : y ∈ K
    · obtain ⟨b, j⟩ := b.ran.mpr d
      exact Or.inl ⟨b, (p.mem_fiber t).1 ((p.proj_eq j).trans v.symm), j⟩
    obtain ⟨z, a, k⟩ := p.complementExtension.closure_meets ⟨y, p.contains_compl d⟩ d
    obtain ⟨u, c⟩ := b.ran.mpr a
    exact Or.inr ⟨d, z, u, (p.mem_fiber t).1
      ((p.onRight_eq c).symm.trans ((p.complementExtension.extend_at_contact (x := ⟨y, p.contains_compl d⟩) d k a).symm.trans v.symm)), k, c⟩
  rintro (⟨u,h,r⟩|⟨d,w,u,h,H,k⟩); exact ((p.mem_fiber h).2 t).trans (p.proj_eq r)
  exact ((p.mem_fiber h).2 t).trans ((p.onRight_eq k).symm.trans
    (p.complementExtension.extend_at_contact (x := ⟨y, _⟩) d H (b.mem_ran k)).symm)

omit [CompactSpace Y] in
theorem multiple_of_outside {y} (e : y ∉ K) : p.rightProj y ∈ multipleValues p.leftProj :=
  p.image_frontier_subset (p.complementExtension.mem_frontier_image (x := ⟨_, p.contains_compl e⟩)
      e)

omit [CompactSpace Y] in
theorem regular_rel {x : X} (m : x ∉ ⋃ i, A i) {y} (g : p.leftProj x = p.rightProj y) :
    b.rel x y := by
  have d := mt (p.multiple_left_iff _).1 m
  obtain ⟨z, u⟩ :=
    b.ran.mpr (Classical.byContradiction (fun e => d (g.symm ▸ p.multiple_of_outside e)))
  rw [show x = z from Classical.byContradiction fun t => d ⟨x, z, rfl, (p.proj_eq u).trans g.symm, t⟩]; exact u

def Related (x : X) (y : Y) := b.rel x y ∨ ∃ i, x ∈ A i ∧ p.TouchesFiber y i

omit [CompactSpace Y] in
theorem related_iff (x y) : p.Related x y ↔ p.leftProj x = p.rightProj y := by
  refine ⟨fun h => h.elim (p.proj_eq (x := x) (y := y))
      (fun ⟨i, d, h⟩ => (p.proj_eq_iff_touches d y).2 h), fun h => ?_⟩
  by_cases k : x ∈ ⋃ i, A i
  · obtain ⟨x, m⟩ := mem_iUnion.mp k; exact Or.inr ⟨x, m, (p.proj_eq_iff_touches m _).1 h⟩
  exact Or.inl (p.regular_rel k h)

omit [CompactSpace Y] in
theorem surjective_right : Surjective p.rightProj := by
  intro x; obtain ⟨x, rfl⟩ := p.nullFamily.surj x
  by_cases k : x ∈ G
  · obtain ⟨y, a⟩ := b.dom.mpr k; exact ⟨y, (p.proj_eq a).symm⟩
  obtain ⟨i, t⟩ := mem_iUnion.mp (p.covers_compl k)
  obtain ⟨z, d, m⟩ := p.meets_dom i; obtain ⟨y, j⟩ := b.dom.mpr m; exact ⟨y, ((p.proj_eq_iff_touches t _).2 (Or.inl ⟨z, d, j⟩)).symm⟩

omit [CompactSpace Y] in
theorem multiple_right_subset : multipleValues p.rightProj ⊆ multipleValues p.leftProj := by
  rintro z ⟨x, y, h, k, e⟩; obtain ⟨z, rfl⟩ := p.nullFamily.surj z
  by_contra d
  exact e (b.right_unique (p.regular_rel (mt (p.multiple_left_iff z).2 d) h.symm)
      (p.regular_rel (mt (p.multiple_left_iff z).2 d) k.symm))

omit [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] in
omit [CompactSpace Y] in
theorem nowhereDense_left : IsNowhereDense (multipleValues p.leftProj) := by
  let T := ⋃ i, A i
  have g : p.leftProj '' T = multipleValues p.leftProj := by
    ext x; constructor
    · rintro ⟨y, h, rfl⟩; exact (p.multiple_left_iff y).2 h
    intro h; obtain ⟨y, e⟩ := p.nullFamily.surj x; exact ⟨y, (p.multiple_left_iff y).1 ((show x = p.leftProj y from e.symm) ▸ h), e⟩
  rw [isNowhereDense_iff_forall_notMem_nhds]
  intro x h k; obtain ⟨y, f, rfl⟩ := subset_of_eq g.symm h; obtain ⟨i, j⟩ := mem_iUnion.mp f
  obtain ⟨a, f, F⟩ := p.meets_outer_closure i
  have v := (p.mem_fiber j).2 f
  obtain ⟨z, d, m⟩ := mem_closure_iff_nhds.mp F (p.leftProj ⁻¹' closure (multipleValues p.leftProj))
    (p.nullFamily.cont.continuousAt.preimage_mem_nhds ((show p.nullFamily.proj y = p.nullFamily.proj a from v.symm) ▸ k))
  have t : p.leftProj z ∈ closure (p.leftProj '' T) :=
    g.symm ▸ (show p.leftProj z ∈ closure (multipleValues p.leftProj) from d)
  obtain ⟨w, c, e⟩ := (p.nullFamily.cont.isClosedMap.closure_image_subset T) t
  obtain rfl : w = z := ((p.nullFamily.proj_eq_iff w z).1 e).resolve_right (fun ⟨i, t, u⟩ => m
    (subset_closure (mem_iUnion.mpr ⟨i, u⟩)))
  exact m c

end CommonQuotientData
end

end OAI.Geometry.DiskEmbedding.NestedDecompositions

namespace OAI.Geometry.DiskEmbedding.NestedDecompositions.CommonQuotientData

open Set Function _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
open scoped OAI.Topology.Shrinking.NullFamily

noncomputable section

variable {X Y Z : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
  [MetricSpace Z]

private lemma uniform_neighborhood (f : X → Z) (g : Y → Z) (c : Continuous f) (v : Continuous g)
    {N : Set (X×Y)} (o : IsOpen N) (u : {z | f z.1 = g z.2} ⊆ N) :
    ∃ ε > (0 : ℝ), ∀ x y, dist (f x) (g y) < ε → (x, y) ∈ N := by
  let W (x : X × Y) := dist (f x.1) (g x.2)
  obtain ⟨ε, b, h⟩ := Metric.mem_nhds_iff.mp (((o.isClosed_compl.isCompact.image
    (show Continuous W from (c.comp continuous_fst).dist (v.comp continuous_snd))).isClosed.isOpen_compl).mem_nhds
    (x := 0) (show 0 ∉ W '' Nᶜ from fun ⟨x, t, m⟩ => t (u (dist_eq_zero.mp m))))
  refine ⟨ε, b, fun x y k => ?_⟩; by_contra d
  exact h (show W (x, y) ∈ ball 0 ε from by simpa [W] using k) ⟨(x, y), d, rfl⟩

variable {G K U : Set X} {ι : Type*} {A : ι → Set X} {b : Topology.CompactGraph G K}
  (p : CommonQuotientData A U b)
variable [SimplyConnectedSpace U] [LocallyPathConnectedSpace U]

theorem approximate_rel (n : ℕ) {s t R : Set X} (x : Topology.Cell.IsCell n s t) (h : sᶜ ⊆ R)
    (k : t ⊆ R)
    (c : IsClosed R) (m : Disjoint R (⋃ i, A i)) (f : ∀ x ∈ R, b.rel x x)
    {V : Set (X × X)} (o : IsOpen V) (u : ∀ x y, p.Related x y → (x, y) ∈ V) :
    ∃ e : X ≃ₜ X, EqOn e id R ∧ ∀ x, (x, e x) ∈ V := by
  let S := p.leftProj '' R
  have C := (c.isCompact.image p.nullFamily.cont).isClosed
  change IsClosed S at C
  have L : Disjoint S (multipleValues p.leftProj) := disjoint_left.mpr (by
    rintro _ ⟨x, v, rfl⟩ a; exact disjoint_left.mp m v ((p.multiple_left_iff x).1 a))
  obtain ⟨ε, j, B⟩ :=
    uniform_neighborhood p.leftProj p.rightProj p.nullFamily.cont p.continuous_rightProj o
    (fun z i => u z.1 z.2 ((p.related_iff z.1 z.2).2 i))
  obtain ⟨a, w, H⟩ :=
    nearHomeomorph_of_shrinkable_fibers p.nullFamily.nullFibers p.nullFamily.cont p.nullFamily.surj
      (fun x i => by
    obtain ⟨x, rfl⟩ := p.nullFamily.surj x
    obtain ⟨j, t⟩ := mem_iUnion.mp ((p.multiple_left_iff x).1 i)
    rw [p.nullFamily.fiber_eq t]; exact p.shrinkable j) C L.symm (ε/2) (half_pos j)
  have g (x) (i : x ∈ R) : a x = p.rightProj x :=
    (w x (mem_image_of_mem p.leftProj i)).trans (p.proj_eq (f x i))
  have z (x) (i : x∈R) : p.rightProj x∈ S := by rw [← p.proj_eq (f x i)]; exact mem_image_of_mem p.leftProj i
  have D : Disjoint (multipleValues p.rightProj) S := L.symm.mono_left p.multiple_right_subset
  have fc (T : Set X) (i : T ⊆ R) : p.rightProj ⁻¹' (a '' T) = T := by
    ext x; constructor
    · rintro ⟨y, d, e⟩
      obtain rfl : y = x := Classical.byContradiction (fun s => disjoint_right.mp D (z y (i d))
        ⟨y, x, rfl, e.symm.trans (g y (i d)), s⟩)
      exact d
    intro x'; exact ⟨x, x', g x (i x')⟩
  have G (T : Set X) (i : T ⊆ R) : a '' T ⊆ S := by
    rintro _ ⟨x, u, rfl⟩; rw [g x (i u)]; exact z x (i u)
  obtain ⟨q, K, W⟩ :=
    nearHomeomorph_of_cells p.rightProj p.surjective_right p.continuous_rightProj p.nullFibers_right
      (p.nowhereDense_left.mono p.multiple_right_subset) C
    (A := a '' s) (B := a '' t) (by rw [← a.image_compl]; exact G sᶜ h) (G t k) D
    (by rw [fc _ k, show p.rightProj ⁻¹' (a '' s) = s from compl_injective (by rw [← preimage_compl, ← a.image_compl, fc _ h])]
        exact x) (x.image a.continuous.continuousOn a.injective.injOn)
    (ε/2) (half_pos j)
  let E := a.trans q.symm
  refine ⟨E, fun x h => q.injective ((q.apply_symm_apply _).trans
        ((g x h).trans (K x (z x h)).symm)), fun x => ?_⟩
  apply B; apply lt_of_le_of_lt (dist_triangle_right _ _ (a x))
  have V' : q (E x) = a x := q.apply_symm_apply _
  exact (add_halves ε) ▸ add_lt_add (H x) (V' ▸ W (E x))

theorem move_into_nhds (n : ℕ) {s t R : Set X} (x : Topology.Cell.IsCell n s t) (h : sᶜ ⊆ R)
    (k : t ⊆ R)
    (c : IsClosed R) (m : Disjoint R (⋃ i, A i)) (f : ∀ x ∈ R, b.rel x x)
    {W D : Set X} (v : IsClosed W) (o : IsOpen D) (u : ∀ x ∈ W, ∀ y, p.Related x y → y ∈ D) :
    ∃ e : X ≃ₜ X, EqOn e id R ∧ MapsTo e W D := by
  obtain ⟨e, l, r⟩ := p.approximate_rel n x h k c m f ((v.prod o.isClosed_compl).isOpen_compl)
    (fun x y p k => k.2 (u x k.1 y p))
  exact ⟨e, l, fun x m => Classical.byContradiction (fun h => r x ⟨m, h⟩)⟩

end

end OAI.Geometry.DiskEmbedding.NestedDecompositions.CommonQuotientData

namespace OAI.Geometry.DiskEmbedding.NestedDecompositions

open Set Function _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  OAI.Topology.InvarianceOfDomain

noncomputable section
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {D : ℕ → Type} [∀ n, Finite (D n)] {L : ∀ n, D (n+1) → D n}

/-- Nested disjoint closed regions of vanishing mesh meet the successive stages. -/
structure RefiningSequence (s : ℕ → Set X) (c : ∀ n, D n→Set X) (L : ∀ n, D (n+1) → D n) :
    Prop where
  mono : Monotone s
  closed (n i) : IsClosed (c n i)
  nested (n i) : c (n+1) i ⊆ c n (L n i)
  meets_stage (n i) : (s n ∩ c n i).Nonempty
  avoids_next (n i) : Disjoint (s n) (c (n+1) i)
  disjoint (n) : Pairwise (Disjoint on c n)
  mesh_tends_to_zero (ε : ℝ) (m : 0 < ε) : ∀ᶠ n in atTop, ∀ i, SmallImage ε id (c n i)

namespace RefiningSequence
variable {c t : ∀ n, D n → Set X} {s : ℕ → Set X} (p : RefiningSequence s c L)
include p
omit [CompactSpace X] [∀ (n : ℕ), Finite (D n)] in
private lemma antitone_union : Antitone (fun n => ⋃ i, c n i) := antitone_nat_of_succ_le
  (fun n => iUnion_subset (fun i => (p.nested n i).trans (subset_iUnion ..)))

omit [CompactSpace X] [∀ (n : ℕ), Finite (D n)] in
theorem disjoint_limit : Disjoint (⋃ n, s n) (NestedBalls.limit c) :=
  disjoint_iUnion_left.mpr (fun n => disjoint_left.mpr
  (fun x h k=> by obtain ⟨i,t⟩ := mem_iUnion.mp (mem_iInter.mp k (n+1)); exact disjoint_left.mp (p.avoids_next n i) h t))

omit [CompactSpace X] [∀ (n : ℕ), Finite (D n)] in
theorem limit_subset_closure : NestedBalls.limit c ⊆ closure (⋃ n, s n) := by
  intro x h; rw [Metric.mem_closure_iff]
  intro ε k; obtain ⟨n, u⟩ := (p.mesh_tends_to_zero ε k).exists
  obtain ⟨i, v⟩ := mem_iUnion.mp (mem_iInter.mp h n)
  obtain ⟨y, k, m⟩ := p.meets_stage n i; exact ⟨y, mem_iUnion.mpr ⟨n, k⟩, u i x v y m⟩

omit [CompactSpace X] in
theorem limit_eq {B : ∀ n, D n → Set X} (u : ∀ n i, c n i ⊆ B n i) (h : NestedBalls B) :
    NestedBalls.limit c = NestedBalls.limit B := by
  apply subset_antisymm (iInter_mono (fun i => iUnion_mono (u i)))
  intro z t; apply mem_iInter.mpr; intro n
  rw [← (isClosed_iUnion_of_finite (p.closed n)).closure_eq]; apply Metric.mem_closure_iff.mpr
  intro ε k
  obtain ⟨l, g, v⟩ := ((h.shrinks ε k).and (eventually_ge_atTop n)).exists
  obtain ⟨i, a⟩ := mem_iUnion.mp (mem_iInter.mp t l)
  obtain ⟨x, d, f⟩ := p.meets_stage l i
  exact ⟨x, p.antitone_union v (mem_iUnion.mpr ⟨i, f⟩), g i z a x (u _ _ f)⟩

end RefiningSequence

structure CompatibleGraphs (s : ℕ → Set X) (c : ∀ n, D n→Set X) (v : ℕ → Set Y) (d : ∀ n, D n→Set Y)
    (L : ∀ n, D (n+1)→D n) (p : ∀ n, Topology.CompactGraph (s n) (v n)) : Prop where
  left : RefiningSequence s c L
  right : RefiningSequence v d L
  enlarges_succ (i) : (p (i+1)).Enlarges (p i)
  graph_succ_subset (n) : (p (n+1)).graph ⊆ (p n).graph ∪ ⋃ i, c n i ×ˢ d n i

namespace CompatibleGraphs
variable {c : ∀ n, D n → Set X} {d : ∀ n, D n → Set Y} {s : ℕ → Set X} {v : ℕ → Set Y}
  {p : ∀ n, Topology.CompactGraph (s n) (v n)}
    (t : CompatibleGraphs s c v d L p)
include t

omit [CompactSpace X] [CompactSpace Y] in
private lemma limitGraph_subset (n) :
    closure (⋃ i, (p i).graph) ⊆ (p n).graph ∪ ⋃ i, c n i ×ˢ d n i := by
  have M : Monotone (fun n => (p n).graph) := monotone_nat_of_le_succ t.enlarges_succ
  let V (n) := (p n).graph ∪ ⋃ i, c n i ×ˢ d n i
  have h : Antitone V := antitone_nat_of_succ_le (fun n => union_subset (t.graph_succ_subset n)
    (Subset.trans (iUnion_subset (fun i => (prod_mono (t.left.nested n i) (t.right.nested n i)).trans (subset_iUnion (fun i => c n i ×ˢ d n i) (L n i)))) subset_union_right))
  refine closure_minimal (iUnion_subset (fun i => ?_)) ((p n).compact.isClosed.union
    (isClosed_iUnion_of_finite fun i => (t.left.closed n i).prod (t.right.closed n i)))
  rcases le_total i n with a|a; exact (M a).trans subset_union_left; exact subset_union_left.trans (h a)

omit [CompactSpace X] [CompactSpace Y] in
lemma limitGraph_mem {x : X×Y} (h : x ∈ closure (⋃ i, (p i).graph)) (e : ∀ i, x ∉ (p i).graph) :
    x.1 ∈ NestedBalls.limit c ∧ x.2 ∈ NestedBalls.limit d := by
  have i (n) := mem_iUnion.mp ((t.limitGraph_subset n h).resolve_left (e n))
  exact ⟨mem_iInter.mpr (fun n => mem_iUnion.mpr ((i n).imp (fun _ h => h.1))), mem_iInter.mpr
    (fun n => mem_iUnion.mpr ((i n).imp (fun _ h => h.2)))⟩

omit [∀ (n : ℕ), Finite (D n)] t in
theorem dom_limitGraph (_t : CompatibleGraphs s c v d L p) (x : X) :
    x ∈ closure (⋃ i, s i) ↔ ∃ y : Y, (x, y) ∈ closure (⋃ i, (p i).graph) := by
  have c : closure (⋃ i, s i) = Prod.fst '' closure (⋃ i, (p i).graph) := by
    have h : Prod.fst '' (⋃ i, (p i).graph) = ⋃ i, s i := by
      rw [image_iUnion]; congr; ext i x
      simp [mem_image, Topology.CompactGraph.graph, (p i).dom]
    rw [← h]; exact Subset.antisymm (continuous_fst.isClosedMap.closure_image_subset _) (image_closure_subset_closure_image continuous_fst)
  rw [c]; simp [mem_image]

omit [CompactSpace X] [CompactSpace Y] [∀ (n : ℕ), Finite (D n)] in
lemma symm : CompatibleGraphs v d s c L (fun i => (p i).symm) :=
 { left := t.right
   right := t.left
   enlarges_succ := fun i x h => t.enlarges_succ i (show x.swap ∈ (p i).graph from h)
   graph_succ_subset := fun i x h => (t.graph_succ_subset i (show x.swap ∈
         (p (i+1)).graph from h)).imp id (fun u => by
     obtain ⟨i, d⟩ := mem_iUnion.mp u; exact mem_iUnion.mpr ⟨i, d.2, d.1⟩) }

omit t in
omit [CompactSpace X] [CompactSpace Y] in
private lemma swap_mem_iff {x : X×Y} :
    x.swap ∈ closure (⋃ i, (p i).symm.graph) ↔ x ∈ closure (⋃ i, (p i).graph) := by
  change (x ∈ (Homeomorph.prodComm X Y) ⁻¹' closure (⋃ i, (p i).symm.graph)) ↔ _
  rw [Homeomorph.preimage_closure, preimage_iUnion]; rfl

omit [CompactSpace X] [CompactSpace Y] in
private theorem right_unique {x : X} {y y' : Y} (h : (x, y) ∈ closure (⋃ i, (p i).graph))
    (f : (x, y') ∈ closure (⋃ i, (p i).graph)) : y = y' := by
  by_cases a : x∈⋃ i, s i
  · have H (y : Y) (h : (x, y) ∈ closure (⋃ i, (p i).graph)) : ∃ i, (p i).rel x y := by
      by_contra! i; exact disjoint_left.mp t.left.disjoint_limit a (t.limitGraph_mem h i).1
    obtain ⟨i, v⟩ := H y h; obtain ⟨j, w⟩ := H y' f
    exact (p (max i j)).right_unique (x := x) (y := y) (y' := y')
      (monotone_nat_of_le_succ (f := fun n => (p n).graph) t.enlarges_succ (le_max_left i j) (show (x, y) ∈ _ from v))
      (monotone_nat_of_le_succ (f := fun n => (p n).graph) t.enlarges_succ (le_max_right i j) (show (x, y') ∈ _ from w))
  by_contra v
  obtain ⟨n, i⟩ := (t.right.mesh_tends_to_zero _ (dist_pos.mpr v)).exists
  obtain ⟨u, z⟩ := mem_iUnion.mp ((t.limitGraph_subset n h).resolve_left
    (fun k => a (mem_iUnion.mpr ⟨n, (p n).mem_dom (show (p n).rel x y from k)⟩)))
  obtain ⟨w, k⟩ := mem_iUnion.mp ((t.limitGraph_subset n f).resolve_left
    (fun k => a (mem_iUnion.mpr ⟨n, (p n).mem_dom (show (p n).rel x y' from k)⟩)))
  obtain rfl : u = w :=
    Classical.byContradiction (fun e => disjoint_left.mp (t.left.disjoint n e) z.1 k.1)
  exact lt_irrefl _ (show dist y y' < _ from i u _ z.2 _ k.2)

def limitGraph : Topology.CompactGraph (closure (⋃ i, s i)) (closure (⋃ i, v i)) where
  rel x y := (x, y) ∈ closure (⋃ i, (p i).graph)
  compact := isClosed_closure.isCompact
  dom := (t.dom_limitGraph _).symm
  ran := by intro x; rw [t.symm.dom_limitGraph]; exact exists_congr fun a=> (swap_mem_iff (x:=(a,x))).symm
  eq_iff := fun h k => ⟨by rintro rfl; exact t.right_unique h k, by rintro rfl; exact t.symm.right_unique (swap_mem_iff.mpr h) (swap_mem_iff.mpr k)⟩

lemma limit_extends (n : ℕ) : t.limitGraph.Enlarges (p n) :=
  fun _a i => subset_closure (s:=⋃ n, (p n).graph) ((subset_iUnion (fun n => (p n).graph) n) i)

lemma matches_limits : t.limitGraph.Matches (NestedBalls.limit c) (NestedBalls.limit d) := by
  intro x y h; by_cases d0 : ∃ n, (p n).rel x y
  · obtain ⟨n, i⟩ := d0; exact iff_of_false
      (disjoint_left.mp t.left.disjoint_limit (mem_iUnion.mpr ⟨n, (p n).mem_dom i⟩))
      (disjoint_left.mp t.right.disjoint_limit (mem_iUnion.mpr ⟨n, (p n).mem_ran i⟩))
  obtain ⟨u, v⟩ := t.limitGraph_mem (x := (x, y)) h (fun i p => d0 ⟨i, p⟩); exact iff_of_true u v

lemma closure_eq_union_limit : closure (⋃ i, s i) = (⋃ i, s i) ∪ NestedBalls.limit c := by
  refine Subset.antisymm ?_ (union_subset subset_closure t.left.limit_subset_closure)
  intro x h; by_cases k : x∈⋃ i, s i; exact Or.inl k
  obtain ⟨y, q⟩ := (t.dom_limitGraph _).1 h
  exact Or.inr (t.limitGraph_mem q (fun n p' => k (mem_iUnion.mpr ⟨n,
    (p n).mem_dom (show (p n).rel x y from p')⟩))).1

end CompatibleGraphs
end

end OAI.Geometry.DiskEmbedding.NestedDecompositions

namespace OAI.Geometry.DiskEmbedding.NestedDecompositions

open Set Function _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  OAI.Topology.InvarianceOfDomain

noncomputable section
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {D : ℕ → Type} [∀ n, Finite (D n)] {L : ∀ n, D (n+1) → D n}

namespace CompatibleGraphs
variable {c : ∀ n, D n → Set X} {d B : ∀ n, D n → Set Y} {s : ℕ → Set X} {v : ℕ → Set Y}
  {p : ∀ n, Topology.CompactGraph (s n) (v n)}
    (t : CompatibleGraphs s c v d L p)
include t

theorem commonQuotientData [LocallyPathConnectedSpace Y] (n : ℕ) (x : ∀ x : X, ManifoldPoint n x)
    (y : ∀ y : Y, ManifoldPoint n y)
    {ι : Type*} {A : ι → Set X} (q : NullFamily A) (h : ∀ i, Shrinkable (A i)) (u : ∀ i,
        (A i).Nontrivial)
    (tview : ∀ i, (A i ∩ closure (⋃ i, s i)).Nonempty) (test : ∀ i,
        (A i ∩ closure (closure (⋃ i, A i))ᶜ).Nonempty)
    (find : ∀ i, ∃ S : Set X, IsClosed S ∧ S ⊆ ⋃ i, A i ∧ Sᶜ ⊆ s i ∪ ⋃ j, c i j)
    (conn : ∀ i, IsConnected (v i)) (U : ∀ n i, d n i ⊆ B n i) (r : NestedBalls B) :
    CommonQuotientData A (NestedBalls.limit B)ᶜ t.limitGraph := by
  let G := closure (⋃ i, s i); let V := closure (⋃ i, v i); let W := (NestedBalls.limit B)ᶜ
  have e := t.right.limit_eq U r
  have P (x : X) (m : x ∉ ⋃ i, A i) (l : x ∉ NestedBalls.limit c) : x ∈ interior G := by
    unfold NestedBalls.limit at l; rw [mem_iInter] at l; push Not at l
    obtain ⟨z, k⟩ := l; obtain ⟨S, v, d, a⟩ := find z
    rw [mem_interior_iff_mem_nhds]; filter_upwards [v.compl_mem_nhds (notMem_subset d m),
      (isClosed_iUnion_of_finite (t.left.closed z)).compl_mem_nhds k] with y v s
    exact subset_closure (mem_iUnion.mpr ⟨z, (a v).resolve_right s⟩)
  have m : NestedBalls.limit B ⊆ V := e ▸ t.right.limit_subset_closure
  have D : (⋃ i, v i) = V ∩ W := by
    rw [show V = _ from t.symm.closure_eq_union_limit, union_inter_distrib_right, show W =
        (NestedBalls.limit B)ᶜ from rfl, ← e, inter_compl_self, union_empty]
    exact (inter_eq_self_of_subset_left (fun x h => disjoint_left.mp t.right.disjoint_limit h)).symm
  · refine ⟨r.closed_limit.isOpen_compl, compl_subset_compl.mpr m, q, h, u,
      fun x H => Classical.byContradiction (fun t' => ?_), tview, test, fun a b h k => ?_, ?_, r.local_connection m ?_⟩
    · exact H (interior_subset (P x t' (notMem_subset t.left.limit_subset_closure H)))
    · by_contra i
      apply k.1.2 (mem_interior_of_chart (x a) (y b) _ h (P a i _))
      exact fun v => k.2 (e ▸ (t.matches_limits h).1 v)
    · have i : IsConnected (⋃ i, v i) := IsConnected.iUnion_of_chain conn (fun n => (conn n).1.imp
        (fun x v => ⟨v, t.right.mono (Nat.le_add_right n 1) v⟩))
      rw [D] at i
      obtain ⟨x, u, w⟩ := i.nonempty
      refine ⟨⟨⟨x, w⟩, u⟩, (IsEmbedding.subtypeVal.isPreconnected_image).mp ?_⟩
      rw [image_preimage_eq_inter_range, Subtype.range_val]; exact i.isPreconnected
    · rw [← show (⋃ i, v i) = V \ NestedBalls.limit B from D]

end CompatibleGraphs
end

end OAI.Geometry.DiskEmbedding.NestedDecompositions
