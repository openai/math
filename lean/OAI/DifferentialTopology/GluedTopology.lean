module

public import OAI.DifferentialTopology.ChartCompatibleRetracts

/-! The topology and smooth retraction on a space obtained by gluing two charts. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

structure ChartDomain (Y : Type) where
  sourceSpace : Type
  [topology : TopologicalSpace sourceSpace]
  [smoothRetract : @SmoothRetract sourceSpace topology]
  parametrize : sourceSpace → Y
  domain : Set sourceSpace
  core : Set sourceSpace

attribute [instance] ChartDomain.topology ChartDomain.smoothRetract

abbrev chartDomain {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
    {Y : Type} (f : X → Y) (U C : Set X) : ChartDomain Y :=
  ⟨X, f, U, C⟩

variable {Y : Type}
namespace ChartDomain

structure Valid (a : ChartDomain Y) : Prop where
  domainOpen : IsOpen a.domain
  coreCompact : IsCompact a.core
  coreSubset : a.core ⊆ a.domain
  injOn : InjOn a.parametrize a.domain

/-- Two-sided passage and separation, the former given as a one-sided condition. -/
structure Overlap (a b : ChartDomain Y) : Prop where
  smoothTransition : ∀ x ∈ a.domain, ∀ y ∈ b.domain, a.parametrize x = b.parametrize y →
    ∃ h : a.sourceSpace → b.sourceSpace, h x = y ∧ LocalDiffeoAt h x ∧ b.parametrize ∘ h =ᶠ[𝓝 x] a.parametrize
  separated : ∀ x ∈ a.domain, ∀ y ∈ b.domain,
    (∃ᶠ z in 𝓝 (x,y), a.parametrize z.1 = b.parametrize z.2) → a.parametrize x = b.parametrize y

lemma Overlap.swap {a b : ChartDomain Y} (p : Overlap a b) : Overlap b a := by
  constructor
  · intro y r x q e
    obtain ⟨g, rfl, t, u⟩ := p.smoothTransition x q y r e.symm
    obtain ⟨h, w⟩ := t.inverseGerms
    refine ⟨h, w.leftInverse_apply, w.flip.localDiffeoAt,?_⟩
    exact ((w.leftInverse_apply.symm ▸ u).comp_tendsto w.inverseSmoothAt.continuousAt.tendsto).symm.trans (w.rightInverseNear.fun_comp b.parametrize)
  intro y r x q t
  exact (p.separated x q y r ((continuous_swap.tendsto (y, x)).frequently
    (t.mono fun _ e => e.symm))).symm

lemma overlap_self (a : ChartDomain Y) (q : Valid a) : Overlap a a :=
  ⟨fun _ u _ v e => ⟨id, q.injOn u v e, (InverseGerms.identity _).localDiffeoAt, EventuallyEq.rfl⟩, by
    intro x u y v t
    congr 1
    refine tendsto_nhds_unique_of_frequently_eq (continuous_fst.tendsto (x, y))
      (continuous_snd.tendsto (x, y)) ?_
    exact ((t.and_eventually ((q.domainOpen.prod q.domainOpen).eventually_mem ⟨u, v⟩))).mono fun _ e =>
      q.injOn e.2.1 e.2.2 e.1⟩

lemma overlap_disj {a b : ChartDomain Y} (o : IsOpen a.domain) (p : IsOpen b.domain)
    (w : ∀ x ∈ a.domain, ∀ y ∈ b.domain, a.parametrize x ≠ b.parametrize y) : Overlap a b :=
  ⟨fun x u y v e => (w x u y v e).elim, fun _ u _ v t => by
    obtain ⟨_, e, i⟩ := (t.and_eventually ((o.prod p).eventually_mem ⟨u, v⟩)).exists
    exact (w _ i.1 _ i.2 e).elim⟩

variable {I : Type} [Finite I]

structure GluingData (d : I → ChartDomain Y) : Prop where
  valid : ∀ i, Valid (d i)
  overlap : ∀ i j, Overlap (d i) (d j)
  covers : ∀ y : Y, ∃ i, y ∈ (d i).parametrize '' (d i).core

variable {d : I → ChartDomain Y}

abbrev GluingData.topology (p : GluingData d) : TopologicalSpace Y where
  IsOpen s := ∀ i, IsOpen ((d i).domain ∩ (d i).parametrize ⁻¹' s)
  isOpen_univ := by simpa using fun i => (p.valid i).domainOpen
  isOpen_inter s t v w i := by
    have a := (v i).inter (w i)
    convert a using 1
    exact Set.ext fun _ => ⟨fun z => ⟨⟨z.1, z.2.1⟩, z.1, z.2.2⟩,
      fun z => ⟨z.1.1, z.1.2, z.2.2⟩⟩
  isOpen_sUnion s h i := by
    simp only [preimage_sUnion, inter_iUnion]
    exact isOpen_iUnion fun t => isOpen_iUnion fun m => h t m i

theorem GluingData.exists_glued_retract (p : GluingData d) :
    ∃ _ : TopologicalSpace Y, ∃ _ : CompactSpace Y, ∃ _ : SmoothRetract Y,
      ∀ i, DiffeoOn (d i).parametrize (d i).domain := by
  let := p.topology
  have cont (i) : ContinuousOn (d i).parametrize (d i).domain :=
    (continuousOn_open_iff (p.valid i).domainOpen).mpr fun _ h => h i
  have : CompactSpace Y := by
    apply isCompact_univ_iff.mp
    rw [show (univ : Set Y) = ⋃ i, (d i).parametrize '' (d i).core from Set.ext fun y =>
         ⟨fun _ => mem_iUnion.mpr (p.covers y), fun _ => mem_univ _⟩]
    exact isCompact_iUnion fun i =>
        (p.valid i).coreCompact.image_of_continuousOn ((cont i).mono (p.valid i).coreSubset)
  have op (i) (S : Set (d i).sourceSpace) (o : IsOpen S) (m : S ⊆ (d i).domain) :
      IsOpen ((d i).parametrize '' S) := by
    intro j
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨t, y, v, e⟩
    obtain ⟨g, rfl, r, w⟩ := (p.overlap j i).smoothTransition x t y (m v) e.symm
    exact (((p.valid j).domainOpen.eventually_mem t).and
      ((r.smoothAt.continuousAt.eventually (o.eventually_mem v)).and w)).mono fun z b =>
          ⟨b.1, g z, b.2.1, b.2.2⟩
  have : T2Space Y := by
    constructor
    intro x y n
    obtain ⟨i, x, u, rfl⟩ := p.covers x
    obtain ⟨j, y, v, rfl⟩ := p.covers y
    have b := not_frequently.mp
       (mt ((p.overlap i j).separated x ((p.valid i).coreSubset u) y ((p.valid j).coreSubset v)) n)
    rw [nhds_prod_eq] at b
    obtain ⟨A, o, B, a, r⟩ := mem_prod_iff.mp b
    obtain ⟨U, e, t, q⟩ := mem_nhds_iff.mp
      (inter_mem o ((p.valid i).domainOpen.mem_nhds ((p.valid i).coreSubset u)))
    obtain ⟨V, h, l, d⟩ := mem_nhds_iff.mp
      (inter_mem a ((p.valid j).domainOpen.mem_nhds ((p.valid j).coreSubset v)))
    refine ⟨_, _, op i U t (e.trans inter_subset_right), op j V l (h.trans inter_subset_right),
           mem_image_of_mem _ q, mem_image_of_mem _ d, disjoint_left.mpr ?_⟩
    rintro _ ⟨z, u, rfl⟩ ⟨w, v, f⟩
    exact r (a := (z, w)) ⟨(e u).1, (h v).1⟩ f.symm
  let G := {i : I // Nonempty (d i).sourceSpace}
  have a (j : G) :
      ∃ e : OpenPartialHomeomorph (d j.val).sourceSpace Y,
      e.source = (d j.val).domain ∧ ⇑e = (d j.val).parametrize := by
    let i := j.val
    have := j.prop
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((p.valid i).injOn.toPartialEquiv _ _) (cont i) ?_ (p.valid i).domainOpen, rfl, rfl⟩
    intro s b
    change IsOpen (((d i).parametrize ∘ (Subtype.val : (d i).domain → _)) '' s)
    erw [Set.image_comp]
    exact op i _ ((p.valid i).domainOpen.isOpenMap_subtype_val _ b) (by
      rintro _ ⟨x, _, rfl⟩; exact x.prop)
  choose e o j using a
  let z (r : G) : SmoothChart Y := ⟨_, (e r).symm⟩
  refine (SmoothChart.exists_compatible_retract (range z) ?cov ?clr).elim ?body
  case body =>
    intro g u
    let := g
    refine ⟨_, inferInstance, g, fun i => ⟨?_, (p.valid i).injOn⟩⟩
    intro x t
    let r : G := ⟨i, ⟨x⟩⟩
    have m : x ∈ (e r).source := (o r).symm ▸ t
    have v := u _ (mem_range_self r) _ ((e r).map_source m)
    change InverseGerms (⇑(e r).symm) (⇑(e r)) (e r x) at v
    have h := v.flip.localDiffeoAt
    rw [(e r).left_inv m, j] at h
    exact h
  · intro x
    obtain ⟨i, t, v, rfl⟩ := p.covers x
    let r : G := ⟨i, ⟨t⟩⟩
    refine ⟨_, mem_range_self r,?_⟩
    show (d r.val).parametrize t ∈ (e r).target
    rw [← (e r).image_source_eq_target, o, j]
    exact mem_image_of_mem _ ((p.valid i).coreSubset v)
  · rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ x ⟨(r : x ∈ (e i).target), (s : x ∈ (e k).target)⟩
    have m (n : G) (t : x ∈ (e n).target) := (o n ▸ (e n).map_target t :
      (e n).symm x ∈ (d n.val).domain)
    obtain ⟨h, f, g, v⟩ :=
      (p.overlap i k).smoothTransition _ (m i r) _ (m k s) (by rw [← j,← j, (e i).right_inv r,
        (e k).right_inv s])
    apply SmoothAt.congrOfEqOnNhd g.smoothAt
    rw [← j,← j] at v
    exact ((g.smoothAt.continuousAt.eventually ((e k).open_source.eventually_mem
        (show h ((e i).symm x) ∈ _ by rw[f]; exact (e k).map_target s))).and v).mono
         fun z w => show (e k).symm (e i z) = h z from
           (congr_arg _ w.2.symm).trans ((e k).left_inv w.1)

end ChartDomain
end DifferentialTopology

end

end

end OAI
