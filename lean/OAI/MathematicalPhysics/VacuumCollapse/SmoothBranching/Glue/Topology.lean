module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Separation.Regular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms

/-!
# Topology of open gluing

A quotient trick to glue second countable spaces with Hausdorff result,
via a closed equivalence relation modeled locally on graphs.
Specialization to gluing neighborhoods of closed sets by a given overlap
along a common closed part, trimming to guarantee Hausdorffness.
Also a criterion to unify local isomorphisms along a set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue

set_option autoImplicit false

@[expose] public section

noncomputable section

open Topology TopologicalSpace Filter Set

/-- Cocycle data for gluing open subsets. The relation is only used between points of the
specified open subsets, and need not mention those subsets explicitly. -/
structure OpenCocycle {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    (u : ∀ i, Set (X i)) (r : ∀ i j, X i → X j → Prop) : Prop where
  isOpen : ∀ i, IsOpen (u i)
  diag : ∀ {i x} (_ : x ∈ u i) {y} (_ : y ∈ u i), r i i x y ↔ x = y
  symm : ∀ {i j x} (_ : x ∈ u i) {y} (_ : y ∈ u j), r i j x y → r j i y x
  trans : ∀ {i j k} {x} (_ : x ∈ u i) {y} (_ : y ∈ u j) {z} (_ : z ∈ u k),
    r i j x y → r j k y z → r i k x z
  lift : ∀ {i j} {x} (_ : x ∈ u i) {y} (_ : y ∈ u j), r i j x y →
    ∃ f, f x = y ∧ ContinuousAt f x ∧ ∀ᶠ z in 𝓝 x, r i j z (f z)
  closed : ∀ {i j} {x} (_ : x ∈ u i) {y} (_ : y ∈ u j), ¬r i j x y →
    ∀ᶠ z in 𝓝 (x, y), ¬r i j z.1 z.2

structure OpenCocycleRealization {I : Type} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    (u : ∀ i, Set (X i)) (r : ∀ i j, X i → X j → Prop)
    {Y : Type} [TopologicalSpace Y] (e : ∀ i, OpenPartialHomeomorph (X i) Y) : Prop where
  source : ∀ i, (e i).source = u i
  eq : ∀ {i j} {x} (_ : x ∈ u i) {y} (_ : y ∈ u j), e i x = e j y ↔ r i j x y
  cover : ∀ y, ∃ i, y ∈ (e i).target

theorem OpenCocycle.realize {I : Type} [Countable I] {X : I → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    {u : ∀ i, Set (X i)} {r : ∀ i j, X i → X j → Prop}
    (h : OpenCocycle u r) (hne : ∀ i, (u i).Nonempty) :
    ∃ (Y : Type) (_ : TopologicalSpace Y), SecondCountableTopology Y ∧ T2Space Y ∧
      ∃ e : ∀ i, OpenPartialHomeomorph (X i) Y, OpenCocycleRealization u r e := by
  let s : Setoid (Σ i, u i) :=
    ⟨fun x y ↦ r x.1 y.1 x.2 y.2,
      fun x ↦ (h.diag x.2.2 x.2.2).mpr rfl, fun {x y} ↦ h.symm x.2.2 y.2.2,
      fun {x y z} ↦ h.trans x.2.2 y.2.2 z.2.2⟩
  let q := Quotient.mk s
  let g (i : I) := q ∘ Sigma.mk i
  have hg {i j} {x : u i} {y : u j} : g i x = g j y ↔ r i j x y := Quotient.eq
  have ho : IsOpenMap q := by
    intro v hv
    apply isOpen_sigma_iff.mpr
    intro i
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨⟨j, y⟩, hy, he⟩
    obtain ⟨f, he, hc, hr⟩ := h.lift x.2 y.2 (hg.mp he.symm)
    have hf := (h.isOpen j).isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpen_sigma_iff.mp hv j)
    have hm := hc (hf.mem_nhds (show f x ∈ _ from he.symm ▸ mem_image_of_mem _ hy))
    filter_upwards [continuous_subtype_val.continuousAt hm,
      continuous_subtype_val.continuousAt hr]
    rintro z ⟨w, hw, hw'⟩ hr
    exact ⟨⟨j, w⟩, hw, (hg.mpr (hw'.symm ▸ hr)).symm⟩
  have emb (i) : IsOpenEmbedding (g i) :=
    .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_sigmaMk)
      (fun x y he ↦ Subtype.ext ((h.diag x.2 y.2).mp (hg.mp he))) (ho.comp isOpenMap_sigmaMk)
  refine ⟨Quotient s, inferInstance, TopologicalSpace.Quotient.secondCountableTopology ho,
    ⟨?_⟩, ?_⟩
  · intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ x y =>
      obtain ⟨i, x⟩ := x
      obtain ⟨j, y⟩ := y
      intro ne
      obtain ⟨v, w, hv, hx, hw, hy, disj⟩ := mem_nhds_prod_iff'.mp
        (h.closed x.2 y.2 (fun a ↦ ne (hg.mpr a)))
      refine ⟨_, _, (emb i).isOpenMap _ (hv.preimage continuous_subtype_val),
        (emb j).isOpenMap _ (hw.preimage continuous_subtype_val),
        ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
      exact @disj (a, b) ⟨ha, hb⟩ (hg.mp he.symm)
  · have : ∀ i, Nonempty (u i) := fun i ↦ (hne i).to_subtype
    let e (i) := ((h.isOpen i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
      ((emb i).toOpenPartialHomeomorph _)
    have src (i) : (e i).source = u i := by
      simp [e]
    have app (i) (x : u i) : e i x = g i x := by
      unfold e
      rw [OpenPartialHomeomorph.trans_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      rfl
    refine ⟨e, src, ?_, ?_⟩
    · intro i j x hx y hy
      rw [app i ⟨x, hx⟩, app j ⟨y, hy⟩]
      exact hg
    · intro y
      induction y using Quotient.inductionOn with
      | _ y =>
        obtain ⟨i, x⟩ := y
        use i
        change g i x ∈ _
        rw [← app]
        exact (e i).map_source ((src i).symm ▸ x.2)

theorem OpenCocycleRealization.isClosed_image {I : Type} {X : I → Type}
    [∀ i, TopologicalSpace (X i)]
    {u : ∀ i, Set (X i)} {r : ∀ i j, X i → X j → Prop}
    {Y : Type} [TopologicalSpace Y] {e : ∀ i, OpenPartialHomeomorph (X i) Y}
    (h : OpenCocycleRealization u r e)
    {i} {a : Set (X i)} (ha : a ⊆ u i)
    (hc : ∀ j, IsClosed {y | ∃ x ∈ a, r i j x y}) :
    IsClosed (e i '' a) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨j, hj⟩ := h.cover y
  have eq {z} (hz : z ∈ (e j).target) :
      z ∈ e i '' a ↔ ∃ x ∈ a, r i j x ((e j).symm z) := by
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    rw [← h.eq (ha hx) ((h.source j) ▸ (e j).map_target hz), (e j).right_inv hz]
  filter_upwards [(e j).open_target.mem_nhds hj,
    (e j).symm.continuousAt hj ((hc j).isOpen_compl.mem_nhds (mt (eq hj).mpr hy))]
  exact fun z hz ↦ mt (eq hz).mp

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A seam given by an open collar identification. -/
def seam (a : Set X) (b : Set Y) (e : OpenPartialHomeomorph X Y) :=
  {x ∈ a | x ∈ e.source ∧ e x ∈ b}

structure Adhesion (a : Set X) (b : Set Y) (e : OpenPartialHomeomorph X Y)
    {Z : Type} [TopologicalSpace Z]
    (f : OpenPartialHomeomorph X Z) (g : OpenPartialHomeomorph Y Z) : Prop where
  left : a ⊆ f.source
  right : b ⊆ g.source
  closed_left : IsClosed (f '' a)
  closed_right : IsClosed (g '' b)
  eq : ∀ x ∈ seam a b e, f x = g (e x)
  transition : ∀ {x}, x ∈ f.source → ∀ {y}, y ∈ g.source → f x = g y →
    x ∈ e.source ∧ e x = y
  cover : ∀ z, z ∈ f.target ∨ z ∈ g.target

/-- Closed collar trimming. -/
private theorem trim [NormalSpace X] [NormalSpace Y]
    {a : Set X} {b : Set Y} (ha : IsClosed a) (hb : IsClosed b)
    (e : OpenPartialHomeomorph X Y)
    (hl : IsClosed (seam a b e)) (hr : IsClosed (seam b a e.symm)) :
    ∃ c : Set X, seam a b e ⊆ c ∧ c ⊆ e.source ∧ IsClosed c ∧ IsClosed (e '' c) ∧
      ∃ u v, IsOpen u ∧ IsOpen v ∧ a ⊆ u ∧ b ⊆ v ∧ u ∩ c ∩ e ⁻¹' v ⊆ interior c := by
  obtain ⟨p, po, pl, pc⟩ := normal_exists_closure_subset hl e.open_source (fun _ h ↦ h.2.1)
  obtain ⟨q, qo, qr, qc⟩ := normal_exists_closure_subset hr e.open_target (fun _ h ↦ h.2.1)
  let c := closure p ∩ e ⁻¹' closure q
  have cs : c ⊆ e.source := fun _ h ↦ pc h.1
  have cc : IsClosed c := (e.continuousOn.mono pc).preimage_isClosed_of_isClosed
    isClosed_closure isClosed_closure
  have ci : seam a b e ⊆ interior c := by
    rintro x hx
    apply mem_interior_iff_mem_nhds.mpr
    have hy := qr (show e x ∈ seam b a e.symm from
      ⟨hx.2.2, e.map_source hx.2.1, by rw [e.left_inv hx.2.1]; exact hx.1⟩)
    exact inter_mem (mem_of_superset (po.mem_nhds (pl hx)) subset_closure)
      (e.continuousAt hx.2.1 (mem_of_superset (qo.mem_nhds hy) subset_closure))
  have im {d} (dc : d ⊆ c) (hd : IsClosed d) : IsClosed (e '' d) := by
    suffices e '' d = closure q ∩ e.symm ⁻¹' d by
      rw [this]
      exact (e.symm.continuousOn.mono qc).preimage_isClosed_of_isClosed isClosed_closure hd
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(dc hx).2, by simpa only [mem_preimage, e.left_inv (cs (dc hx))] using hx⟩
    · rintro ⟨hy, h⟩
      exact ⟨_, h, e.right_inv (qc hy)⟩
  refine ⟨c, ci.trans interior_subset, cs, cc, im subset_rfl cc, ?_⟩
  let d := c \ interior c
  have dc : d ⊆ c := sdiff_subset
  have hd : IsClosed d := cc.sdiff isOpen_interior
  have hc := ((e.continuousOn.mono (dc.trans cs)).preimage_isClosed_of_isClosed hd hb)
  obtain ⟨u, uo, au, uc⟩ := normal_exists_closure_subset ha hc.isOpen_compl
    (fun _ hx ⟨hd, hy⟩ ↦ hd.2 (ci ⟨hx, cs hd.1, hy⟩))
  refine ⟨u, (e '' (d ∩ closure u))ᶜ, uo, (im (inter_subset_left.trans dc)
    (hd.inter isClosed_closure)).isOpen_compl, au, ?_, ?_⟩
  · rintro _ hy ⟨x, ⟨hd, hu⟩, rfl⟩
    exact uc hu ⟨hd, hy⟩
  · rintro x ⟨⟨hu, hc⟩, hy⟩
    by_contra h
    exact hy ⟨x, ⟨⟨hc, h⟩, subset_closure hu⟩, rfl⟩

private def Sides (X Y : Type) : Bool → Type := Bool.rec X Y

/-- Glue open sets across a partial collar `c`. The graph restricted to
the two open sets must be relatively closed; and every point of `c`
there must be interior to `c`. One can take `c = e.source` if the
graph is relatively closed, or (for instance) trim the collar first. -/
theorem realize_collar [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {e : OpenPartialHomeomorph X Y} {c u : Set X} {v : Set Y}
    (uo : IsOpen u) (vo : IsOpen v) (nu : u.Nonempty) (nv : v.Nonempty)
    (cs : c ⊆ e.source) (j : u ∩ c ∩ e ⁻¹' v ⊆ interior c)
    (closed : ∀ x ∈ u, ∀ y ∈ v, ¬(x ∈ c ∧ e x = y) →
      ∀ᶠ z in 𝓝 (x, y), ¬(z.1 ∈ c ∧ e z.1 = z.2)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z), SecondCountableTopology Z ∧ T2Space Z ∧
      ∃ (f : OpenPartialHomeomorph X Z) (g : OpenPartialHomeomorph Y Z),
        f.source = u ∧ g.source = v ∧
        (∀ x ∈ u, ∀ y ∈ v, f x = g y ↔ x ∈ c ∧ e x = y) ∧
        (∀ z, z ∈ f.target ∨ z ∈ g.target) ∧
        (∀ a ⊆ u, IsClosed a → IsClosed {y | ∃ x ∈ a, x ∈ c ∧ e x = y} → IsClosed (f '' a)) ∧
        (∀ b ⊆ v, IsClosed b → IsClosed {x | ∃ y ∈ b, x ∈ c ∧ e x = y} → IsClosed (g '' b)) := by
  let topo : ∀ i, TopologicalSpace (Sides X Y i) :=
    Bool.rec ‹TopologicalSpace X› ‹TopologicalSpace Y›
  have sc : ∀ i, SecondCountableTopology (Sides X Y i) := by
    rintro (_|_)
    · exact ‹SecondCountableTopology X›
    · exact ‹SecondCountableTopology Y›
  let s : ∀ i, Set (Sides X Y i) := Bool.rec u v
  let r (x : X) (y : Y) := x ∈ c ∧ e x = y
  let t : ∀ i k, Sides X Y i → Sides X Y k → Prop :=
    Bool.rec (Bool.rec Eq r) (Bool.rec (fun y x ↦ r x y) Eq)
  have cyc : OpenCocycle s t := by
    constructor
    · exact Bool.rec uo vo
    · rintro (_|_) _ _ _ _ <;> exact Iff.rfl
    · rintro (_|_) (_|_) _ _ _ _ h <;> first | exact h | exact Eq.symm h
    · rintro (_|_) (_|_) (_|_) x _ y _ z _ p q
      all_goals first | exact (show x = y from p) ▸ q | exact (show y = z from q) ▸ p | skip
      · exact e.injOn (cs p.1) (cs q.1) (p.2.trans q.2.symm)
      · exact p.2.symm.trans q.2
    · rintro (_|_) (_|_) x hx y hy h
      · exact ⟨id, h, continuousAt_id, .of_forall fun _ ↦ rfl⟩
      · have d := mem_interior_iff_mem_nhds.mp (j ⟨⟨hx, h.1⟩, by erw [mem_preimage, h.2]; exact hy⟩)
        exact ⟨e, h.2, e.continuousAt (cs h.1), mem_of_superset d (fun _ z ↦ ⟨z, rfl⟩)⟩
      · obtain ⟨hc, rfl⟩ := h
        have d := mem_interior_iff_mem_nhds.mp (j ⟨⟨hy, hc⟩, hx⟩)
        have hm := e.map_source (cs hc)
        have he := e.symm.continuousAt hm
        refine ⟨e.symm, e.left_inv (cs hc), he, ?_⟩
        rw [← e.left_inv (cs hc)] at d
        filter_upwards [he d, e.open_target.mem_nhds hm]
        exact fun _ hd ht ↦ ⟨hd, e.right_inv ht⟩
      · exact ⟨id, h, continuousAt_id, .of_forall fun _ ↦ rfl⟩
    · rintro (_|_) (_|_) x hx y hy h
      · exact (show IsClosed {z : X × X | z.1 = z.2} from
          isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds h
      · exact closed _ hx _ hy h
      · have hswap : Tendsto Prod.swap (𝓝 (x, y)) (𝓝 (y, x)) :=
          continuous_swap.continuousAt
        exact hswap.eventually (closed _ hy _ hx h)
      · exact (show IsClosed {z : Y × Y | z.1 = z.2} from
          isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds h
  obtain ⟨Z, _, h₁, h₂, f, h⟩ := @OpenCocycle.realize _ _ _ topo sc _ _ cyc
    (Bool.rec nu nv)

  refine ⟨Z, _, h₁, h₂, f false, f true, h.source false, h.source true,
    fun _ hx _ hy => h.eq hx hy, fun z => ?_, fun a ha hc hd => ?_, fun b hb hc hd => ?_⟩
  · obtain ⟨(_|_), hz⟩ := h.cover z
    · exact .inl hz
    · exact .inr hz
  · apply h.isClosed_image ha
    rintro (_|_)
    · change IsClosed {y | ∃ x ∈ a, x = y}
      simpa using hc
    · exact hd
  · apply h.isClosed_image hb
    rintro (_|_)
    · exact hd
    · change IsClosed {x | ∃ y ∈ b, y = x}
      simpa using hc

/-- Glue two pieces along a closed seam via a specified overlap.
We require closedness of the pieces and the seam, but not of the overlap graph;
we first trim the overlap to a thinner closed collar and shrink the
margins to avoid gluing along the edge of that collar. -/
theorem adhesion [NormalSpace X] [NormalSpace Y] [T2Space X] [T2Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {a : Set X} {b : Set Y} (ha : IsClosed a) (hb : IsClosed b)
    (na : a.Nonempty) (nb : b.Nonempty)
    (e : OpenPartialHomeomorph X Y)
    (hl : IsClosed (seam a b e)) (hr : IsClosed (seam b a e.symm)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z), SecondCountableTopology Z ∧ T2Space Z ∧
      ∃ (f : OpenPartialHomeomorph X Z) (g : OpenPartialHomeomorph Y Z),
        Adhesion a b e f g := by
  obtain ⟨c, hc, cs, cc, ic, u, v, uo, vo, au, bv, j⟩ := trim ha hb e hl hr
  have gr : IsClosed {z : X × Y | z.1 ∈ c ∧ e z.1 = z.2} :=
    (cc.preimage continuous_fst).isClosed_eq
      ((e.continuousOn.mono cs).comp continuous_fst.continuousOn (fun _ h ↦ h))
      continuous_snd.continuousOn
  obtain ⟨Z, _, h₁, h₂, f, g, fu, gv, h, cover, left, right⟩ :=
    realize_collar uo vo (na.mono au) (nb.mono bv) cs j
      (fun _ _ _ _ he => gr.isOpen_compl.mem_nhds he)
  refine ⟨Z, _, h₁, h₂, f, g, fu.symm ▸ au, gv.symm ▸ bv,
    left _ au ha ?_, right _ bv hb ?_, ?_, ?_, cover⟩
  · have et : e '' c ⊆ e.target := image_subset_iff.mpr (fun _ hx ↦ e.map_source (cs hx))
    convert (e.symm.continuousOn.mono et).preimage_isClosed_of_isClosed ic ha using 1
    ext y
    constructor
    · rintro ⟨x, hx, hc, rfl⟩
      exact ⟨⟨x, hc, rfl⟩, by rw [mem_preimage, e.left_inv (cs hc)]; exact hx⟩
    · rintro ⟨⟨x, hc, rfl⟩, hx⟩
      rw [mem_preimage, e.left_inv (cs hc)] at hx
      exact ⟨x, hx, hc, rfl⟩
  · convert (e.continuousOn.mono cs).preimage_isClosed_of_isClosed cc hb using 1
    ext
    simp [and_comm]
  · exact fun x hx ↦ (h _ (au hx.1) _ (bv hx.2.2)).mpr ⟨hc hx, rfl⟩
  · intro x hx y hy he
    have hh := (h _ (fu ▸ hx) _ (gv ▸ hy)).mp he
    exact ⟨cs hh.1, hh.2⟩

section

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {a : Set X} {b : Set Y} (e : OpenPartialHomeomorph X Y)
  {i : OpenPartialHomeomorph S X} (hi : ∀ x, x ∈ i.source)
  {j : OpenPartialHomeomorph T Y} (hj : ∀ y, y ∈ j.source)

include hi in
private theorem closed_pre (ha : closure a ∩ i.target ⊆ a) : IsClosed (i ⁻¹' a) := by
  have eq : i ⁻¹' a = i ⁻¹' closure a := Subset.antisymm
    (preimage_mono subset_closure)
    (fun x hx ↦ ha ⟨hx, i.map_source (hi x)⟩)
  exact eq.symm ▸ isClosed_closure.preimage
    (continuous_iff_continuousAt.mpr fun x ↦ i.continuousAt (hi x))

private theorem ne_pre (ha : a ⊆ i.target) (na : a.Nonempty) : (i ⁻¹' a).Nonempty := by
  obtain ⟨x, hx⟩ := na
  exact ⟨_, show i (i.symm x) ∈ a from (i.right_inv (ha hx)).symm ▸ hx⟩

include hi in
private theorem seam_pre (hb : b ⊆ j.target) :
    seam (i ⁻¹' a) (j ⁻¹' b) ((i.trans e).trans j.symm) = i ⁻¹' seam a b e := by
  ext x
  change (i x ∈ a ∧ ((x ∈ i.source ∧ i x ∈ e.source) ∧ e (i x) ∈ j.target)
    ∧ j (j.symm (e (i x))) ∈ b) ↔ _
  constructor
  · rintro ⟨hx, ⟨⟨_, hs⟩, ht⟩, hy⟩
    rw [j.right_inv ht] at hy
    exact ⟨hx, hs, hy⟩
  · rintro ⟨hx, hs, hy⟩
    exact ⟨hx, ⟨⟨hi x, hs⟩, hb hy⟩, (j.right_inv (hb hy)).symm ▸ hy⟩

variable {Z : Type} [TopologicalSpace Z]
  {f : OpenPartialHomeomorph S Z} {g : OpenPartialHomeomorph T Z}

private theorem pull_src (ha : a ⊆ i.target) (hf : i ⁻¹' a ⊆ f.source) :
    a ⊆ (i.symm.trans f).source :=
  fun x hx ↦ ⟨ha hx, hf (show i (i.symm x) ∈ a from (i.right_inv (ha hx)).symm ▸ hx)⟩

include hi in
private theorem pull_cl (ha : a ⊆ i.target) (hc : IsClosed (f '' (i ⁻¹' a))) :
    IsClosed ((i.symm.trans f) '' a) := by
  change IsClosed ((f ∘ i.symm) '' a)
  rw [image_comp]
  have eq : i.symm '' a = i ⁻¹' a := Subset.antisymm
    (image_subset_iff.mpr fun x hx ↦
      show i (i.symm x) ∈ a from (i.right_inv (ha hx)).symm ▸ hx)
    (fun x hx ↦ ⟨i x, hx, i.left_inv (hi x)⟩)
  rwa [eq]

include hi in
private theorem pull_cov : f.target ⊆ (i.symm.trans f).target :=
  fun _ hx ↦ ⟨hx, hi _⟩

include hi hj in
private theorem pull_adh (ha : a ⊆ i.target) (hb : b ⊆ j.target)
    (h : Adhesion (i ⁻¹' a) (j ⁻¹' b) ((i.trans e).trans j.symm) f g) :
    Adhesion a b e (i.symm.trans f) (j.symm.trans g) where
  left := pull_src ha h.left
  right := pull_src hb h.right
  closed_left := pull_cl hi ha h.closed_left
  closed_right := pull_cl hj hb h.closed_right
  eq x hx := by
    have eq := h.eq
    rw [seam_pre e hi hb] at eq
    have ex := i.right_inv (ha hx.1)
    have ef := eq (i.symm x) (show i (i.symm x) ∈ _ from ex.symm ▸ hx)
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply, ex] at ef
    exact ef
  transition := by
    intro x hx y hy he
    have hh : ((i.symm x ∈ i.source ∧ i (i.symm x) ∈ e.source) ∧
        e (i (i.symm x)) ∈ j.target) ∧ j.symm (e (i (i.symm x))) = j.symm y :=
      h.transition hx.2 hy.2 he
    rw [i.right_inv hx.1] at hh
    exact ⟨hh.1.1.2, j.symm.injOn hh.1.2 hy.1 hh.2⟩
  cover z := (h.cover z).imp (fun hx ↦ pull_cov hi hx) (fun hy ↦ pull_cov hj hy)

end

/-- Relative version: the cores and seam need only be closed in
the respective open margins. -/
theorem adhesion_rel [T3Space X] [T3Space Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    {a u : Set X} {b v : Set Y} (hu : IsOpen u) (hv : IsOpen v)
    (au : a ⊆ u) (bv : b ⊆ v)
    (ha : closure a ∩ u ⊆ a) (hb : closure b ∩ v ⊆ b)
    (na : a.Nonempty) (nb : b.Nonempty) (e : OpenPartialHomeomorph X Y)
    (hl : closure (seam a b e) ∩ u ⊆ seam a b e)
    (hr : closure (seam b a e.symm) ∩ v ⊆ seam b a e.symm) :
    ∃ (Z : Type) (_ : TopologicalSpace Z), SecondCountableTopology Z ∧ T2Space Z ∧
      ∃ (f : OpenPartialHomeomorph X Z) (g : OpenPartialHomeomorph Y Z),
        Adhesion a b e f g ∧ f.source ⊆ u ∧ g.source ⊆ v := by
  have : Nonempty u := (na.mono au).to_subtype
  have : Nonempty v := (nb.mono bv).to_subtype
  let i := hu.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  let j := hv.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  have hi (x) : x ∈ i.source := mem_univ _
  have hj (y) : y ∈ j.source := mem_univ _
  rw [show u = i.target by simp [i]] at au ha hl ⊢
  rw [show v = j.target by simp [j]] at bv hb hr ⊢
  have hc : IsClosed (seam (i ⁻¹' a) (j ⁻¹' b) ((i.trans e).trans j.symm)) := by
    rw [seam_pre e hi bv]
    exact closed_pre hi hl
  have hc' : IsClosed (seam (j ⁻¹' b) (i ⁻¹' a) ((i.trans e).trans j.symm).symm) := by
    rw [OpenPartialHomeomorph.trans_assoc]
    change IsClosed (seam _ _ ((j.trans e.symm).trans i.symm))
    rw [seam_pre e.symm hj au]
    exact closed_pre hj hr
  obtain ⟨Z, _, h₁, h₂, f, g, h⟩ := adhesion
    (closed_pre hi ha) (closed_pre hj hb) (ne_pre au na) (ne_pre bv nb) _ hc hc'
  exact ⟨Z, _, h₁, h₂, _, _, pull_adh e hi hj au bv h,
    fun _ hx ↦ hx.1, fun _ hy ↦ hy.1⟩

namespace Adhesion

variable {Z : Type} [TopologicalSpace Z] {a : Set X} {b : Set Y}
  {e : OpenPartialHomeomorph X Y} {f : OpenPartialHomeomorph X Z}
  {g : OpenPartialHomeomorph Y Z}

theorem inter (h : Adhesion a b e f g) : f '' a ∩ g '' b = f '' seam a b e := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
    obtain ⟨hs, rfl⟩ := h.transition (h.left hx) (h.right hy) he.symm
    exact ⟨x, ⟨hx, hs, hy⟩, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨mem_image_of_mem _ hx.1, e x, hx.2.2, (h.eq x hx).symm⟩

theorem overlap (h : Adhesion a b e f g)
    {x} (hx : x ∈ (f.trans g.symm).source) :
    x ∈ e.source ∧ (f.trans g.symm) x = e x :=
  let h' := h.transition hx.1 (g.map_target hx.2) (g.right_inv hx.2).symm
  ⟨h'.1, h'.2.symm⟩

theorem overlap_symm (h : Adhesion a b e f g)
    {y} (hy : y ∈ (g.trans f.symm).source) :
    y ∈ e.target ∧ (g.trans f.symm) y = e.symm y := by
  obtain ⟨hs, he⟩ := h.transition (f.map_target hy.2) hy.1 (f.right_inv hy.2)
  exact ⟨he ▸ e.map_source hs, (e.left_inv hs).symm.trans (congrArg _ he)⟩

theorem germ (h : Adhesion a b e f g)
    {x} (hx : x ∈ seam a b e) : f =ᶠ[𝓝 x] g ∘ e := by
  have hs : x ∈ (f.trans g.symm).source :=
    ⟨h.left hx.1, show f x ∈ g.target from (h.eq x hx).symm ▸ g.map_source (h.right hx.2.2)⟩
  filter_upwards [(f.trans g.symm).open_source.mem_nhds hs] with _ hw
  rw [Function.comp_apply, ← (h.overlap hw).2]
  exact (g.right_inv hw.2).symm

end Adhesion

theorem image_seam (a : Set X) (b : Set Y) (e : OpenPartialHomeomorph X Y) :
    e '' seam a b e = seam b a e.symm := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hs, hy⟩, rfl⟩
    exact ⟨hy, e.map_source hs, (e.left_inv hs).symm ▸ hx⟩
  · rintro y ⟨hy, ht, hx⟩
    exact ⟨e.symm y, ⟨hx, e.map_target ht, (e.right_inv ht).symm ▸ hy⟩, e.right_inv ht⟩

/-- Adjust overlap so intended seam coincides with actual seam. -/
theorem restrict_seam {a : Set X} {b : Set Y} {e : OpenPartialHomeomorph X Y}
    {S : Set X} (hs : S ⊆ seam a b e)
    (only : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ a → e y ∈ b → y ∈ S) :
    ∃ c, ∃ hc : IsOpen c, seam a b (e.restrOpen c hc) = S := by
  refine ⟨interior {y | y ∈ a → e y ∈ b → y ∈ S}, isOpen_interior, ?_⟩
  apply Subset.antisymm
  · exact fun _ hx ↦ interior_subset hx.2.1.2 hx.1 hx.2.2
  · intro x hx
    obtain ⟨ha, he, hb⟩ := hs hx
    exact ⟨ha, ⟨he, mem_interior_iff_mem_nhds.mpr (only x hx)⟩, hb⟩

/-! ## Open partial homeomorphism along a set -/

/-- A local homeomorphism along K restricts to a single homeomorphism
on a neighborhood, if it embeds K. The embedding hypothesis is expressed
directly as localization of inverse images. The proof glues the inverse germs. -/
theorem exists_oph [RegularSpace Y] [SecondCountableTopology Y] [Nonempty X]
    {f : X → Y} {K U : Set X} (ho : IsOpen U) (hs : K ⊆ U)
    (hf : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ e =ᶠ[𝓝 x] f)
    (he : ∀ x ∈ K, ∀ s ∈ 𝓝 x, ∀ᶠ y in 𝓝 (f x), ∀ z ∈ K, f z = y → z ∈ s) :
    ∃ e : OpenPartialHomeomorph X Y, K ⊆ e.source ∧ e.source ⊆ U ∧ ⇑e = f := by
  have hopen (x) (hx : x ∈ K) : ∀ᶠ z in 𝓝 x, map f (𝓝 z) = 𝓝 (f z) := by
    obtain ⟨e, hs, he⟩ := hf x hx
    filter_upwards [e.open_source.mem_nhds hs, he.eventually_nhds] with z hs he
    rw [← map_congr he, e.map_nhds_eq hs, he.self_of_nhds]
  let P y (g : Y → X) := ∀ z ∈ K, f z = y → g ∘ f =ᶠ[𝓝 z] id
  have hex : ∀ y ∈ f '' K, ∃ g, ∀ᶠ w in 𝓝 y, w ∈ f '' K → P w g := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, hs, eq⟩ := hf x hx
    have hi : e.symm ∘ f =ᶠ[𝓝 x] id := by
      filter_upwards [e.open_source.mem_nhds hs, eq] with z hs eq
      rw [Function.comp_apply, ← eq, e.left_inv hs, id_eq]
    exact ⟨e.symm, (he x hx _ hi.eventually_nhds).mono fun _ hw _ ↦ hw⟩
  obtain ⟨g, hg⟩ := glue_germs P hex (by
    rintro _ ⟨x, hx, rfl⟩ g g' hi hi'
    rw [← (hopen x hx).self_of_nhds]
    exact eventually_map.mpr ((hi x hx rfl).trans (hi' x hx rfl).symm))
  let s := U ∩ interior {x | map f (𝓝 x) = 𝓝 (f x) ∧ g (f x) = x}
  have ks : K ⊆ s := by
    intro x hx
    obtain ⟨g', hi, eq⟩ := hg (f x) (mem_image_of_mem _ hx)
    rw [← (hopen x hx).self_of_nhds] at eq
    have he' : g ∘ f =ᶠ[𝓝 x] g' ∘ f := eventually_map.mp eq
    exact ⟨hs hx, mem_interior_iff_mem_nhds.mpr
      ((hopen x hx).and (he'.trans (hi x hx rfl)))⟩
  have so : IsOpen s := ho.inter isOpen_interior
  have hop {x} (hx : x ∈ s) : map f (𝓝 x) = 𝓝 (f x) := (interior_subset hx.2).1
  have hi : LeftInvOn g f s := fun _ hx ↦ (interior_subset hx.2).2
  let e : OpenPartialHomeomorph X Y :=
    { toFun := f
      invFun := g
      source := s
      target := f '' s
      open_source := so
      map_source' := fun _ hx ↦ mem_image_of_mem _ hx
      left_inv' := hi
      map_target' := by rintro _ ⟨x, hx, rfl⟩; rwa [hi hx]
      right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hi hx]
      open_target := isOpen_iff_mem_nhds.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        rw [← hop hx]
        exact image_mem_map (so.mem_nhds hx))
      continuousOn_toFun := fun _ hx ↦ ContinuousAt.continuousWithinAt (hop hx).le
      continuousOn_invFun := by
        rintro _ ⟨x, hx, rfl⟩
        apply ContinuousAt.continuousWithinAt
        rw [ContinuousAt, hi hx, ← hop hx, tendsto_map'_iff]
        exact tendsto_id.congr' (mem_of_superset (so.mem_nhds hx) fun _ hz ↦ (hi hz).symm) }
  exact ⟨e, ks, inter_subset_left, rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue
