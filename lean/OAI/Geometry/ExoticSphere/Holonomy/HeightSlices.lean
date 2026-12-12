import OAI.Geometry.ExoticSphere.Holonomy.MappingGroupoids
import OAI.Geometry.Skein.CollaredCut.Intervals

/-!
Removing finitely many height levels leaves disjoint disk patches. Refinements assemble these
patches into a diagram over the surface.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

/-! Disjoint disk decompositions of a bridged surface minus levels. -/

namespace HeightCuts

variable {S : Manifold.Collars.OrientedManifold 2}

/-- A finite union of disjointly embedded open disks. -/
def DisjointDiskCover (u : Set S.X) : Prop :=
  ∃ (n : ℕ) (p : Fin n → Manifold.Collars.OrientedEmbedding Disk S),
    Pairwise (fun i j => Disjoint (range (p i).f) (range (p j).f)) ∧
    u = ⋃ i, range (p i).f

theorem disjointDiskCover {I : Type} [Finite I] (p : I → Manifold.Collars.OrientedEmbedding Disk S)
    (d : Pairwise (fun i j => Disjoint (range (p i).f) (range (p j).f))) :
    DisjointDiskCover (⋃ i, range (p i).f) := by
  let := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  refine ⟨_, p ∘ e, (fun _ _ h => d (e.injective.ne h)), ?_⟩
  exact (e.surjective.iUnion_comp _).symm

theorem disjointDiskCover_single (p : Manifold.Collars.OrientedEmbedding Disk S) :
    DisjointDiskCover (range p.f) :=
  ⟨1, fun _ => p, fun _ _ h => False.elim (h (Subsingleton.elim ..)),
   iUnion_const _ |>.symm⟩

theorem disjointDiskCover_union {I : Type} [Finite I] (u : I → Set S.X)
    (h : ∀ i, DisjointDiskCover (u i)) (d : Pairwise fun i j => Disjoint (u i) (u j)) :
    DisjointDiskCover (⋃ i, u i) := by
  choose n p a e using h
  have le (i : I) (j) : range (p i j).f ⊆ u i := e i ▸ subset_iUnion (fun j => range (p i j).f) j
  rw [show (⋃ i, u i) = ⋃ j : Σ i, Fin (n i), range (p j.1 j.2).f by
      simp_rw [iUnion_sigma, e]]
  apply disjointDiskCover
  rintro ⟨i, j⟩ ⟨k, l⟩ ne
  by_cases eq : i = k
  · cases eq
    exact a i (fun e => ne (by cases e; rfl))
  · exact (d eq).mono (le i j) (le k l)

variable (b : HeightDecomposition S)

def openBand : Set S.X := { x | -1 < b.height x ∧ b.height x < 1 }

abbrev domainOfCharts := Fin b.n × Disk.X

def inject (x : domainOfCharts b) : S.X := (b.middle x.1).f x.2

lemma inject_height (x : domainOfCharts b) : b.height (inject b x) = x.2.2.val := b.level ..

lemma inject_inj : Injective (inject b) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ e
  by_cases h : i = j
  · cases h
    exact Prod.ext rfl ((b.middle i).inj e)
  · exact False.elim (disjoint_left.mp (b.disjoint h)
      (mem_range_self x) ⟨y, e.symm⟩)

lemma range_inject : range (inject b) = HeightCuts.openBand b := by
  rw [HeightCuts.openBand, ← b.middle_range]
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨i, y⟩, rfl⟩; exact ⟨i, y, rfl⟩
  · rintro ⟨i, y, rfl⟩; exact ⟨⟨i, y⟩, rfl⟩

lemma inject_mem (x : domainOfCharts b) : inject b x ∈ HeightCuts.openBand b :=
  range_inject b ▸ mem_range_self _

open Skein.SeamGrammar

def tighten (p : CollarProfile) : Manifold.Collars.OrientedEmbedding Disk Disk :=
  ⟨Prod.map id p.bandMap, (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.bandOrientation).prod p.bandMap_pos,
    injective_id.prodMap p.bandMap_strict.injective⟩

variable (p : CollarProfile)

def tightenRow : domainOfCharts b → domainOfCharts b := Prod.map id (tighten p).f

def squeeze (x : S.X) : S.X := by
  classical
  exact if h : x ∈ range (inject b) then inject b (tightenRow b p h.choose) else x

lemma squeeze_out {x} (h : x ∉ HeightCuts.openBand b) : squeeze b p x = x :=
  dite_eq_right (by rw [range_inject]; exact h)

lemma squeeze_in (x : domainOfCharts b) :
    squeeze b p (inject b x) = inject b (tightenRow b p x) := by
  have h := mem_range_self (f := inject b) x
  rw [squeeze, dite_eq_left h, inject_inj b h.choose_spec]

lemma squeeze_openBand (x) : squeeze b p x ∈ HeightCuts.openBand b ↔ x ∈ HeightCuts.openBand b := by
  by_cases h : x ∈ HeightCuts.openBand b
  · obtain ⟨y, rfl⟩ := (range_inject b).symm ▸ h
    rw [squeeze_in]
    exact iff_of_true (inject_mem ..) h
  · rw [squeeze_out _ _ h]

lemma squeeze_inj : Injective (squeeze b p) := by
  intro x y e
  have m : x ∈ HeightCuts.openBand b ↔ y ∈ HeightCuts.openBand b := by
    rw [← squeeze_openBand b p x, ← squeeze_openBand b p y, e]
  by_cases h : x ∈ HeightCuts.openBand b
  · obtain ⟨u, rfl⟩ : x ∈ range (inject b) := (range_inject b).symm ▸ h
    obtain ⟨v, rfl⟩ : y ∈ range (inject b) := (range_inject b).symm ▸ m.mp h
    rw [squeeze_in, squeeze_in] at e
    have := injective_id.prodMap (tighten p).inj (inject_inj b e)
    cases this; rfl
  · rw [squeeze_out _ _ h, squeeze_out _ _ (mt m.mpr h)] at e; exact e

lemma squeeze_pos (x)
    (l : b.height x = -1 → p.FixesEnd false 1) (r : b.height x = 1 → p.FixesEnd true 1) :
    Manifold.Orientation.PreservesOrientationAt S.orientation S.orientation (squeeze b p) x := by
  by_cases h : x ∈ HeightCuts.openBand b
  · obtain ⟨⟨i, y⟩, rfl⟩ : x ∈ range (inject b) := (range_inject b).symm ▸ h
    refine ((b.middle i).preservesOrientation.pointwise y).of_comp_right ?_
    rw [show squeeze b p ∘ (b.middle i).f =
        (b.middle i).f ∘ (tighten p).f from funext fun z => squeeze_in b p (i, z)]
    exact ((tighten p).preservesOrientation.comp (b.middle i).preservesOrientation).pointwise _
  refine ((Manifold.Orientation.PreservesOrientation.identity _).pointwise x).germ ?_
  have hg : ∀ᶠ t in 𝓝 (b.height x), t ∈ Ioo (-1) 1 → p t = t := by
    change ¬(-1 < b.height x ∧ b.height x < 1) at h

    rcases lt_trichotomy (b.height x) (-1) with e|e|e
    · exact (eventually_lt_nhds e).mono fun _ ht k => False.elim (ht.not_gt k.1)
    · rw [e]
      exact ((CollarProfile.fixesEnd_one_iff _ _).mp (l e)).mono fun _ a _ => a
    rcases lt_trichotomy (b.height x) 1 with f|f|f
    · exact (h ⟨e, f⟩).elim
    · rw [f]
      exact ((CollarProfile.fixesEnd_one_iff _ _).mp (r f)).mono fun _ a _ => a
    · exact (eventually_gt_nhds f).mono fun _ ht k => False.elim (ht.not_gt k.2)
  refine ((b.continuous.tendsto x).eventually hg).mono ?_
  intro z hz
  by_cases k : z ∈ HeightCuts.openBand b
  · specialize hz k
    obtain ⟨y, rfl⟩ : z ∈ range (inject b) := (range_inject b).symm ▸ k
    rw [squeeze_in]
    rw [inject_height] at hz
    exact congrArg (inject b) (Prod.ext rfl (Prod.ext rfl (Subtype.ext hz.symm)))
  · exact (squeeze_out b p k).symm

lemma image_openBand : squeeze b p '' HeightCuts.openBand b =
    {x | b.height x ∈ Ioo (p (-1)) (p 1)} := by
  ext x
  constructor
  · rintro ⟨_, h, rfl⟩
    rw [← range_inject] at h
    obtain ⟨y, rfl⟩ := h
    rw [squeeze_in, mem_ofPred, inject_height]
    exact ⟨p.strict y.2.2.prop.1, p.strict y.2.2.prop.2⟩

  · intro h
    obtain ⟨⟨i, a, t⟩, rfl⟩ : x ∈ range (inject b) := by
      rw [range_inject]
      exact ⟨p.low.trans_lt h.1, h.2.trans_le p.high⟩
    rw [mem_ofPred, inject_height] at h
    obtain ⟨v,rfl⟩ : t ∈ range p.bandMap := by rw [p.range_bandMap]; exact h
    exact ⟨_, inject_mem b (i, a, v), squeeze_in b p _⟩

lemma image_disjointDiskCover (u : Set S.X) (hu : DisjointDiskCover u)
    (l : ∀ x ∈ u, b.height x = -1 → p.FixesEnd false 1)
    (r : ∀ x ∈ u, b.height x = 1 → p.FixesEnd true 1) :
    DisjointDiskCover (squeeze b p '' u) := by
  obtain ⟨n, q, d, rfl⟩ := hu
  have m (i z) : (q i).f z ∈ ⋃ i, range (q i).f :=
    mem_iUnion.mpr ⟨i, z, rfl⟩
  refine ⟨n, fun i => ⟨squeeze b p ∘ (q i).f, Manifold.Orientation.positive_of
    (fun z => ((q i).preservesOrientation.pointwise z).comp (squeeze_pos b p _ (l _ (m i z)) (r _ (m i z)))),
    (squeeze_inj b p).comp (q i).inj⟩, ?_, ?_⟩
  · intro i j h
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, e⟩
    exact disjoint_left.mp (d h) (mem_range_self z) ⟨w, squeeze_inj b p e⟩
  · rw [image_iUnion]
    simp_rw [← range_comp]

lemma image_shape (u : Set S.X) (hu : DisjointDiskCover u) (h : HeightCuts.openBand b ⊆ u)
    (l : ∀ x ∈ u, b.height x = -1 → p.FixesEnd false 1)
    (r : ∀ x ∈ u, b.height x = 1 → p.FixesEnd true 1) :
    DisjointDiskCover ({x | b.height x ∈ Ioo (p (-1)) (p 1)} ∪ (u \ HeightCuts.openBand b)) := by
  have e : squeeze b p '' (u \ HeightCuts.openBand b) = u \ HeightCuts.openBand b := by
    ext x
    constructor
    · rintro ⟨y, m, rfl⟩; rw [squeeze_out b p m.2]; exact m
    · exact fun m => ⟨x, m, squeeze_out b p m.2⟩
  rw [← e, ← image_openBand, ← image_union, union_sdiff_cancel h]
  exact image_disjointDiskCover b p u hu l r

lemma openBand_disjointDiskCover : DisjointDiskCover (HeightCuts.openBand b) := by
  rw [HeightCuts.openBand, ← b.middle_range]; exact disjointDiskCover _ b.disjoint

lemma left_disjointDiskCover (t : Band) :
    DisjointDiskCover {x | b.height x < t.val} := by
  obtain ⟨q, l, r⟩ := CollarProfile.exists_affineAtEnd le_rfl t.prop.1 t.prop.2.le
    (show (0 : ℝ) < 1 from zero_lt_one) zero_lt_one
  have w := image_shape b q {x | b.height x < 1}
    (by rw [← b.left_range]; exact disjointDiskCover_single _)
    (fun _ h => h.2) (fun _ _ _ => l)
    (fun _ h e => False.elim (ne_of_lt h e))
  have qe : q (-1) = -1 := l.endpoint_eq
  have qf : q 1 = t.val := r.endpoint_eq
  rw [qe, qf] at w
  convert w using 1
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_ofPred, mem_Ioo, HeightCuts.openBand]
  have := t.prop.1
  have := t.prop.2
  grind

lemma right_disjointDiskCover (t : Band) :
    DisjointDiskCover {x | t.val < b.height x} := by
  obtain ⟨q, l, r⟩ := CollarProfile.exists_affineAtEnd t.prop.1.le t.prop.2 le_rfl
    zero_lt_one zero_lt_one
  have w := image_shape b q {x | -1 < b.height x}
    (by rw [← b.right_range]; exact disjointDiskCover_single _)
    (fun _ h => h.1)
    (fun _ h e => False.elim (ne_of_gt h e)) (fun _ _ _ => r)
  have qe : q (-1) = t.val := l.endpoint_eq
  have qf : q 1 = 1 := r.endpoint_eq
  rw [qe, qf] at w
  convert w using 1
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_ofPred, mem_Ioo, HeightCuts.openBand]
  have := t.prop.1
  have := t.prop.2
  grind

open Skein.CollaredCut hiding CutInterval

lemma inner_disjointDiskCover (s : Skein.CollaredCut.CutInterval) :
    DisjointDiskCover {x | b.height x ∈ Ioo s.a s.b} := by
  rw [← s.strip_neg_one, ← s.strip_one, ← image_openBand]
  exact image_disjointDiskCover b _ _ (openBand_disjointDiskCover b)
    (fun _ h e => (h.1.ne' e).elim) (fun _ h e => (h.2.ne e).elim)

def heightSlice (r : CutScale) (j : r.GapIndex) : Set S.X :=
  { x | b.height x ∈ Ioo (r.cutInterval j).a (r.cutInterval j).b ∨
    b.height x ≤ -1 ∧ j = r.first ∨ 1 ≤ b.height x ∧ j = r.last }

lemma heightSlice_disjointDiskCover (r : CutScale) (j : r.GapIndex) :
    DisjointDiskCover (heightSlice b r j) := by
  have ne : r.first ≠ r.last := by
    simp [CutScale.first,CutScale.last]
  by_cases l : j = r.first
  · subst j
    convert left_disjointDiskCover b (r.height 0) using 1
    ext x
    rw [heightSlice, mem_ofPred, r.cutInterval_first, mem_ofPred]
    simp only [CutInterval.left, mem_Ioo]
    have := (r.height 0).prop.1
    grind
  by_cases k : j = r.last
  · subst j
    convert right_disjointDiskCover b (r.height r.top) using 1
    ext x
    rw [heightSlice, mem_ofPred, r.cutInterval_last, mem_ofPred]
    simp only [CutInterval.right, mem_Ioo]
    have := (r.height r.top).prop.2
    grind
  simpa only [heightSlice, l, k, and_false, or_false] using inner_disjointDiskCover b
    (r.cutInterval j)

/-- Removing a finite set of heights. -/
def levelComplement (V : Set Band) : Set S.X :=
  {x | ∀ t ∈ V, b.height x ≠ t.val}

lemma levelComplement_disjointDiskCover (V : Set Band) (hv : V.Finite) (hn : V.Nonempty) :
    DisjointDiskCover (levelComplement b V) := by
  obtain ⟨r, rfl⟩ := CutScale.exists_range_eq V hv hn
  have rng {x : S.X} {j : r.GapIndex} (m : b.height x ∈ Ioo (r.cutInterval j).a
        (r.cutInterval j).b) :
      b.height x ∈ Ioo (-1) 1 :=
    ⟨(r.cutInterval j).lo.trans_lt m.1, m.2.trans_le (r.cutInterval j).hi⟩
  have inside {x : S.X} {j : r.GapIndex} (g : b.height x ∈ Ioo (-1) 1) :
      x ∈ heightSlice b r j ↔ (⟨b.height x, g⟩ : Band) ∈ (r.cutInterval j).region := by
    rw [heightSlice, mem_ofPred]
    simp only [g.1.not_ge, g.2.not_ge, false_and, or_false]
    rfl
  have cv : levelComplement b (range r.height) = ⋃ j, heightSlice b r j := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro h
      rcases le_or_gt (b.height x) (-1) with l|l
      · exact ⟨_, .inr (.inl ⟨l, rfl⟩)⟩
      rcases le_or_gt 1 (b.height x) with u|u
      · exact ⟨_, .inr (.inr ⟨u, rfl⟩)⟩
      obtain ⟨j, m⟩ := (r.exists_mem_region ⟨b.height x, l, u⟩).mpr (fun z => h _ z rfl)
      exact ⟨_, .inl m⟩
    · rintro ⟨j, m⟩ t ⟨i, rfl⟩ e
      have g : b.height x ∈ Ioo (-1) 1 := e.symm ▸ (r.height i).prop
      exact r.avoids_labeledScale i j ((show (⟨b.height x, g⟩ : Band) =
            r.height i from Subtype.ext e) ▸ (inside g).mp m)
  rw [cv]
  apply disjointDiskCover_union _ (heightSlice_disjointDiskCover b r)
  intro i j ne
  rw [disjoint_left]
  intro x l m
  by_cases g : b.height x ∈ Ioo (-1) 1
  · exact ne (r.region_unique ((inside g).mp l) ((inside g).mp m))
  · have l' := l.resolve_left (fun h => g (rng h))
    have m' := m.resolve_left (fun h => g (rng h))
    grind

lemma dense_levelComplement (V : Set Band) (hv : V.Finite) : Dense (levelComplement b V) := by
  intro x
  by_cases h : x ∈ HeightCuts.openBand b
  · rw [← range_inject] at h
    obtain ⟨⟨i, y, w⟩, rfl⟩ := h
    let f := fun t => (b.middle i).f (y, t)
    have hf : Continuous f :=
      (b.middle i).embedding.continuous.comp (continuous_const.prodMk continuous_id)
    have c : Tendsto f (𝓝[≠] w) (𝓝 (f w)) :=
      (hf.tendsto w).mono_left nhdsWithin_le_nhds
    refine mem_closure_iff_frequently.mpr
      (Frequently.filter_mono (frequently_map.mpr (Eventually.frequently ?_)) c)
    have u : (V \ {w})ᶜ ∈ 𝓝[≠] w :=
      nhdsWithin_le_nhds (((hv.subset Set.sdiff_subset).isClosed.isOpen_compl).mem_nhds
        (fun h => h.2 rfl))
    filter_upwards [u, self_mem_nhdsWithin] with t ht ne
    intro v hv et
    have : t = v := Subtype.ext ((b.level i y t).symm.trans et)
    exact ht ⟨this.symm ▸ hv, ne⟩
  apply subset_closure
  intro t _ e
  exact h (show b.height x ∈ Ioo (-1) 1 from e.symm ▸ t.prop)

end HeightCuts
end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Function Filter
open scoped _root_.Topology

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG _root_.CategoryTheory Skein.CollaredCut

/-- `mark` embeds abstract levels into heights (usually identity, but can scale or reverse as
needed). -/
structure HeightCuts (A : Atlas) (l : A.withDisk.Label) where
  decomposition : HeightDecomposition (A.withDisk.productChart l).surface
  mark : Band ↪ Band

namespace HeightCuts

abbrev cuts (r : CutScale) : Set Band := range r.height

private def merged (r s : CutScale) : CutScale := (r.exists_union s).choose

private lemma merged_cuts (r s : CutScale) :
    cuts (merged r s) = cuts r ∪ cuts s :=
  (r.exists_union s).choose_spec

def merge (r : CutScale) : CutScale ⥤ CutScale where
  obj := merged r
  map f := CutScale.ofSubset (by
    change cuts _ ⊆ cuts _
    rw [merged_cuts, merged_cuts]
    exact union_subset_union subset_rfl f.subset)
  map_id _ := Subsingleton.elim ..
  map_comp _ _ := Subsingleton.elim ..

lemma merge_cuts (r s : CutScale) :
    cuts ((merge r).obj s) = cuts r ∪ cuts s :=
  merged_cuts r s

def first (r s : CutScale) : (merge r).obj s ⟶ r :=
  CutScale.ofSubset (by
    change cuts r ⊆ cuts _
    rw [merge_cuts]; exact subset_union_left)

def second (r s : CutScale) : (merge r).obj s ⟶ s :=
  CutScale.ofSubset (by
    change cuts s ⊆ cuts _
    rw [merge_cuts]; exact subset_union_right)

abbrev singleSurface (A : Atlas) (l : A.withDisk.Label) :=
  surfaceContext A.withDisk l Topology.Prism.unit

variable {A : Atlas} {l : A.withDisk.Label} (B : HeightCuts A l)

def regularRegion (U : Set Band) : Set (A.withDisk.productChart l).surface.X :=
  levelComplement B.decomposition (B.mark '' U)

lemma mem_regularRegion (U) (x) :
    x ∈ B.regularRegion U ↔ ∀ t ∈ U, B.decomposition.height x ≠ (B.mark t).val :=
  ⟨fun h _ ht => h _ ⟨_, ht, rfl⟩, by rintro h _ ⟨t, ht, rfl⟩; exact h _ ht⟩

lemma regularRegion_mono : Antitone B.regularRegion :=
  fun _ _ h _ hx => (B.mem_regularRegion ..).mpr fun _ ht =>
    (B.mem_regularRegion ..).mp hx _ (h ht)

lemma regularRegion_union (U V : Set Band) :
    B.regularRegion (U ∪ V) = B.regularRegion U ∩ B.regularRegion V := by
  ext x
  rw [mem_regularRegion, mem_inter_iff, mem_regularRegion, mem_regularRegion]
  exact ⟨fun h => ⟨fun t ht => h t (.inl ht), fun t ht => h t (.inr ht)⟩,
    fun h t m => m.elim (h.1 t) (h.2 t)⟩

lemma regularRegion_inter (U V : Set Band) :
    B.regularRegion (U ∩ V) = B.regularRegion U ∪ B.regularRegion V := by
  apply Subset.antisymm _
    (union_subset (B.regularRegion_mono inter_subset_left) (B.regularRegion_mono inter_subset_right))
  intro x hx
  rw [mem_union, mem_regularRegion, mem_regularRegion]
  by_contra! e
  obtain ⟨⟨t, m, h⟩, u, n, k⟩ := e
  obtain rfl : t = u := B.mark.injective (Subtype.ext (h.symm.trans k))
  exact (B.mem_regularRegion ..).mp hx t ⟨m, n⟩ h

lemma regularRegion_empty : B.regularRegion ∅ = univ := by ext; rw [mem_regularRegion]; simp

lemma dense_regularRegion (U : Set Band) (h : U.Finite) : Dense (B.regularRegion U) :=
  dense_levelComplement _ _ (h.image _)

lemma splits (r : CutScale) : DisjointDiskCover (B.regularRegion (cuts r)) :=
  levelComplement_disjointDiskCover _ _ ((finite_range _).image _) ((range_nonempty _).image _)

def levelPatches (r : CutScale) : PatchFamily A.withDisk l where
  n := (B.splits r).choose
  label _ := Atlas.start A.base
  place := (B.splits r).choose_spec.choose
  disjoint := (B.splits r).choose_spec.choose_spec.1

lemma levelPatches_region (r : CutScale) :
    (B.levelPatches r).region = B.regularRegion (cuts r) :=
  (B.splits r).choose_spec.choose_spec.2.symm

lemma levelPatches_dense (r : CutScale) : Dense (B.levelPatches r).region :=
  B.levelPatches_region r ▸ B.dense_regularRegion _ (finite_range _)

lemma levelPatches_connected (r : CutScale) : (B.levelPatches r).Connected := by
  let := pathConnected_disk
  intro
  exact inferInstanceAs (ConnectedSpace Disk.X)

lemma levelPatches_sub {r s : CutScale} (a : r ⟶ s) :
    (B.levelPatches r).region ⊆ (B.levelPatches s).region := by
  rw [levelPatches_region, levelPatches_region]; exact B.regularRegion_mono a.subset

/-- The scale diagram at unit prism. -/
def patchDiagram : CutScale ⥤ ActiveContexts A.withDisk where
  obj r := (B.levelPatches r).patchContexts Topology.Prism.unit
  map a := PatchFamily.factor _ (B.levelPatches_connected _) (B.levelPatches_sub a)
  map_id r := PatchFamily.cancel (B.levelPatches_connected _) (by rw [PatchFamily.factor_inclusion, Category.id_comp])
  map_comp a b := PatchFamily.cancel (B.levelPatches_connected _)
    (by rw [PatchFamily.factor_inclusion, Category.assoc, PatchFamily.factor_inclusion, PatchFamily.factor_inclusion])

def patchInclusion : B.patchDiagram ⟶ (Functor.const _).obj (singleSurface A l) where
  app r := (B.levelPatches r).inclusion Topology.Prism.unit
  naturality _ _ a :=
    (PatchFamily.factor_inclusion _ (B.levelPatches_connected _) (B.levelPatches_sub a)).trans (Category.comp_id _).symm

def diskSurfaceContexts (r : CutScale) : ActiveContexts diskAtlas :=
  ⟨AtlasContexts.list Topology.Prism.unit (fun _ : Fin (B.levelPatches r).n => ())⟩

lemma patchInclusion_base (r : CutScale) (p : Topology.Prism.unit)
    (x : (A.withDisk.productChart l).surface.X) :
    (∃ i, x ∈ range ((atlasContextsEmbeddingFamily (B.patchInclusion.app r) i).base p)) ↔
    ∀ k : r.Pos, B.decomposition.height x ≠ (B.mark (r.height k)).val := by
  change (∃ i, x ∈ range ((B.levelPatches r).place i).f) ↔ _
  rw [← mem_iUnion, ← PatchFamily.region, levelPatches_region, mem_regularRegion]
  exact ⟨fun h k => h _ ⟨k, rfl⟩, by rintro h _ ⟨k, rfl⟩; exact h k⟩

/-- Projection of the merge to the fixed term r. -/
def line (r : CutScale) :
    merge r ⋙ B.patchDiagram ⟶ (Functor.const _).obj (B.patchDiagram.obj r) where
  app s := B.patchDiagram.map (first r s)
  naturality _ _ a :=
    (B.patchDiagram.map_comp ((merge r).map a) _).symm.trans
      ((congrArg B.patchDiagram.map (Subsingleton.elim ..)).trans (Category.comp_id _).symm)

/-- Projection of the merge to the variable argument. -/
def refinementMap (r : CutScale) : merge r ⋙ B.patchDiagram ⟶ B.patchDiagram where
  app s := B.patchDiagram.map (second r s)
  naturality _ _ a :=
    (B.patchDiagram.map_comp ((merge r).map a) _).symm.trans
      ((congrArg B.patchDiagram.map (Subsingleton.elim ..)).trans (B.patchDiagram.map_comp _ _))

lemma patchDiagram_patchInclusion {r s : CutScale} (a : r ⟶ s) :
    B.patchDiagram.map a ≫ B.patchInclusion.app s = B.patchInclusion.app r :=
  PatchFamily.factor_inclusion _ (B.levelPatches_connected _) (B.levelPatches_sub a)

lemma final_square (r s : CutScale) :
    (B.line r).app s ≫ B.patchInclusion.app r =
      (B.refinementMap r).app s ≫ B.patchInclusion.app s :=
  (B.patchDiagram_patchInclusion (first r s)).trans (B.patchDiagram_patchInclusion (second r s)).symm

end HeightCuts
end Holonomy

end

end OAI.Geometry.ExoticSphere
