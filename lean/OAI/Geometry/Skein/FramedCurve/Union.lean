import OAI.Geometry.Skein.FramedCurve.Components
import OAI.Geometry.Skein.FramedCurve.Families

/-!
Disjoint unions and ambient placements preserve ribbon families and isotopies.
-/

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {k m n : ℕ} {M : OpenManifold m} {P : OpenManifold k}
variable {ι : Type*}

lemma local_one {X : Type*} [TopologicalSpace X] [T2Space X] [Finite ι] {s : ι → Set X}
    (c : ∀ i, IsCompact (s i)) (h : Pairwise (Function.onFun Disjoint s)) {i x} (hx : x ∈ s i) :
    s i =ᶠ[𝓝 x] ⋃ j, s j := by
  have a (j) : ∀ᶠ y in 𝓝 x, y ∈ s j → y ∈ s i := by
    by_cases e : i = j
    · subst j; exact Eventually.of_forall fun _ => id
    have n : x ∉ s j := Set.disjoint_left.mp (h e) hx
    exact ((c j).isClosed.isOpen_compl.eventually_mem n).mono fun _ n h => (n h).elim
  filter_upwards [eventually_all.mpr a] with y q
  exact propext ⟨mem_iUnion_of_mem i, fun hy =>
    (mem_iUnion.mp hy).elim fun j h => q j h⟩

lemma TransverseField.iUnion [T2Space M.X] [Finite ι] {s : ι → Set M.X} {v}
    (h : ∀ i, TransverseField M (s i) v) (sep : Pairwise (Function.onFun Disjoint s)) :
    TransverseField M (⋃ i, s i) v := by
  apply TransverseField.glue (isCompact_iUnion fun i => (h i).compact)
  intro x hx
  obtain ⟨i, hx⟩ := mem_iUnion.mp hx
  exact ⟨_, _, h i, local_one (fun i => (h i).compact) sep hx, EventuallyEq.rfl⟩

lemma RibbonFamily.iUnion [T2Space P.X] [T2Space M.X] [Finite ι] {s : Set P.X}
    {U : ι → P.X → Set M.X} {v}
    (h : ∀ i, RibbonFamily P M s (U i) v)
    (sep : ∀ p ∈ s, Pairwise (Function.onFun Disjoint (fun i => U i p))) :
    RibbonFamily P M s (fun p => ⋃ i, U i p) v := by
  have d : Pairwise (Function.onFun Disjoint (fun i => total s (U i))) :=
    fun _ _ e => Set.disjoint_left.mpr fun _ hy hz =>
      Set.disjoint_left.mp (sep _ hy.1 e) hy.2 hz.2
  have q : total s (fun p => ⋃ i, U i p) = ⋃ i, total s (U i) := by
    ext; simp only [total, mem_ofPred_eq, mem_iUnion, exists_and_left]
  apply RibbonFamily.glue
  · rw [q]; exact isCompact_iUnion fun i => (h i).compact
  · rw [q]
    intro x hx
    obtain ⟨i, hx⟩ := mem_iUnion.mp hx
    exact ⟨_, _, _, h i, EventuallyEq.rfl, local_one (fun i => (h i).compact) d hx,
      EventuallyEq.rfl⟩

namespace Ribbon

abbrev PairwiseDisjoint (a : ι → Ribbon M) : Prop :=
  Pairwise (Function.onFun Disjoint (fun i => (a i).s))

section
variable [Finite ι] [T2Space M.X] {a : ι → Ribbon M}

private def sumV (a : ι → Ribbon M) (x : M.X) : ModelSpace M :=
  letI := Fintype.ofFinite ι
  ∑ i, (a i).v x

omit [T2Space M.X] in
private lemma sumV_eq (sep : PairwiseDisjoint a) {i x} (hx : x ∈ (a i).s) :
    sumV a x = (a i).v x := by
  let := Fintype.ofFinite ι
  exact Fintype.sum_eq_single i fun j e =>
    (a j).zero _ (Set.disjoint_left.mp (sep e.symm) hx)

def many (a : ι → Ribbon M) (sep : PairwiseDisjoint a) : Ribbon M where
  s := ⋃ i, (a i).s
  v := sumV a
  transverseField := TransverseField.iUnion (fun i => (a i).transverseField.congr (fun _ h => (sumV_eq sep h).symm)) sep
  interiorPoint x hx :=
    let ⟨i, hx⟩ := mem_iUnion.mp hx
    ((a i).interiorPoint x hx).congr (local_one (fun i => (a i).compact) sep hx)
  zero x hx :=
    letI := Fintype.ofFinite ι
    Finset.sum_eq_zero fun i _ => (a i).zero x (fun h => hx (mem_iUnion_of_mem i h))

lemma many_s (sep : PairwiseDisjoint a) : (many a sep).s = ⋃ i, (a i).s := rfl

lemma many_v (sep : PairwiseDisjoint a) {i x} (hx : x ∈ (a i).s) :
    (many a sep).v x = (a i).v x := sumV_eq sep hx

lemma smoothFamily_many [T2Space P.X] {s : Set P.X} {a : ι → P.X → Ribbon M}
    (h : ∀ i, SmoothFamily P s (a i)) (sep : ∀ p ∈ s, PairwiseDisjoint (fun i => a i p)) :
    ∃ b, SmoothFamily P s b ∧ ∀ p (hp : p ∈ s), b p = many _ (sep p hp) := by
  have f : RibbonFamily P M s (fun p => ⋃ i, (a i p).s) (fun z => sumV (fun i => a i z.1) z.2) :=
    RibbonFamily.iUnion (fun i => RibbonFamily.congr (h i) (fun _ _ => rfl)
      (fun _ hz => (sumV_eq (sep _ hz.1) hz.2).symm)) sep
  obtain ⟨b, h, e⟩ := f.exists_smoothFamily
  exact ⟨b, h, fun p hp => Ribbon.ext (e p hp).1
    (fun _ hx => (e p hp).2 _ ((e p hp).1 ▸ hx))⟩

end

variable [T2Space M.X] {a b : Ribbon M}

omit [T2Space M.X] in
lemma sep_bool (d : Disjoint a.s b.s) : PairwiseDisjoint (fun i : Bool => if i then b else a) := by
  rintro (_|_) (_|_) h
  · exact (h rfl).elim
  · exact d
  · exact d.symm
  · exact (h rfl).elim

private lemma bool_s (d : Disjoint a.s b.s) :
    (many _ (sep_bool d)).s = a.s ∪ b.s := by
  rw [many_s]
  ext; simp

def union (a b : Ribbon M) (d : Disjoint a.s b.s) : Ribbon M where
  s := a.s ∪ b.s
  v := (many _ (sep_bool d)).v
  transverseField := by rw [← bool_s d]; exact Ribbon.transverseField _
  interiorPoint := by rw [← bool_s d]; exact Ribbon.interiorPoint _
  zero := by rw [← bool_s d]; exact Ribbon.zero _

lemma union_eq (d : Disjoint a.s b.s) : a.union b d = many _ (sep_bool d) :=
  Ribbon.ext (bool_s d).symm (fun _ _ => rfl)

lemma union_s (d : Disjoint a.s b.s) : (a.union b d).s = a.s ∪ b.s := rfl

lemma union_left (d : Disjoint a.s b.s) {x} (h : x ∈ a.s) :
    (a.union b d).v x = a.v x := many_v (sep_bool d) (i := false) h

lemma union_right (d : Disjoint a.s b.s) {x} (h : x ∈ b.s) :
    (a.union b d).v x = b.v x := many_v (sep_bool d) (i := true) h

lemma smoothFamily_union [T2Space P.X] {s : Set P.X} {a b : P.X → Ribbon M}
    (h : SmoothFamily P s a) (k : SmoothFamily P s b)
    (d : ∀ p ∈ s, Disjoint (a p).s (b p).s) :
    ∃ c, SmoothFamily P s c ∧ ∀ p (hp : p ∈ s), c p = (a p).union (b p) (d p hp) := by
  have g (i : Bool) : SmoothFamily P s (fun p => if i then b p else a p) := by
    cases i; exact h; exact k
  obtain ⟨c, f, e⟩ := smoothFamily_many g (fun p hp => sep_bool (d p hp))
  exact ⟨c, f, fun p hp => (e p hp).trans (union_eq _).symm⟩

end Ribbon

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve.Ribbon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing
open Set Function Filter _root_.Topology FramedFamily FramedCurve

variable {m n : ℕ} {M : OpenManifold m} {N : OpenManifold n}
  {G H : Ribbon M → Prop} {a b : Ribbon M}

lemma IsotopicIn.image [T2Space N.X] (h : IsotopicIn G a b) {K : Ribbon N → Prop} {f}
    (i : ∀ c, G c → ∀ x ∈ c.s, ImmersionAt M N f x) (j : ∀ c, G c → InjOn f c.s)
    (k : ∀ (c : Ribbon M) gc, K (c.map f (i c gc) (j c gc))) :
    IsotopicIn K (a.map f (i a h.start) (j a h.start)) (b.map f (i b h.stop) (j b h.stop)) := by
  obtain ⟨u, rfl, rfl, r, g⟩ := h
  obtain ⟨w, t, e⟩ := r.map (f := f ∘ Prod.snd)
    (fun _ hp _ hx => smoothAt_snd.comp_smoothMap (i _ (g _ hp) _ hx).smoothAt)
    (fun _ hp => i _ (g _ hp)) (fun _ hp => j _ (g _ hp))
  refine ⟨w, e _ seg_zero, e _ seg_one, t, ?_⟩
  intro p hp; rw [e p hp]; exact k _ (g _ hp)

section
variable [T2Space M.X]

lemma union_swap (d : Disjoint a.s b.s) : a.union b d = b.union a d.symm := by
  apply Ribbon.ext
  · exact Set.union_comm ..
  · rintro x (hx | hx)
    · exact (union_left d hx).trans (union_right d.symm hx).symm
    · exact (union_right d hx).trans (union_left d.symm hx).symm

lemma IsotopicIn.fan (h : IsotopicIn G a b) (c : Ribbon M)
    (d : ∀ x, G x → Disjoint c.s x.s)
    (k : ∀ x gx, H (c.union x (d x gx))) :
    IsotopicIn H (c.union a (d a h.start)) (c.union b (d b h.stop)) := by
  obtain ⟨u, rfl, rfl, r, g⟩ := h
  obtain ⟨w, t, e⟩ :=
    smoothFamily_union (smoothFamily_const compact_seg c) r (fun _ hp => d _ (g _ hp))
  refine ⟨w, e _ seg_zero, e _ seg_one, t, ?_⟩
  intro p hp; rw [e p hp]; exact k _ (g _ hp)

lemma IsotopicIn.tailUnion (h : IsotopicIn G a b) (c : Ribbon M)
    (d : ∀ x, G x → Disjoint x.s c.s)
    (k : ∀ (x : Ribbon M) gx, H (x.union c (d x gx))) :
    IsotopicIn H (a.union c (d a h.start)) (b.union c (d b h.stop)) := by
  rw [union_swap, union_swap (a := b)]
  refine h.fan c (fun _ gx => (d _ gx).symm) ?_
  intro x gx; rw [union_swap]; exact k x gx

end

def penGraph (a : Ribbon M) : Set (M.X × ModelSpace M) :=
  {z | z.1 ∈ a.s ∧ z.2 = a.v z.1}

def Subribbon (a b : Ribbon M) : Prop := a.s ⊆ b.s ∧ EqOn a.v b.v a.s

lemma piece_iff : Subribbon a b ↔ a.penGraph ⊆ b.penGraph := by
  constructor
  · exact fun ⟨ss, e⟩ _ ⟨m, r⟩ => ⟨ss m, r.trans (e m)⟩
  · intro h
    have k : ∀ x ∈ a.s, (x, a.v x) ∈ b.penGraph := fun x m => h ⟨m, rfl⟩
    exact ⟨fun _ m => (k _ m).1, fun _ m => (k _ m).2⟩

lemma Subribbon.antisymm (h : Subribbon a b) (k : Subribbon b a) : a = b :=
  ext (h.1.antisymm k.1) h.2

lemma graph_inj : Injective (penGraph (M := M)) :=
  fun _ _ e => (piece_iff.mpr e.subset).antisymm (piece_iff.mpr e.symm.subset)

lemma graph_empty : (empty M).penGraph = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun _ h => h.1

section
variable [T2Space N.X] {f : M.X → N.X}

lemma graph_map {i j} :
    (a.map f i j).penGraph =
      (fun z => (f z.1, derivAt M N f z.1 z.2)) '' a.penGraph := by
  ext ⟨y, v⟩
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, e⟩
    change v = (a.map f i j).v (f x) at e; subst v
    exact ⟨(x, a.v x), ⟨hx, rfl⟩, Prod.ext rfl (map_v (i := i) (j := j) hx).symm⟩
  · rintro ⟨⟨x, w⟩, ⟨hx, e⟩, q⟩
    change w = a.v x at e; subst w
    rw [← q]
    exact ⟨⟨x, hx, rfl⟩, (map_v (i := i) (j := j) hx).symm⟩

end

variable [T2Space M.X]

lemma union_piece_left {d} : Subribbon a (a.union b d) :=
  ⟨fun _ => Or.inl, fun _ hx => (union_left d hx).symm⟩

lemma union_piece_right {d} : Subribbon b (a.union b d) :=
  ⟨fun _ => Or.inr, fun _ hx => (union_right d hx).symm⟩

lemma graph_union {d} : (a.union b d).penGraph = a.penGraph ∪ b.penGraph := by
  refine subset_antisymm ?_ <| union_subset (piece_iff.mp union_piece_left) (piece_iff.mp union_piece_right)
  rintro z ⟨m, e⟩
  cases m with
  | inl m => exact Or.inl ⟨m,e.trans (union_left d m)⟩
  | inr m => exact Or.inr ⟨m,e.trans (union_right d m)⟩

lemma graph_many {ι : Type*} [Finite ι] {f : ι → Ribbon M} {sep} :
    (many f sep).penGraph = ⋃ i, (f i).penGraph := by
  ext z; rw [mem_iUnion]
  constructor
  · rintro ⟨m, e⟩
    obtain ⟨i, mi⟩ := mem_iUnion.mp m
    exact ⟨i, mi, e.trans (many_v sep mi)⟩
  · rintro ⟨i, m, e⟩
    exact ⟨mem_iUnion.mpr ⟨i, m⟩, e.trans (many_v sep m).symm⟩

lemma union_empty_right {d} : a.union (empty M) d = a :=
  graph_inj (by rw [graph_union, graph_empty, Set.union_empty])

lemma union_empty_left {d} : (empty M).union a d = a := by rw [union_swap, union_empty_right]

end

end OAI.Geometry.Skein.FramedCurve.Ribbon

namespace OAI.Geometry.Skein.FramedCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily

variable {m : ℕ} {M N P : Manifold.Collars.OrientedManifold m}

lemma placeHere (f : Manifold.Collars.OrientedEmbedding M N) (x) :
    LocalDiffeoAt M.toOpenManifold N.toOpenManifold f.f x :=
  f.preservesOrientation.regular x

namespace Ribbon

variable {a b : Ribbon M.toOpenManifold}

def place (a : Ribbon M.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding M N) :
    Ribbon N.toOpenManifold :=
  a.map f.f (fun x _ => (placeHere f x).immersionAt) f.inj.injOn

lemma place_s (a : Ribbon M.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding M N) :
    (a.place f).s = f.f '' a.s := rfl

lemma place_v (f : Manifold.Collars.OrientedEmbedding M N) {x} (hx : x ∈ a.s) :
    (a.place f).v (f.f x) = derivAt M.toOpenManifold N.toOpenManifold f.f x (a.v x) := map_v hx

lemma Isotopic.place (h : Isotopic a b) (f : Manifold.Collars.OrientedEmbedding M N) :
    Isotopic (a.place f) (b.place f) :=
  h.map (fun x => (placeHere f x).immersionAt) f.inj

lemma place_refl (a : Ribbon M.toOpenManifold) :
    a.place (Manifold.Collars.OrientedEmbedding.refl M) = a := by
  apply Ribbon.ext (image_id _)
  rintro _ ⟨x, hx, rfl⟩
  rw [place_v _ hx]
  change derivAt _ _ id x _ = _
  rw [d_id]; rfl

lemma place_then (a : Ribbon M.toOpenManifold) (f : Manifold.Collars.OrientedEmbedding M N)
    (g : Manifold.Collars.OrientedEmbedding N P) :
    a.place (f.comp g) = (a.place f).place g := by
  apply Ribbon.ext (image_comp g.f f.f a.s)
  rintro _ ⟨x, hx, rfl⟩
  rw [place_v _ hx]
  change derivAt _ _ (g.f ∘ f.f) _ _ = ((a.place f).place g).v (g.f (f.f x))
  rw [place_v _ (show f.f x ∈ (a.place f).s from mem_image_of_mem _ hx),
      place_v _ hx, (placeHere g _).smoothAt.d_comp (placeHere f x).smoothAt]
  rfl

lemma disjoint_place (f : Manifold.Collars.OrientedEmbedding M N) (d : Disjoint a.s b.s) :
    Disjoint (a.place f).s (b.place f).s := by
  rw [place_s, place_s]
  exact disjoint_image_of_injective f.inj d

lemma place_union (f : Manifold.Collars.OrientedEmbedding M N) (d : Disjoint a.s b.s) :
    (a.union b d).place f = (a.place f).union (b.place f) (disjoint_place f d) := by
  apply Ribbon.ext (image_union f.f a.s b.s)
  rintro _ ⟨x, hx, rfl⟩
  rw [place_v _ hx]
  rcases hx with hx|hx
  · have h : f.f x ∈ (a.place f).s := mem_image_of_mem _ hx
    rw [union_left _ h, union_left _ hx, place_v _ hx]
  · have h : f.f x ∈ (b.place f).s := mem_image_of_mem _ hx
    rw [union_right _ h, union_right _ hx, place_v _ hx]

lemma place_empty (f : Manifold.Collars.OrientedEmbedding M N) :
    (empty _).place f = empty _ := by
  apply Ribbon.ext (image_empty f.f)
  rw [place_s]; rintro _ ⟨_, h, _⟩; exact h.elim

lemma isotopic_place (a : Ribbon M.toOpenManifold) {f : ℝ → Manifold.Collars.OrientedEmbedding M N}
    (h : ∀ p ∈ seg, ∀ x, SmoothAt (R.prod M.toOpenManifold) N.toOpenManifold
        (fun z => (f z.1).f z.2) (p, x)) :
    Isotopic (a.place (f 0)) (a.place (f 1)) :=
  isotopic_map a (fun p hp x _ => h p hp x)
    (fun p _ x _ => (placeHere (f p) x).immersionAt) (fun p _ => (f p).inj.injOn)

end Ribbon

end

end OAI.Geometry.Skein.FramedCurve

namespace OAI.Geometry.Skein.FramedCurve.Ribbon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function Filter _root_.Topology Manifold.Gluing FramedFamily

variable {n : ℕ} {X Y : Manifold.Collars.OrientedManifold n}

lemma in_aperture {a : Ribbon Y.toOpenManifold} (p : Manifold.Collars.OrientedEmbedding X Y)
    (ha : a.s ⊆ range p.f) :
    ∃ b : Ribbon X.toOpenManifold, b.place p = a := by
  rcases isEmpty_or_nonempty X.X with h|h
  · refine ⟨.empty _, ?_⟩
    rw [place_empty]
    exact ext (eq_empty_iff_forall_notMem.mpr (fun _ hx => isEmptyElim (ha hx).choose)).symm
      (fun _ h => h.elim)
  let g := invFun p.f
  have l : LeftInverse g p.f := leftInverse_invFun p.inj
  have r : LeftInvOn p.f g (range p.f) := by
    rintro _ ⟨x, rfl⟩
    rw [l x]
  have ih {y} (hy : y ∈ a.s) : LocalDiffeoAt Y.toOpenManifold X.toOpenManifold g y := by
    obtain ⟨x, rfl⟩ := ha hy
    exact (placeHere p x).of_left (.of_forall l)
  let b := a.map g (fun _ hy => (ih hy).immersionAt) (r.injOn.mono ha)
  refine ⟨b, (ext ?_ ?_).symm⟩
  · change _ = p.f '' (g '' a.s)
    rw [← image_comp, image_congr (f := p.f ∘ g) (g := id) (fun _ hx => r (ha hx)), image_id]
  · intro y hy
    have q : p.f ∘ g =ᶠ[𝓝 y] id :=
      (p.embedding.isOpen_range.eventually_mem (ha hy)).mono fun _ h => r h
    have h' : g y ∈ b.s := mem_image_of_mem g hy
    conv_rhs => rw [← r (ha hy), place_v _ h', map_v hy]
    have e := (placeHere p (g y)).smoothAt.d_comp (ih hy).smoothAt
    rw [d_congr q, d_id] at e
    exact DFunLike.congr_fun e _

lemma SmoothFamily.map_placement {k : ℕ} {P : OpenManifold k} [T2Space P.X] {s : Set P.X}
    {a : P.X → Ribbon X.toOpenManifold} (h : SmoothFamily P s a) {f : P.X →
        Manifold.Collars.OrientedEmbedding X Y}
    (sf : ∀ t ∈ s, ∀ x, SmoothAt (P.prod X.toOpenManifold) Y.toOpenManifold
      (fun z => (f z.1).f z.2) (t, x)) :
    SmoothFamily P s (fun t => (a t).place (f t)) := by
  obtain ⟨_, h, e⟩ := h.map (fun t ht x _ => sf t ht x)
    (fun t _ x _ => (placeHere (f t) x).immersionAt) (fun t _ => (f t).inj.injOn)
  exact h.congr (fun t ht => e t ht)

lemma isotopic_with (a : Ribbon X.toOpenManifold) (D : Ribbon Y.toOpenManifold)
    {f : ℝ → Manifold.Collars.OrientedEmbedding X Y}
    (sf : ∀ t ∈ seg, ∀ x, SmoothAt (R.prod X.toOpenManifold) Y.toOpenManifold
      (fun z => (f z.1).f z.2) (t, x))
    (d : ∀ t, Disjoint D.s (a.place (f t)).s) :
    Isotopic (D.union _ (d 0)) (D.union _ (d 1)) := by
  obtain ⟨b, h, e⟩ := smoothFamily_union (smoothFamily_const compact_seg D)
    ((smoothFamily_const compact_seg a).map_placement (P := R) (f := f) sf) (fun t _ => d t)
  exact ⟨b, e (0 : ℝ) ⟨le_rfl, zero_le_one⟩, e (1 : ℝ) ⟨zero_le_one, le_rfl⟩, h⟩

end

end OAI.Geometry.Skein.FramedCurve.Ribbon
