module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Cloth
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSplit
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Tag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenCut
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09

namespace Weaver
open Sheet Ob Arr Cut Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical Function

variable {W : Coh} [W.Strict] {G : QGroup} {L : Weaver W G}
variable {ι J K : Type} {f : J ↪ ι} {g : K ↪ ι}

theorem Divides.symm (d : Divides f g) : Divides g f where
  disj k j := (d.disj j k).symm
  cover i := (d.cover i).symm

theorem dividesCompl (f : J ↪ ι) :
    Divides f (.subtype (· ∉ Set.range f)) where
  disj j k e := k.2 ⟨j,e⟩
  cover i := or_iff_not_imp_left.mpr fun h => ⟨⟨i,h⟩,rfl⟩

theorem Removes.mem {i} (h : Removes i f) (k) : k ∈ Set.range f ↔ k ≠ i := by
  constructor
  · rintro ⟨j,rfl⟩
    exact h.ne j
  exact h.cover k

theorem removesSubtype (i : ι) : Removes i (.subtype (· ≠ i)) where
  ne j := j.2
  cover k h := ⟨⟨k,h⟩,rfl⟩

/-- One point. -/
def spot (i : ι) : Unit ↪ ι :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim ..⟩

theorem Removes.divides {i} (h : Removes i f) : Divides f (spot i) where
  disj j _ := h.ne j
  cover j := by
    by_cases e : j = i
    · subst j; exact .inr ⟨(),rfl⟩
    exact .inl (h.cover _ e)

/-- Choose fresh colors on a finite index. -/
def palette (ι : Type) [Finite ι] : ι ↪ ℝ :=
  (Encodable.ofCountable ι).encode'.trans (Infinite.natEmbedding _)

@[simp] theorem mem_indices [Finite ι] (i : ι) : i ∈ indices ι := by simp [indices]

theorem indices_univ (ι : Type) [Fintype ι] : indices ι = Finset.univ :=
  Finset.eq_univ_of_forall mem_indices

section Batch
variable {M : Type*} [Monoid M] [Finite J] [Finite K] {X : ι → M}

theorem batch_image (h : Pairwise (Commute on X)) (f : J ↪ ι) :
    batch (X ∘ f) = ((indices J).map f).ten X :=
  (Finset.ten_map_embedding _ _ h (fun _ _ => rfl)).symm

theorem batch_range (h : Pairwise (Commute on X)) (e : Set.range f = Set.range g) :
    batch (X ∘ f) = batch (X ∘ g) := by
  rw [batch_image h, batch_image h]
  apply Finset.ten_congr _ (fun _ _ => rfl)
  ext i
  simpa using congrArg (i ∈ ·) e

theorem batch_region {H : Type} [Finite H] {a : H ↪ ι} (h : Pairwise (Commute on X))
    (e : Set.range a = Set.range f ∪ Set.range g)
    (d : ∀ j k, f j ≠ g k) :
    batch (X ∘ a) = batch (X ∘ f) * batch (X ∘ g) := by
  rw [batch_image h, batch_image h, batch_image h, ← Finset.ten_union]
  · apply Finset.ten_congr _ (fun _ _ => rfl)
    ext i
    simpa using congrArg (i ∈ ·) e
  · refine Finset.disjoint_left.mpr fun _ hj hk => ?_
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hk
    exact d j k hk.symm
  exact fun _ _ _ _ ne => h ne

variable [Finite ι]

theorem batch_reindex (h : Pairwise (Commute on X)) (e : Function.Surjective f) :
    batch X = batch (X ∘ f) := by
  apply batch_range (f := .refl _) h
  rw [Set.range_eq_univ.mpr e, Set.range_eq_univ.mpr (by exact fun i => ⟨i,rfl⟩)]

theorem batch_empty [IsEmpty ι] (X : ι → M) : batch X = 1 := by
  rw [batch, (show indices ι = ∅ from Finset.eq_empty_of_isEmpty _), Finset.ten_empty]

theorem batch_single [Subsingleton ι] (X : ι → M) (i : ι) : batch X = X i := by
  have : indices ι = {i} := by ext; simp [Subsingleton.elim _ i]
  rw [batch, this, Finset.ten_singleton]

theorem batch_split (h : Pairwise (Commute on X)) (d : Divides f g) :
    batch X = batch (X ∘ f) * batch (X ∘ g) := by
  apply batch_region (a := .refl _) h _ d.disj
  ext i
  exact ⟨fun _ => d.cover i, fun _ => ⟨i,rfl⟩⟩

theorem batch_peel (h : Pairwise (Commute on X)) {i} (d : Removes i f) :
    batch X = X i * batch (X ∘ f) := by
  rw [batch_split h d.divides.symm, batch_single _ ()]
  rfl

theorem batch_rest (h : Pairwise (Commute on X)) {i} (d : Removes i f) :
    batch (X ∘ (Function.Embedding.subtype (· ≠ i))) = batch (X ∘ f) := by
  apply batch_range h
  ext k
  rw [(removesSubtype i).mem, d.mem]

theorem batch_two_rest (h : Pairwise (Commute on X)) {i} (d : Removes i f) (j : J) :
    batch (fun k : {k // k ≠ i ∧ k ≠ f j} => X k.val) =
      batch (fun l : {l // l ≠ j} => X (f l.val)) := by
  apply batch_range (f := .subtype _) (g := (Function.Embedding.subtype _).trans f) h
  ext k
  constructor
  · rintro ⟨⟨k,hki,hkj⟩,rfl⟩
    obtain ⟨l,rfl⟩ := d.cover k hki
    exact ⟨⟨l,fun e => hkj (congrArg _ e)⟩,rfl⟩
  · rintro ⟨⟨l,hl⟩,rfl⟩
    exact ⟨⟨f l,d.ne _, f.injective.ne hl⟩,rfl⟩

theorem batch_peel_pair (h : Pairwise (Commute on X)) {i j} (hne : i ≠ j) :
    batch X = X i * X j * batch (fun k : {k // k ≠ i ∧ k ≠ j} => X k.val) := by
  let r := Function.Embedding.subtype (· ≠ i)
  let b : {k // k ≠ i} := ⟨j,hne.symm⟩
  have h' : Pairwise (Commute on X ∘ r) := fun _ _ ne => h (r.injective.ne ne)
  rw [batch_peel h (removesSubtype i), batch_peel h' (removesSubtype b), mul_assoc]
  exact congrArg (fun z => X i * (X j * z)) (batch_two_rest h (removesSubtype i) b).symm

end Batch

namespace Cloth
variable (c : L.Cloth ι)

omit [W.Strict] in
@[simp] theorem color_pull (f : J ↪ ι) : (c.pull f).color = f.trans c.color := rfl
omit [W.Strict] in
@[simp] theorem width_pull (f : J ↪ ι) : (c.pull f).width = c.width ∘ f := rfl
@[simp] theorem slot_pull (f : J ↪ ι) (j) : (c.pull f).slot j = c.slot (f j) := rfl
@[simp] theorem shade_pull (f : J ↪ ι) (j) : (c.pull f).shade j = c.shade (f j) := rfl
omit [W.Strict] in
@[simp] theorem mask_pull (f : J ↪ ι) (j) : (c.pull f).mask j = c.mask (f j) := rfl

/-- Generic fiber at a slot. -/
abbrev fiber (i : ι) : W.G.Ob := W.η.ob (c.slot i).obj
abbrev baseOb [Finite ι] : W.G.Ob := W.η.ob c.obj

@[simp] theorem fiber_pull (f : J ↪ ι) (j) : (c.pull f).fiber j = c.fiber (f j) := rfl

theorem apart {i j} (h : i ≠ j) : (c.slot i).obj.Apart (c.slot j).obj :=
  tag_apart _ _ (c.color.injective.ne h)

theorem aparte {i j} (h : i ≠ j) : (c.fiber i).Apart (c.fiber j) :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) (c.apart h)

theorem pairwise_obj : Pairwise (Commute on fun i => (c.slot i).obj) :=
  fun _ _ h => (c.apart h).commute

theorem pairwise_cut {u : ι → W.G.Cut} (hu : ∀ i, u i ≤ (c.fiber i).full) :
    Pairwise (Commute on u) :=
  fun i j h => (c.aparte h).commute_cut (hu i) (hu j)

variable [Finite J] [Finite K]

theorem apart_pull (h : ∀ j k, f j ≠ g k) :
    (c.pull f).obj.Apart (c.pull g).obj :=
  ten_apart fun j _ => apart_ten fun k _ => c.apart (h j k)

theorem apart_peel {i} (h : Removes i f) : (c.slot i).obj.Apart (c.pull f).obj :=
  apart_ten fun j _ => c.apart (h.ne j).symm

theorem aparte_pull (h : ∀ j k, f j ≠ g k) :
    (c.pull f).baseOb.Apart (c.pull g).baseOb :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) (c.apart_pull h)

theorem aparte_peel {i} (h : Removes i f) :
    (c.fiber i).Apart (c.pull f).baseOb :=
  W.η.apart_ob (W.η.dom_all _) (W.η.dom_all _) (c.apart_peel h)

variable [Finite ι]

theorem colors : c.obj.Colors (Set.range c.color) :=
  colors_ten fun i _ => (colors_tag _ _).mono (Set.singleton_subset_iff.mpr ⟨i,rfl⟩)

theorem obj_reindex (h : Function.Surjective f) : c.obj = (c.pull f).obj :=
  batch_reindex c.pairwise_obj h
theorem obj_split (d : Divides f g) : c.obj = (c.pull f).obj * (c.pull g).obj :=
  batch_split c.pairwise_obj d
theorem obj_peel {i} (d : Removes i f) : c.obj = (c.slot i).obj * (c.pull f).obj :=
  batch_peel c.pairwise_obj d

theorem obj_empty [IsEmpty ι] : c.obj = 1 := batch_empty _
theorem obj_single [Subsingleton ι] (i) : c.obj = (c.slot i).obj := batch_single _ i

theorem obj_rest {i} (d : Removes i f) : (c.erase i).obj = (c.pull f).obj :=
  batch_rest c.pairwise_obj d
theorem obj_two_rest {i} (d : Removes i f) (j : J) :
    (c.erase₂ i (f j)).obj = ((c.pull f).erase j).obj :=
  batch_two_rest c.pairwise_obj d j
theorem obj_peel_pair {i j} (h : i ≠ j) :
    c.obj = (c.slot i).obj * (c.slot j).obj * (c.erase₂ i j).obj :=
  batch_peel_pair c.pairwise_obj h
theorem obj_two_symm (i j) :
    (c.erase₂ i j).obj = (c.erase₂ j i).obj := by
  apply batch_range (f := .subtype _) (g := .subtype _) c.pairwise_obj
  ext k
  simp [and_comm]

theorem base_split (d : Divides f g) :
    c.baseOb = (c.pull f).baseOb * (c.pull g).baseOb := by
  rw [baseOb, c.obj_split d, W.η.ob_mulT]
theorem base_peel {i} (d : Removes i f) :
    c.baseOb = c.fiber i * (c.pull f).baseOb := by
  rw [baseOb, c.obj_peel d, W.η.ob_mulT]
theorem base_peel_pair {i j} (h : i ≠ j) :
    c.baseOb = c.fiber i * c.fiber j * (c.erase₂ i j).baseOb := by
  rw [baseOb, c.obj_peel_pair h, W.η.ob_mulT, W.η.ob_mulT]

theorem base_batch : c.baseOb = batch c.fiber :=
  Finset.map_ten' _ W.η.ob_one (W.η.ob_mulT) _ _

theorem full_batch : c.full = batch (fun i => (c.fiber i).full) := by
  change c.baseOb.full = _
  rw [c.base_batch]
  exact full_ten ..

theorem batch_le {u : ι → W.G.Cut} (hu : ∀ i, u i ≤ (c.fiber i).full) : batch u ≤ c.full := by
  rw [c.full_batch]
  exact Finset.ten_le_ten (fun i _ => hu i)

theorem full_empty [IsEmpty ι] : c.full = 1 := c.full_batch.trans (batch_empty _)
theorem full_single [Subsingleton ι] (i) : c.full = (c.fiber i).full :=
  c.full_batch.trans (batch_single _ i)

theorem full_reindex (h : Function.Surjective f) : c.full = (c.pull f).full := by
  rw [full, c.obj_reindex h]; rfl
theorem full_rest {i} (d : Removes i f) : (c.erase i).full = (c.pull f).full := by
  rw [full, c.obj_rest d]; rfl
theorem full_two_rest {i} (d : Removes i f) (j : J) :
    (c.erase₂ i (f j)).full = ((c.pull f).erase j).full := by
  rw [full, c.obj_two_rest d]; rfl

theorem full_split (d : Divides f g) : c.full = (c.pull f).full * (c.pull g).full := by
  rw [full, c.obj_split d, W.η.ob_mulT, full_mul]; rfl
theorem full_peel {i} (d : Removes i f) :
    c.full = (c.fiber i).full * (c.pull f).full := by
  rw [full, c.obj_peel d, W.η.ob_mulT, full_mul]; rfl

theorem full_peel_pair {i j} (h : i ≠ j) :
    c.full = (c.fiber i).full * (c.fiber j).full * (c.erase₂ i j).full := by
  rw [full, c.obj_peel_pair h, W.η.ob_mulT, W.η.ob_mulT, full_mul, full_mul]; rfl

theorem obj_two_split (d : Divides f g) (i j : J) :
    (c.erase₂ (f i) (f j)).obj = ((c.pull f).erase₂ i j).obj * (c.pull g).obj := by
  apply batch_region (a := .subtype _) (f := (Function.Embedding.subtype _).trans f)
    (g := g) c.pairwise_obj _ (fun j k => d.disj j.val k)
  ext l
  constructor
  · rintro ⟨⟨l,hli,hlj⟩,rfl⟩
    rcases d.cover l with ⟨m,rfl⟩ | h
    · exact .inl ⟨⟨m,ne_of_apply_ne _ hli,ne_of_apply_ne _ hlj⟩,rfl⟩
    exact .inr h
  · rintro (⟨⟨m,hmi,hmj⟩,rfl⟩|⟨k,rfl⟩)
    · exact ⟨⟨f m,f.injective.ne hmi,f.injective.ne hmj⟩,rfl⟩
    · exact ⟨⟨g k,(d.disj i k).symm,(d.disj j k).symm⟩,rfl⟩

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
