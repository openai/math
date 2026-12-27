module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Finish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Atelier

/-!
# Layout of rows, pools of sectors; moving around on tile tuples
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

open Mobile

section
variable {J : Finset ℝ} {s t u : Faces J} {W V U : Coloring}

/-- Tuple function from a finer palette to a coarser. -/
def project (f : V.Push W) (b : ℝ → Tile p V) (i) := (b i).push f

/-- Right action on tuples. -/
def shift (a : ℝ → Tile p W) (w : WeilGroup p) (i) := (a i).shift w

@[simp] lemma project_id (a : ℝ → Tile p W) :
    project (.id W) a = a := rfl

lemma project_two (f : V.Push W) (g : U.Push V) (c : ℝ → Tile p U) :
    project f (project g c) = project (g.trans f) c := rfl

@[simp] lemma shift_one (a : ℝ → Tile p W) :
    shift a 1 = a := funext fun _ => Tile.shift_one _

lemma shift_two (a : ℝ → Tile p W) (w w') :
    shift (shift a w) w' = shift a (w * w') :=
  funext fun _ => (Tile.shift_mul ..).symm

lemma project_shift (f : V.Push W) (b : ℝ → Tile p V) (w) :
    project f (shift b w) = shift (project f b) w :=
  funext fun _ => Tile.shift_push ..

lemma Mobile.Same.project {a b : ℝ → Tile p V} (h : Same s a b) (f : V.Push W) :
    Same s (project f a) (project f b) :=
  h.post (·.push f)

lemma Mobile.Same.shift {a b : ℝ → Tile p V} (h : Same s a b) (w) :
    Same s (shift a w) (shift b w) :=
  h.post (·.shift w)

lemma shift_same {w : WeilGroup p} (k : w ∈ W.kernel p) (a : ℝ → Tile p W) :
    shift a w = a :=
  funext fun _ => (Tile.shift_eq _).mpr k

structure Raid (s : Faces J) (a : ℝ → Tile p W) (t : Faces J) (b : ℝ → Tile p V) : Prop where
  le : s ≤ t
  same : ∃ (f : V.Push W) (w : WeilGroup p), Same s a (shift (project f b) w)

variable {a : ℝ → Tile p W} {b : ℝ → Tile p V} {c : ℝ → Tile p U}

lemma Raid.trans (h : Raid s a t b) (k : Raid t b u c) : Raid s a u c := by
  obtain ⟨f,w,x⟩ := h.same
  obtain ⟨g,v,y⟩ := k.same
  refine ⟨h.le.trans k.le,g.trans f,v*w,x.trans ?_⟩
  rw [← project_two, ← shift_two, ← project_shift f _ v]
  exact ((y.drop h.le).project f).shift w

lemma Raid.id {a' : ℝ → Tile p W} (e : s ≤ t) (k : Same s a a') :
    Raid s a t a' :=
  ⟨e, .id W,1, by simpa⟩

lemma Raid.refl : Raid s a s a := .id le_rfl .refl

lemma Raid.sh (s : Faces J) (a : ℝ → Tile p W) (w) :
    Raid s (shift a w) s a :=
  ⟨le_rfl,.id W,w,.refl⟩

lemma Raid.pr (s : Faces J) (f : V.Push W) (b : ℝ → Tile p V) :
    Raid s (project f b) s b :=
  ⟨le_rfl,f,1,by rw [shift_one]⟩

end

variable {J : Finset ℝ} {s t : Faces J} {i j : ℝ}
variable {W V : Coloring} {a b : ℝ → Tile p W}


abbrev Pool (p : Nat.Primes) (W : Coloring) (s : Faces J) := s.val → Set (Slice p W)

def Tag.single (α : Tag p W s) : Pool p W s := fun i => {α i}

namespace Pool

variable {P Q R : Pool p W s} {α β : Tag p W s}

lemma single_le : α.single ≤ P ↔ ∀ i, α i ∈ P i :=
  forall_congr' (fun _ => singleton_subset_iff)

lemma eq_of_le (h : α.single ≤ β.single) : α = β :=
  have k := single_le.mp h
  funext k

def Live (P : Pool p W s) : Prop := ∀ i, (P i).Nonempty

lemma live_top : Live (⊤ : Pool p W s) := fun _ => univ_nonempty

structure Cut (P Q R : Pool p W s) (i : s.val) : Prop where
  left : Q < P
  right : R < P
  keepL (j : s.val) : j ≠ i → Q j = P j
  keepR (j : s.val) : j ≠ i → R j = P j
  union : Q i ∪ R i = P i
  disj : Disjoint (Q i) (R i)

lemma Cut.cases {i} (h : Cut P Q R i) (e : α.single ≤ P) :
    α.single ≤ Q ∨ α.single ≤ R := by
  have a := single_le.mp e
  have b : α i ∈ Q i ∪ R i := h.union.symm ▸ a i
  rcases b with b|b
  · left; apply single_le.mpr; intro j
    obtain rfl|n := eq_or_ne j i
    · exact b
    rw [h.keepL j n]; exact a j
  · right; apply single_le.mpr; intro j
    obtain rfl|n := eq_or_ne j i
    · exact b
    rw [h.keepR j n]; exact a j

lemma Live.split (h : Live P) :
    (∃ α : Tag p W s, P = α.single) ∨ ∃ Q R i, Live Q ∧ Live R ∧ Cut P Q R i := by
  by_cases b : ∀ i, (P i).Subsingleton
  · choose α a using h
    left
    refine ⟨α,funext fun i => ?_⟩
    exact Subset.antisymm (fun _ k => b i k (a i)) (singleton_subset_iff.mpr (a i))
  obtain ⟨i,n⟩ := not_forall.mp b
  obtain ⟨x,hx,y,hy,e⟩ := not_subsingleton_iff.mp n
  let put (X) : Pool p W s := Function.update P i X
  have live {X : Set _} (k : X.Nonempty) : Live (put X) := by
    intro j
    by_cases g : j = i
    · simpa [g,put]
    · simpa [g,put] using h j
  have lt {X} (k : X ⊂ P i) : put X < P := by
    rw [lt_iff_le_not_ge]
    refine ⟨?_,fun l => k.2 (by simpa [put] using l i)⟩
    intro j
    by_cases g : j=i
    · simpa [g,put] using k.1
    · simp [put,g]
  right
  refine ⟨put {x}, put (P i \ {x}), i, live (singleton_nonempty _), live ⟨y,hy,e.symm⟩, ?_⟩
  exact ⟨lt ⟨singleton_subset_iff.mpr hx,fun l => e.symm (l hy)⟩,
    lt (sdiff_singleton_ssubset.mpr hx), fun _ n => Function.update_of_ne n ..,
    fun _ n => Function.update_of_ne n .., by simp [put,hx], by simp [put]⟩

def region (X : Set (Slice p W)) : Event p :=
  ⟨⋃ x ∈ X, x.set, MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ => x.measurable⟩

lemma region_all : region (p := p) (W := W) univ = ⊤ :=
  top_unique (fun q _ => by simpa [region] using Slice.cover (W := W) q)

lemma region_mono : Monotone (region (p := p) (W := W)) :=
  fun _ _ h => iUnion_mono (fun x => iUnion_subset fun k => subset_iUnion (fun _ => x.set) (h k))

lemma region_union (X Y : Set (Slice p W)) :
    (region X).val ∪ (region Y).val = (region (X ∪ Y)).val := by
  ext; simp [region,or_and_right,exists_or]

lemma region_disj {X Y : Set (Slice p W)} (h : Disjoint X Y) :
    Disjoint (region X).val (region Y).val := by
  refine disjoint_left.mpr ?_
  simp only [region, mem_iUnion]
  rintro _ ⟨x,hx,a⟩ ⟨y,hy,b⟩
  cases Slice.unique a b
  exact disjoint_left.mp h hx hy

def area (P : Pool p W s) (i : ℝ) : Event p :=
  if hi : i ∈ s.val then region (P ⟨i,hi⟩) else ⊤

lemma area_eq (P : Pool p W s) (hi : i ∈ s.val) :
    P.area i = region (P ⟨i,hi⟩) :=
  _root_.dite_eq_left hi

lemma area_top : area (⊤ : Pool p W s) = fun _ => ⊤ := by
  funext i; unfold area
  split
  · exact region_all
  · rfl

end Pool

namespace Tag
abbrev mask (α : Tag p W s) := α.single.area

variable (α : Tag p W s)

lemma mask_val (hi : i ∈ s.val) : (α.mask i).val = (α.label i).set := by
  rw [mask,Pool.area_eq _ hi,label_eq _ hi]
  simp [single,Pool.region]

lemma mask_event (hi : i ∈ s.val) : α.mask i = (α.loc i).event :=
  Subtype.ext ((α.mask_val hi).trans (Slice.tile_sector _).symm)

lemma Covers.mask {α : Tag p W s} (h : α.Covers a) (hi : i ∈ s.val) :
    α.mask i = (a i).event := by
  apply Subtype.ext
  rw [mask_val _ hi,h i hi]
  rfl

end Tag


def blankRow : Runs I p := ⟨∅,fun _ => ⊤⟩

lemma blank_le (P : Runs I p) : blankRow ≤ P :=
  ⟨empty_subset _,fun h => h.elim⟩

structure Layout (J : Finset ℝ) (I : Type) (p : Nat.Primes) where
  axis : ℝ → I
  name : I → ℝ
  section_name (i : ℝ) : i ∈ J → name (axis i) = i

namespace Layout

variable (N : Layout J I p)

lemma inj : InjOn N.axis J :=
  LeftInvOn.injOn (f₁' := N.name) (fun i h => N.section_name i h)

lemma ne (hi : i ∈ s.val) (hj : j ∈ s.val) (n : i ≠ j) :
    N.axis i ≠ N.axis j :=
  mt (N.inj (s.property.1 hi) (s.property.1 hj)) n

lemma name_at (hi : i ∈ s.val) : N.name (N.axis i) = i :=
  N.section_name _ (s.property.1 hi)

abbrev axes (s : Faces J) := s.val.image N.axis

lemma axes_mono (u : s ≤ t) : N.axes s ⊆ N.axes t :=
  Finset.image_subset_image u

lemma here (hi : i ∈ s.val) : N.axis i ∈ N.axes s :=
  Finset.mem_image_of_mem _ hi

/-- Row using a mask. -/
abbrev mask (s : Faces J) (P : ℝ → Event p) : Runs I p :=
  ⟨N.axes s,fun k => P (N.name k)⟩

lemma mask_le (u : s ≤ t) {P Q : ℝ → Event p} (h : ∀ i ∈ s.val, Q i ≤ P i) :
    N.mask s P ≤ N.mask t Q := by
  refine ⟨N.axes_mono u,fun {k} hk => ?_⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  change Q _ ≤ P _
  rw [N.name_at hi]
  exact h i hi

lemma mask_at (P : ℝ → Event p) (hi : i ∈ s.val) :
    (N.mask s P).d (N.axis i) = P i :=
  congrArg P (N.name_at hi)

abbrev full (s : Faces J) := N.mask s (fun _ => ⊤)

abbrev atRow (s : Faces J) (a : ℝ → Tile p W) := N.mask s (fun i => (a i).event)

lemma full_mono (u : s ≤ t) : N.full s ≤ N.full t :=
  N.mask_le u (fun _ _ => le_rfl)

lemma full_mask (s P) : N.full s ≤ N.mask s P :=
  N.mask_le le_rfl (fun _ _ => le_top)

lemma full_at (s) (a : ℝ → Tile p W) : N.full s ≤ N.atRow s a :=
  N.full_mask ..

lemma event_at (hi : i ∈ s.val) :
    (N.atRow s a).d (N.axis i) = (a i).event :=
  N.mask_at _ hi

lemma same (u : s ≤ t) (h : Same s a b) : N.atRow s a ≤ N.atRow t b :=
  N.mask_le u (fun i hi => (congrArg Tile.event (h i hi)).ge)

abbrev shardRow (α : Tag p W s) := N.mask s α.mask

lemma raid {b : ℝ → Tile p V} (h : Raid s a t b) : N.atRow s a ≤ N.atRow t b := by
  obtain ⟨f,w,x⟩ := h.same
  refine N.mask_le h.le (fun i hi => ?_)
  rw [x i hi]
  change (b i).sector ⊆ (((b i).push f).shift w).sector
  rw [Tile.shift_sector]
  exact (b i).push_sector f


end Layout
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
