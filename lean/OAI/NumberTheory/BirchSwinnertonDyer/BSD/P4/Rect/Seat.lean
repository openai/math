module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Physical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Halo


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open CategoryTheory Limits
open P3.Stars


/-- Allow the empty plate. -/
inductive Seat
  | blank
  | placed (A : Plate)

namespace Seat

def face : Seat → Finset ℝ
  | blank => ∅
  | placed A => A.face

def slab : Seat → ℝ → Slab
  | blank => fun _ => ⟨0,0⟩
  | placed A => A.slab

instance : Preorder Seat where
  le A B := A.face ⊆ B.face ∧ ∀ i ∈ A.face, A.slab i ≤ B.slab i
  le_refl _ := ⟨le_rfl, fun _ _ => le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, fun i hi => (h.2 i hi).trans (k.2 i (h.1 hi))⟩

variable {a b : Seat} {A B : Plate}

theorem le_def : a ≤ b ↔ a.face ⊆ b.face ∧ ∀ i ∈ a.face, a.slab i ≤ b.slab i := Iff.rfl


@[simp] theorem face_blank : blank.face = ∅ := rfl
@[simp] theorem face_placed : (placed A).face = A.face := rfl
@[simp] theorem slab_placed : (placed A).slab = A.slab := rfl

@[simp] theorem blank_le (a) : blank ≤ a := by simp [le_def]

@[simp] theorem placed_le : placed A ≤ placed B ↔ A ≤ B := Iff.rfl

@[simp] theorem not_blank : ¬ placed A ≤ blank :=
  fun h ↦ Finset.not_nonempty_empty (A.nonempty.mono h.1)

def lay (f : Finset ℝ) (s : ℝ → Slab) : Seat :=
  if n : f.Nonempty then placed ⟨f,n,s⟩ else blank

@[simp] theorem lay_empty (s) : lay ∅ s = blank := by simp [lay]

theorem lay_pos {f : Finset ℝ} (n : f.Nonempty) (s) : lay f s = placed ⟨f,n,s⟩ :=
  dite_eq_left n

@[simp] theorem lay_face (f s) : (lay f s).face = f := by
  rcases f.eq_empty_or_nonempty with rfl|n
  · rw [lay_empty]; rfl
  rw [lay_pos n]; rfl

theorem lay_slab {f : Finset ℝ} {i} (h : i ∈ f) (s) :
    (lay f s).slab i = s i := by rw [lay_pos ⟨_,h⟩]; rfl

theorem lay_le {f g} {s t : ℝ → Slab} (h : f ⊆ g) (k : ∀ i ∈ f, s i ≤ t i) :
    lay f s ≤ lay g t := by
  rw [le_def, lay_face, lay_face]
  exact ⟨h,fun i hi ↦ by rw [lay_slab hi, lay_slab (h hi)]; exact k i hi⟩

end Seat


/-- An insertion. The new slab covers the distinguished slab I. -/
structure Drop (i : ℝ) (I : Slab) (a b : Seat) : Prop where
  fresh : i ∉ a.face
  face : b.face = insert i a.face
  fixed : ∀ j ∈ a.face, b.slab j = a.slab j
  cover : b.slab i ≤ I

namespace Drop
open Seat
variable {i : ℝ} {I : Slab} {a b : Seat} (h : Drop i I a b)
include h

theorem le : a ≤ b :=
  ⟨by rw [h.face]; exact Finset.subset_insert ..,fun j hj ↦ (h.fixed j hj).ge⟩

theorem mem : i ∈ b.face := by rw [h.face]; apply Finset.mem_insert_self

theorem mono {J} (k : I ≤ J) : Drop i J a b :=
  ⟨h.fresh,h.face,h.fixed,h.cover.trans k⟩

omit h

theorem single (i) {J I} (k : J ≤ I) :
    Drop i I blank (.placed (.single i J)) :=
  ⟨by simp,rfl,by simp,k⟩

theorem lay {f g : Finset ℝ} (hi : i ∉ f) (hg : g = insert i f)
    {s : ℝ → Slab} (k : s i ≤ I) :
    Drop i I (lay f s) (lay g s) where
  fresh := by simpa
  face := by simpa
  fixed j hj := by
    subst g
    rw [lay_face] at hj
    rw [lay_slab (Finset.mem_insert_of_mem hj), lay_slab hj]
  cover := by rwa [lay_slab (hg.symm ▸ Finset.mem_insert_self ..)]

end Drop


namespace Backdrop
open Seat

variable {C : Context} {D : Backdrop C} {Y : Primary} {P Q : Pool C}

/-- Seats where activation from blank is available with the chosen pool. -/
structure Aloft (D : Backdrop C) (P : Pool C) (a : Seat) : Prop where
  here : Here C a.face
  free : Free P (D.foot a.face)

/-- Here a removal at i is available (choosing Q). -/
structure Span (D : Backdrop C) (P Q : Pool C) (i : ℝ) (I : Slab) (a : Seat) : Prop
    extends Aloft D P a where
  apart : Free Q P.active
  spare : Free Q (D.foot a.face)
  pos : 0 < D.width i
  long : D.width i < Real.exp I.hi - Real.exp I.lo

theorem Aloft.subset {a b} (h : D.Aloft P b) (e : a.face ⊆ b.face) :
    D.Aloft P a :=
  ⟨(Finset.coe_subset.mpr e).trans h.here,h.free.mono_right (D.foot_mono e)⟩

theorem Aloft.of_le {a b} (h : D.Aloft P b) (e : a ≤ b) :
    D.Aloft P a :=
  h.subset e.1

theorem Span.subset {i I a b} (h : D.Span P Q i I b) (e : a.face ⊆ b.face) :
    D.Span P Q i I a :=
  ⟨h.toAloft.subset e,h.apart,h.spare.mono_right (D.foot_mono e),h.pos,h.long⟩

theorem Span.of_le {i I a b} (h : D.Span P Q i I b) (e : a ≤ b) :
    D.Span P Q i I a :=
  h.subset e.1


variable (D Y P)

def podium (a : Seat) : Set ℝ := C.halo (D.foot a.face) ∪ P.active

variable {D P} in
theorem Aloft.podium {a} (h : D.Aloft P a) : D.podium P a ⊆ C.model.axes :=
  Set.union_subset (C.halo_axes_of (D.foot_axes h.here)) P.active_subset


end Backdrop

/-! ## Singleton face crossings -/

section
open Backdrop Seat


theorem not_leaf_single (i j : ℝ) : ¬ (Aster.single (G := Unit) i).Leaf j :=
  fun h ↦ h.2 (Finset.mem_singleton.mp h.1)

variable {n : ℕ}

theorem thick_single_of {A : Plate} {i : ℝ} (e : A.face = {i}) : Thick n (Aster.single i) A :=
  ⟨e.symm,fun j h ↦ (not_leaf_single i j h).elim⟩

theorem gen_single_of {A : Plate} {i : ℝ} (e : A.face = {i}) : Gen (Aster.single i) A :=
  ⟨e.symm,(fun j h ↦ (not_leaf_single i j h).elim),(fun j h ↦ (not_leaf_single i j h).elim)⟩


theorem thick_single (i I) : Thick n (Aster.single i) (.single i I) :=
  thick_single_of rfl

theorem gen_single (i I) : Gen (Aster.single i) (.single i I) :=
  gen_single_of rfl

end

/-! ## Frozen regime -/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

section
variable {C : Context} {ι κ : Type} {u : ι → ℝ}

namespace Seat

variable (C u) in
structure Frozen (a : ι → Seat) : Prop where
  here (i) : Here C (a i).face
  card : Poly u (fun i ↦ (a i).face.card)
  range : ∃ s : Set Slab, s.Finite ∧ ∀ i j, j ∈ (a i).face → (a i).slab j ∈ s

namespace Frozen

variable {a : ι → Seat}

theorem reindex (h : Frozen C u a) (f : κ → ι) : Frozen C (u ∘ f) (a ∘ f) where
  here _ := h.here _
  card := h.card.comp f
  range := let ⟨_,s,k⟩ := h.range; ⟨_,s,fun _ ↦ k _⟩

theorem mono (h : Frozen C u a) {b} (p : Poly b u) : Frozen C b a :=
  { h with card := h.card.mono p }

theorem const (u : ι → ℝ) {a : Seat} (h : Here C a.face) :
    Frozen C u (fun _ ↦ a) where
  here _ := h
  card := .const ..
  range := ⟨_,a.face.finite_toSet.image a.slab,fun _ _ hj ↦ ⟨_,hj,rfl⟩⟩

theorem blank (C) (u : ι → ℝ) : Frozen C u (fun _ ↦ Seat.blank) :=
  const u (by simp [Here])


theorem lay {f : ι → Finset ℝ} {I : ι → ℝ → Slab}
    (hf : ∀ i, Here C (f i)) (c : Poly u (fun i ↦ (f i).card))
    {s : Set Slab} (sfin : s.Finite) (hs : ∀ i j, j ∈ f i → I i j ∈ s) :
    Frozen C u (fun i ↦ lay (f i) (I i)) where
  here i := by rw [lay_face]; exact hf i
  card := by simpa only [lay_face]
  range := by
    refine ⟨_,sfin,fun i j hj ↦ ?_⟩
    rw [lay_face] at hj
    rw [lay_slab hj]
    exact hs i j hj

theorem sub {b : ι → Seat} (h : Frozen C u a)
    (sub : ∀ i, (b i).face ⊆ (a i).face)
    (eq : ∀ i j, j ∈ (b i).face → (b i).slab j = (a i).slab j) :
    Frozen C u b where
  here i := (Finset.coe_subset.mpr (sub i)).trans (h.here i)
  card := h.card.of_le' fun i ↦ by
    rw [abs_of_nonneg (by positivity), Nat.cast_le]
    exact Finset.card_le_card (sub i)
  range := by
    obtain ⟨_,s,k⟩ := h.range
    exact ⟨_,s,fun i j hj ↦ eq i j hj ▸ k i j (sub i hj)⟩

theorem drop {b : ι → Seat} (h : Frozen C u b) {j : ι → ℝ} {I : ι → Slab}
    (d : ∀ i, Drop (j i) (I i) (a i) (b i)) :
    Frozen C u a :=
  h.sub (fun i ↦ (d i).le.1) (fun i j hj ↦ ((d i).fixed j hj).symm)

end Frozen
end Seat


namespace Plate

variable (C u) in
structure Frozen (A : ι → Plate) : Prop where
  here (i) : Here C (A i).face
  card : Poly u (fun i ↦ (A i).face.card)
  range : ∃ s : Set Slab, s.Finite ∧ ∀ i j, j ∈ (A i).face → (A i).slab j ∈ s

namespace Frozen

variable {A : ι → Plate}

theorem seat (h : Frozen C u A) : Seat.Frozen C u (fun i ↦ .placed (A i)) :=
  ⟨h.here,h.card,h.range⟩

theorem of_seat (h : Seat.Frozen C u (fun i ↦ .placed (A i))) : Frozen C u A :=
  ⟨h.here,h.card,h.range⟩

theorem reindex (h : Frozen C u A) (f : κ → ι) : Frozen C (u ∘ f) (A ∘ f) :=
  of_seat (h.seat.reindex f)

theorem mono (h : Frozen C u A) {b} (p : Poly b u) : Frozen C b A :=
  of_seat (h.seat.mono p)

theorem const (u : ι → ℝ) {A : Plate} (h : Here C A.face) :
    Frozen C u (fun _ ↦ A) :=
  of_seat (.const u h)

theorem sub {B : ι → Plate} (h : Frozen C u A)
    (sub : ∀ i, (B i).face ⊆ (A i).face)
    (eq : ∀ i j, j ∈ (B i).face → (B i).slab j = (A i).slab j) :
    Frozen C u B :=
  of_seat (h.seat.sub sub eq)


theorem slab (h : Frozen C u A) {x : ι → ℝ} (hx : ∀ i, x i ∈ (A i).face) :
    (Set.range (fun i ↦ (A i).slab (x i))).Finite :=
  let ⟨_,hs,k⟩ := h.range
  hs.subset (Set.range_subset_iff.mpr fun i ↦ k i _ (hx i))

theorem single (u : ι → ℝ) {x : ι → ℝ} {I : ι → Slab}
    (hx : ∀ i, x i ∈ C.model.axes) (hf : (Set.range I).Finite) :
    Frozen C u (fun i ↦ .single (x i) (I i)) where
  here i := by simpa [Here, Plate.single] using hx i
  card := by simp only [Plate.single,Finset.card_singleton]; exact .const ..
  range := ⟨_,hf,fun i _ _ ↦ Set.mem_range_self i⟩

end Frozen
end Plate

namespace Backdrop

variable (u) in
structure Frozen (D : ι → Backdrop C) : Prop where
  card : Poly u (fun i ↦ (D i).live.ncard)
  range : ∃ s : Set P2.Pole, s.Finite ∧ ∀ i j, (D i).base j ∈ s
  scale : ∀ i j, (D i).factor j = 1

namespace Frozen
variable {D : ι → Backdrop C}

theorem reindex (h : Frozen u D) (f : κ → ι) : Frozen (u ∘ f) (D ∘ f) where
  card := h.card.comp f
  range := let ⟨_,s,k⟩ := h.range; ⟨_,s,fun _ ↦ k _⟩
  scale _ := h.scale _

theorem mono (h : Frozen u D) {b} (p : Poly b u) : Frozen b D :=
  { h with card := h.card.mono p }


theorem const (u : ι → ℝ) (D : Backdrop C) (s : ∀ j, D.factor j = 1) :
    Frozen u (fun _ ↦ D) where
  card := .const ..
  range := by
    refine ⟨_,(D.box.finite_live.image D.base).insert C.R.ref,fun _ j ↦ ?_⟩
    exact (em (D.base j = C.R.ref)).imp id (fun hj ↦ ⟨_,hj,rfl⟩)
  scale _ := s

theorem nominal (u : ι → ℝ) (C : Context) : Frozen u (fun _ ↦ nominal C) :=
  const u _ (fun _ ↦ rfl)

theorem base (h : Frozen u D) (x : ι → ℝ) :
    (Set.range (fun i ↦ (D i).base (x i))).Finite :=
  let ⟨_,hs,k⟩ := h.range
  hs.subset (Set.range_subset_iff.mpr fun i ↦ k i _)

end Frozen

/-! ## Width condition for activating more axes -/

/-- Width for epic activation on the fresh axes. -/
def PaidFresh (D : Backdrop C) (n : ℕ) (A B : Plate) :=
  ∀ x ∈ B.face, x ∉ A.face →
    (n : ℝ) * max 0 (Real.exp (B.slab x).hi - Real.exp (B.slab x).lo) < D.width x

lemma PaidFresh.weaken {D : Backdrop C} {m n : ℕ} {A B}
    (p : D.PaidFresh n A B) (le : m ≤ n) :
    D.PaidFresh m A B :=
  fun x hx r ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) (le_max_left ..))
    (p x hx r)

end Backdrop
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
