module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Multi

/-!
# Slicing on a subset of axes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory


variable {J K A : Type*}

/-- Overwrite a subset of coordinates. -/
def puts (e : I ↪ J) (s : J → A) (x : I → A) : J → A :=
  Function.extend e x s

section
variable (e : I ↪ J) (s : J → A) (x : I → A)

@[simp] theorem puts_apply (i) : puts e s x (e i) = x i :=
  e.injective.extend_apply ..

@[simp] theorem puts_out {j} (h : j ∉ Set.range e) : puts e s x j = s j :=
  Function.extend_apply' _ _ _ h

@[simp] theorem puts_rfl : puts e s (s ∘ e) = s := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h; simp
  · simp [h]

@[simp] theorem puts_puts (y : I → A) : puts e (puts e s x) y = puts e s y := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h; simp
  · simp [h]

theorem puts_trans (f : J ↪ K) (t : K → A) :
    puts (e.trans f) (puts f t s) x = puts f t (puts e s x) := by
  funext k
  by_cases h : k ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    by_cases u : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := u
      rw [puts_apply,puts_apply]
      exact puts_apply _ _ _ i
    · have v : f j ∉ Set.range (e.trans f) := by
        rintro ⟨i,w⟩; exact u ⟨i,f.injective w⟩
      rw [puts_out _ _ _ v, puts_apply, puts_apply, puts_out _ _ _ u]
  · have v : k ∉ Set.range (e.trans f) := by
      rintro ⟨i,rfl⟩; exact h ⟨_,rfl⟩
    rw [puts_out _ _ _ v, puts_out _ _ _ h, puts_out _ _ _ h]

@[simp] theorem puts_put (i : I) (a : A) :
    puts e s (put i x a) = put (e i) (puts e s x) a := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨k,rfl⟩ := h
    by_cases u : k = i
    · simp [u]
    · simp [u,e.injective.ne u]
  · have v : j ≠ e i := by rintro rfl; exact h ⟨_,rfl⟩
    simp [h,v]

variable [Preorder A]

theorem puts_le {s t : J → A} {x y : I → A} (h : s ≤ t) (k : x ≤ y) :
    puts e s x ≤ puts e t y := by
  intro j
  by_cases u : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := u; simpa using k i
  · simpa [u] using h j

theorem puts_mono : Monotone (puts e s) := fun _ _ => puts_le e le_rfl

end

/-- Precomposition congruence. -/
theorem comp_net_eq {X Y : Type*} [Preorder X] [Preorder Y] (V : Net Y C)
    {f g : X → Y} {hf : Monotone f} {hg : Monotone g}
    (h : ∀ i, f i = g i) : hf.functor ⋙ V = hg.functor ⋙ V := by
  obtain rfl := funext h; rfl

section
variable [Preorder A] (V : Net (J → A) C) (e : I ↪ J) (s : J → A)

/-- Slice on a subset, holding other coordinates fixed. -/
@[instance_reducible]
def slice : Net (I → A) C :=
  (puts_mono e s).functor ⋙ V

theorem slice_line (i : I) (x : I → A) :
    line (slice V e s) i x = line V (e i) (puts e s x) :=
  comp_net_eq V (hf := (puts_mono e s).comp (put_mono i x))
    (hg := put_mono ..) (puts_put e s x i)

theorem slice_slice (W : Net (K → A) C) (f : J ↪ K) (t : K → A) :
    slice (slice W f t) e s = slice W (e.trans f) (puts f t s) :=
  comp_net_eq W (hf := (puts_mono f t).comp (puts_mono e s))
    (hg := puts_mono ..) (fun _ => (puts_trans ..).symm)

end

variable [Preadditive C]
variable {P W : Type*}
  [AddCommGroup P] [Lattice P] [AddCommGroup W] [Lattice W] [Mass P W]
  {o : J → W}

theorem BoxLaw.slice {V : Net (J → P) C} (h : BoxLaw o V) (e : I ↪ J) (s) :
    BoxLaw (o ∘ e) (slice V e s) := by
  intro i x
  rw [slice_line]
  exact h _ _

theorem ArcLaw.slice {V : Net (J → Arc P) C} (h : ArcLaw o V) (e : I ↪ J) (s) :
    ArcLaw (o ∘ e) (slice V e s) := by
  intro i x
  rw [slice_line]
  exact h _ _

omit [Preadditive C] in
theorem CalLaw.slice {V : Net (J → Arc P) C} {z : ∀ i, Zoom P (o i)}
    (h : CalLaw z V) (e : I ↪ J) (s) :
    CalLaw (fun i => z (e i)) (slice V e s) := by
  intro i x
  rw [slice_line]
  exact h _ _

/-- Indicate two distinct axes. -/
def duoAxes {i j : I} (h : i ≠ j) : Bool ↪ I :=
  ⟨fun b => if b then j else i, by rintro (_|_) (_|_) <;> simp [h,h.symm]⟩

@[simp] theorem duoAxes_false {i j : I} (h : i ≠ j) : duoAxes h false = i := rfl
@[simp] theorem duoAxes_true {i j : I} (h : i ≠ j) : duoAxes h true = j := rfl

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
