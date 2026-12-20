module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Color

/-!
# Positions of symmetric frames

An edge ("position") has an incoming and outgoing mark `a, b`. We allocate
distinct axes of the appropriate colors in the division tower to all these
marks. For each copy index and source color there are countably infinitely
many positions. These are exchangeable in a symmetric frame. Target color is
always M in these frames.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Function Equiv

/-- Position. -/
@[ext] structure Pos where
  copy : ℕ
  src : Color
  n : ℕ
deriving DecidableEq, Inhabited

instance : Countable Pos :=
  Function.Injective.countable (f := fun (x : Pos) => (x.copy, x.src, x.n)) <| by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ e
    simpa using e

namespace Pos

/-- Class of a position for exchangeability. -/
def kind (x : Pos) : ℕ × Color := (x.copy, x.src)

variable {x y : Pos}

lemma kind_eq : x.kind = y.kind ↔ x.copy = y.copy ∧ x.src = y.src := Prod.mk.injEq .. ▸ Iff.rfl

lemma copy_eq (h : x.kind = y.kind) : x.copy = y.copy := congrArg Prod.fst h
lemma src_eq (h : x.kind = y.kind) : x.src = y.src := congrArg Prod.snd h

lemma exists_notMem (p : Finset Pos) (k : ℕ × Color) : ∃ x ∉ p, kind x = k := by
  obtain ⟨i, hi⟩ := Finset.exists_notMem (p.image n)
  exact ⟨⟨k.1,k.2,i⟩, fun h => hi (Finset.mem_image_of_mem _ h), rfl⟩

lemma kind_swap (h : x.kind = y.kind) (z) : (swap x y z).kind = z.kind := by
  rw [swap_apply_def]; split_ifs <;> subst_vars <;> simp [h]

/-- Change of copy index. -/
def recopy (f : ℕ → ℕ) (x : Pos) : Pos :=
  ⟨f x.copy, x.src, x.n⟩

@[simp] lemma copy_recopy (f) (x : Pos) : (recopy f x).copy = f x.copy := rfl
@[simp] lemma src_recopy (f) (x : Pos) : (recopy f x).src = x.src := rfl
@[simp] lemma n_recopy (f) (x : Pos) : (recopy f x).n = x.n := rfl
@[simp] lemma recopy_id : recopy id = id := rfl
lemma recopy_comp (f g) : recopy (g ∘ f) = recopy g ∘ recopy f := rfl

lemma recopy_injective {f : ℕ → ℕ} (h : Injective f) : Injective (recopy f) := by
  intro x y he
  simp only [recopy, mk.injEq] at he
  exact Pos.ext (h he.1) he.2.1 he.2.2

end Pos

/-- A union of whole copies. -/
def cloud (c : Set ℕ) : Set Pos := {x | x.copy ∈ c}

@[simp] lemma mem_cloud {x : Pos} {c : Set ℕ} : x ∈ cloud c ↔ x.copy ∈ c := Iff.rfl

lemma cloud_mono : Monotone cloud := fun _ _ h _ hx => h hx

@[simp] lemma cloud_empty : cloud ∅ = ∅ := rfl
@[simp] lemma cloud_union (a b : Set ℕ) : cloud (a ∪ b) = cloud a ∪ cloud b := rfl

namespace Pos

/-- Either mark of a position. -/
def axis (p : Pos × Bool) : ℕ :=
  (if p.2 then Color.M else p.1.src).axis
    (2 * (Countable.exists_injective_nat (Pos × Bool)).choose p)

lemma axis_injective : Injective axis := by
  intro x y h
  apply (Countable.exists_injective_nat _).choose_spec
  have hh := congrArg (fun n : ℕ => n / 2) h
  dsimp [axis] at hh
  rw [Color.axis_div_two, Color.axis_div_two] at hh
  exact Nat.eq_of_mul_eq_mul_left (by decide) hh

/-- Incoming mark. -/
def a (x : Pos) : ℕ := axis (x,false)

/-- Outgoing mark. -/
def b (x : Pos) : ℕ := axis (x,true)

@[simp] lemma color_a (x : Pos) : color x.a = x.src := by simp [a, axis]
@[simp] lemma color_b (x : Pos) : color x.b = .M := by simp [b, axis]

lemma a_injective : Injective a := fun _ _ h => (Prod.mk.inj (axis_injective h)).1
lemma b_injective : Injective b := fun _ _ h => (Prod.mk.inj (axis_injective h)).1

variable {x y : Pos}

@[simp] lemma a_inj : x.a = y.a ↔ x = y := a_injective.eq_iff
@[simp] lemma b_inj : x.b = y.b ↔ x = y := b_injective.eq_iff

@[simp] lemma a_ne_b (x y : Pos) : x.a ≠ y.b := by
  intro h
  cases (Prod.mk.inj (axis_injective h)).2

@[simp] lemma b_ne_a (x y : Pos) : x.b ≠ y.a := (a_ne_b _ _).symm

end Pos

open Pos

/-- Marker support of a pattern. -/
def marks (p : Finset Pos) : Finset ℕ := p.image a ∪ p.image b

variable {p q : Finset Pos}

@[simp] lemma marks_empty : marks ∅ = ∅ := by simp [marks]
@[simp] lemma marks_insert (x : Pos) (p) :
    marks (insert x p) = insert x.a (insert x.b (marks p)) := by
  simp [marks, Finset.insert_comm]

@[simp] lemma marks_singleton (x : Pos) : marks {x} = {x.a, x.b} := by
  simp [marks]

@[simp] lemma marks_union (p q : Finset Pos) : marks (p ∪ q) = marks p ∪ marks q := by
  unfold marks
  rw [Finset.image_union, Finset.image_union]
  rw [Finset.union_assoc, Finset.union_assoc, Finset.union_left_comm (q.image a)]

lemma marks_mono (h : p ⊆ q) : marks p ⊆ marks q :=
  Finset.union_subset_union (Finset.image_subset_image h) (Finset.image_subset_image h)

lemma mem_marks {i : ℕ} : i ∈ marks p ↔ ∃ x ∈ p, i = x.a ∨ i = x.b := by
  simp only [marks, Finset.mem_union, Finset.mem_image]
  simp [eq_comm, and_or_left, exists_or]

@[simp] lemma a_mem_marks {x : Pos} : x.a ∈ marks p ↔ x ∈ p := by simp [mem_marks]
@[simp] lemma b_mem_marks {x : Pos} : x.b ∈ marks p ↔ x ∈ p := by simp [mem_marks]

lemma disjoint_marks (h : Disjoint p q) : Disjoint (marks p) (marks q) := by
  rw [Finset.disjoint_left]
  intro i hi
  rcases mem_marks.mp hi with ⟨x,hx,rfl|rfl⟩
  · simpa using Finset.disjoint_left.mp h hx
  · simpa using Finset.disjoint_left.mp h hx

/-- Extend a position map to a marker map. -/
def axisMap (f : Pos → Pos) : ℕ → ℕ :=
  Function.extend axis (fun p => axis (f p.1,p.2)) id

variable (f g : Pos → Pos)

lemma axisMap_axis (p) : axisMap f (axis p) = axis (f p.1,p.2) :=
  axis_injective.extend_apply ..

@[simp] lemma axisMap_a (x : Pos) : axisMap f x.a = (f x).a := axisMap_axis ..
@[simp] lemma axisMap_b (x : Pos) : axisMap f x.b = (f x).b := axisMap_axis ..

lemma axisMap_of_notMem {i : ℕ} (hi : i ∉ Set.range axis) : axisMap f i = i :=
  Function.extend_apply' _ _ _ hi

@[simp] lemma axisMap_id : axisMap id = id := by
  ext i
  by_cases hi : i ∈ Set.range axis
  · obtain ⟨x,rfl⟩ := hi
    exact axisMap_axis id x
  exact axisMap_of_notMem id hi

lemma axisMap_comp : axisMap (f ∘ g) = axisMap f ∘ axisMap g := by
  ext i
  by_cases hi : i ∈ Set.range axis
  · obtain ⟨x,rfl⟩ := hi
    rw [comp_apply, axisMap_axis, axisMap_axis, axisMap_axis]
    rfl
  simp only [comp_apply, axisMap_of_notMem _ hi]

lemma marks_image :
    marks (p.image f) = (marks p).image (axisMap f) := by
  unfold marks
  rw [Finset.image_union]
  simp only [Finset.image_image, comp_def, axisMap_a, axisMap_b]

variable {f g}

lemma axisMap_color (hf : ∀ x, (f x).src = x.src) (i) : color (axisMap f i) = color i := by
  by_cases hi : i ∈ Set.range axis
  · obtain ⟨x,rfl⟩ := hi
    rw [axisMap_axis]
    simp [axis, hf]
  rw [axisMap_of_notMem _ hi]

lemma axisMap_color_on (hf : ∀ x ∈ p, (f x).src = x.src) (i) (hi : i ∈ marks p) :
    color (axisMap f i) = color i := by
  rcases mem_marks.mp hi with ⟨x,hx,rfl|rfl⟩ <;> simp [hf x hx]

lemma axisMap_eq_on (h : Set.EqOn f g p) :
    Set.EqOn (axisMap f) (axisMap g) (marks p) := by
  intro i hi
  rcases mem_marks.mp hi with ⟨x,hx,rfl|rfl⟩ <;> simp [h hx]

lemma axisMap_mapsTo (hf : Set.MapsTo f p q) :
    Set.MapsTo (axisMap f) (marks p) (marks q) := by
  intro i hi
  rcases mem_marks.mp hi with ⟨x,hx,rfl|rfl⟩ <;> simpa using hf hx

lemma axisMap_injOn (hf : Set.InjOn f p) : Set.InjOn (axisMap f) (marks p) := by
  intro i hi j hj
  rcases mem_marks.mp hi with ⟨x,hx,rfl|rfl⟩ <;>
    rcases mem_marks.mp hj with ⟨y,hy,rfl|rfl⟩ <;>
    simp [hf.eq_iff hx hy]

/-- An elementary swap for which a symmetry is requested. -/
structure Sw (Ω : Set Pos) (x y : Pos) : Prop where
  left : x ∈ Ω
  right : y ∈ Ω
  kind : x.kind = y.kind

/-- Moving positions within kind. -/
structure Shift (i j : Set Pos) (f : Pos → Pos) : Prop where
  mapsTo : Set.MapsTo f i j
  inj : Set.InjOn f i
  kind : ∀ x ∈ i, (f x).kind = x.kind

variable {i j k : Set Pos} {x y : Pos}

lemma Shift.same (h : i ⊆ j) : Shift i j id :=
  ⟨h, injective_id.injOn, fun _ _ => rfl⟩

lemma Shift.comp (hg : Shift j k g) (hf : Shift i j f) : Shift i k (g ∘ f) :=
  ⟨hg.mapsTo.comp hf.mapsTo, hg.inj.comp hf.inj hf.mapsTo,
    fun _ hx => (hg.kind _ (hf.mapsTo hx)).trans (hf.kind _ hx)⟩

lemma Shift.mono_left (hf : Shift j k f) (h : i ⊆ j) : Shift i k f :=
  hf.comp (Shift.same h)

lemma Shift.mono_right (hf : Shift i j f) (h : j ⊆ k) : Shift i k f :=
  (Shift.same h).comp hf

lemma Sw.mono (h : Sw i x y) (e : i ⊆ j) : Sw j x y :=
  ⟨e h.left, e h.right, h.kind⟩

lemma Sw.shift (h : Sw i x y) : Shift i i (swap x y) := by
  refine ⟨?_, (swap x y).injective.injOn, fun z _ => kind_swap h.kind z⟩
  intro z hz
  rw [swap_apply_def]
  split_ifs
  · exact h.right
  · exact h.left
  · exact hz

lemma Shift.src (hf : Shift i j f) (x : Pos) (hx : x ∈ i) : (f x).src = x.src :=
  src_eq (hf.kind x hx)

lemma Shift.image_sub (hf : Shift p j f) : (↑(p.image f) : Set Pos) ⊆ j := by
  rw [Finset.coe_image]
  exact hf.mapsTo.image_subset

/--
To move a pattern by a shift it suffices to make elementary swaps.

Stated in an induction-friendly form: if property P holds for identity and is closed
under swaps, then it holds on a shift agreeing with the given shift on the finite
pattern. The successive compositions are tracked with shift proofs.
-/
lemma Shift.lift_swaps (hf : Shift p i f) (hp : (↑p : Set Pos) ⊆ i)
    (P : (Pos → Pos) → Prop) (h0 : P id)
    (step : ∀ a x y, Shift i i a → P a → Sw i x y → P (swap x y ∘ a)) :
    ∃ a, Shift i i a ∧ P a ∧ Set.EqOn a f p := by
  induction p using Finset.induction with
  | empty => exact ⟨id, Shift.same Set.Subset.rfl, h0, by simp⟩
  | @insert x p hx ih =>
    have s : (↑p : Set Pos) ⊆ ↑(insert x p) :=
      Finset.coe_subset.mpr (Finset.subset_insert _ _)
    obtain ⟨a,ha,pa,e⟩ := ih (hf.mono_left s) (s.trans hp)
    have hxp := Finset.mem_insert_self x p
    have sw : Sw i (a x) (f x) := ⟨ha.mapsTo (hp hxp), hf.mapsTo hxp,
      (ha.kind x (hp hxp)).trans (hf.kind x hxp).symm⟩
    refine ⟨swap (a x) (f x) ∘ a, sw.shift.comp ha, step a _ _ ha pa sw, ?_⟩
    intro y hy
    rw [comp_apply]
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact swap_apply_left ..
    have nyx : y ≠ x := fun hxy => hx (hxy ▸ h)
    have n₁ : a y ≠ a x := mt (ha.inj (hp hy) (hp hxp)) nyx
    have n₂ : a y ≠ f x := by
      rw [e h]
      exact mt (hf.inj hy hxp) nyx
    rw [swap_apply_def, ite_eq_right n₁, ite_eq_right n₂]
    exact e h

lemma fresh_shift {c : Set ℕ} (hp : (↑p : Set Pos) ⊆ cloud c) (q : Finset Pos) :
    ∃ f, Shift p (cloud c) f ∧ Disjoint (p.image f) q := by
  let n₀ := q.sup Pos.n + 1
  let f (x : Pos) : Pos := ⟨x.copy, x.src, x.n + n₀⟩
  refine ⟨f, ⟨?_, ?_, fun _ _ => rfl⟩, ?_⟩
  · intro x hx
    change x ∈ cloud c
    exact hp hx
  · rintro ⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h
    simpa [f] using h
  rw [Finset.disjoint_left]
  intro x hx h
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  have := Finset.le_sup (f := Pos.n) h
  change y.n + (q.sup Pos.n + 1) ≤ q.sup Pos.n at this
  omega

lemma Shift.glue (hf : Shift p i f) (hg : Shift q i g)
    (d : Disjoint p q) (d' : Disjoint (p.image f) (q.image g)) :
    ∃ a, Shift ↑(p ∪ q) i a ∧ Set.EqOn a f p ∧ Set.EqOn a g q := by
  let a (x : Pos) := if x ∈ p then f x else g x
  have e₁ : Set.EqOn a f p := fun _ h => ite_eq_left h
  have e₂ : Set.EqOn a g q := fun _ h => ite_eq_right (Finset.disjoint_right.mp d h)
  refine ⟨a, ⟨?_, ?_, ?_⟩, e₁, e₂⟩
  · intro x h
    rcases Finset.mem_union.mp h with h|h
    · rw [e₁ h]
      exact hf.mapsTo h
    · rw [e₂ h]
      exact hg.mapsTo h
  · have sep (x y : Pos) (hx : x ∈ p) (hy : y ∈ q) : a x ≠ a y := by
      rw [e₁ hx, e₂ hy]
      intro h
      apply Finset.disjoint_left.mp d' (Finset.mem_image_of_mem f hx)
      rw [h]
      exact Finset.mem_image_of_mem g hy
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · rw [e₁ hx, e₁ hy]; exact hf.inj hx hy
    · exact fun h => ((sep _ _ hx hy) h).elim
    · exact fun h => ((sep _ _ hy hx) h.symm).elim
    · rw [e₂ hx, e₂ hy]; exact hg.inj hx hy
  · intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · rw [e₁ hx]; exact hf.kind _ hx
    · rw [e₂ hx]; exact hg.kind _ hx

end OAI.NumberTheory.BSD.RADCOM.SF
