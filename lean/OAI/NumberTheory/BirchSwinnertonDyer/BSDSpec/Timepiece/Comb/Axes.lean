module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Block
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Grid

/-!
Axes of a frame; algebra of supported operators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

variable {I J K : Type} {A B : Type*} [Ring A] [Ring B]

namespace Rail

variable (X : Rail A)

lemma high_of_le {m : ℤ} {a : ℝ} (h : a ≤ m * X.scale) : X.high m a = 1 := by
  have := X.high_mul m a (m * X.scale)
  rwa [max_eq_right h, X.high_start, mul_one] at this

lemma high_of_ge {m : ℤ} {a : ℝ} (h : ((m : ℝ) + 1) * X.scale ≤ a) : X.high m a = 0 := by
  have := X.high_mul m a (((m : ℝ) + 1) * X.scale)
  rw [max_eq_left h, X.high_stop, mul_zero] at this
  exact this.symm

lemma commute (m a b) : Commute (X.high m a) (X.high m b) := by
  unfold Commute SemiconjBy
  rw [X.high_mul, X.high_mul, max_comm]

lemma part_eq (m a b) : X.part m a b = X.high m a * (1 - X.high m b) := by
  rw [part, mul_sub, mul_one, X.high_mul]

lemma part_of_le {a b} (h : a ≤ b) (m) : X.part m a b = X.high m a - X.high m b := by
  rw [part, max_eq_right h]

lemma part_of_ge {a b} (h : b ≤ a) (m) : X.part m a b = 0 := by
  rw [part, max_eq_left h, sub_self]

end Rail

namespace Grid

lemma size_pos (G : Grid A) (k) : 0 < G.size k := by
  let := G.infinite
  obtain ⟨i⟩ := (inferInstance : Nonempty G.Axis)
  rw [← G.scale_rail i k]
  exact (G.rail i k).pos

namespace Frame

variable {G : Grid A} (F : G.Frame I)

lemma ext {F F' : G.Frame I} (ha : F.axis = F'.axis) (hk : F.kind = F'.kind) : F = F' := by
  cases F; cases F'; congr

lemma along_refl : F.along (.refl I) = F := rfl

lemma along_trans (e : K ↪ J) (f : J ↪ I) :
    F.along (e.trans f) = (F.along f).along e := rfl

lemma axis_along (e : J ↪ I) (j) : (F.along e).axis j = F.axis (e j) := rfl
lemma kind_along (e : J ↪ I) (j) : (F.along e).kind j = F.kind (e j) := rfl
lemma track_along (e : J ↪ I) (j) : (F.along e).track j = F.track (e j) := rfl

lemma track_mem (i m a) : (F.track i).high m a ∈ G.reg {F.axis i} := G.high_mem ..

lemma part_mem (i m a b) : (F.track i).part m a b ∈ G.reg {F.axis i} :=
  sub_mem (F.track_mem ..) (F.track_mem ..)

lemma track_binary (i) : (F.track i).Binary (G.reg {F.axis i}) := G.binary _ _

/-- Axes used. -/
def axes [Fintype I] : Finset G.Axis := Finset.univ.map F.axis

lemma off_along [Fintype J] {e : J ↪ I} {i} (hi : i ∉ Set.range e) :
    Disjoint (F.along e).axes {F.axis i} := by
  rw [Finset.disjoint_singleton_right]
  intro h
  obtain ⟨j, -, hj⟩ := Finset.mem_map.mp h
  exact hi ⟨j, F.axis.injective hj⟩

lemma disjoint_along [Fintype J] [Fintype K] {e : J ↪ I} {f : K ↪ I}
    (h : Disjoint (Set.range e) (Set.range f)) :
    Disjoint (F.along e).axes (F.along f).axes := by
  rw [Finset.disjoint_left]
  intro i he hf
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨k, -, hk⟩ := Finset.mem_map.mp hf
  exact Set.disjoint_left.mp h ⟨j, rfl⟩ ⟨k, F.axis.injective hk⟩

lemma commute_disjoint [Fintype J] [Fintype K] {e : J ↪ I} {f : K ↪ I}
    (h : Disjoint (Set.range e) (Set.range f)) {x y}
    (hx : (F.along e).Supported x) (hy : (F.along f).Supported y) :
    Commute (onAxes e x) (onAxes f y) :=
  LM.commute_disjoint h (fun _ _ _ _ =>
    G.commute (F.disjoint_along h) _ (hx _ _) _ (hy _ _))

variable [Fintype I]

@[simp] lemma axis_mem (i) : F.axis i ∈ F.axes :=
  Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩

lemma reg_axis_le (i) : G.reg {F.axis i} ≤ G.reg F.axes :=
  G.mono (Finset.singleton_subset_iff.mpr (F.axis_mem i))

lemma along_axes [Fintype J] (e : J ↪ I) : (F.along e).axes ⊆ F.axes := by
  intro j hj
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hj
  exact F.axis_mem _

lemma supported_iff {x} : F.Supported x ↔ x.Entries (G.reg F.axes) := .rfl

@[simp] lemma supported_zero : F.Supported 0 := LM.entries_zero (R := G.reg F.axes)

@[simp] lemma supported_one : F.Supported 1 := LM.entries_one (R := G.reg F.axes)

lemma supported_strip (i a b) : F.Supported (F.strip i a b) :=
  F.supported_iff.mpr (LM.entries_diagonal (fun _ => F.reg_axis_le i (F.part_mem ..)))

variable {F} {x y : LM I A}

lemma Supported.entries (hx : F.Supported x) : x.Entries (G.reg F.axes) := hx

lemma Supported.neg (hx : F.Supported x) : F.Supported (-x) := hx.entries.neg

lemma Supported.add (hx : F.Supported x) (hy : F.Supported y) : F.Supported (x+y) :=
  hx.entries.add hy.entries

lemma Supported.sub (hx : F.Supported x) (hy : F.Supported y) : F.Supported (x-y) :=
  hx.entries.sub hy.entries

lemma Supported.mul (hx : F.Supported x) (hy : F.Supported y) : F.Supported (x*y) :=
  hx.entries.mul hy.entries

lemma Supported.pow (hx : F.Supported x) (n : ℕ) : F.Supported (x^n) :=
  hx.entries.pow n

lemma supported_sum {ι : Type*} {s : Finset ι} {f : ι → LM I A}
    (h : ∀ i ∈ s, F.Supported (f i)) : F.Supported (∑ i ∈ s, f i) :=
  LM.entries_sum (fun i hi => (h i hi).entries)

lemma Supported.onAxes [Fintype J] {e : J ↪ I} {z} (h : (F.along e).Supported z) :
    F.Supported (Comb.onAxes e z) :=
  (h.entries.onAxes e).mono (G.mono (F.along_axes e))

end Frame
end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
