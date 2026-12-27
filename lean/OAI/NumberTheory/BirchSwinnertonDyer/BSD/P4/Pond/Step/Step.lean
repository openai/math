module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RectSector

/-!
# Bounds vocabulary and casework for families of pond steps

* `lo`,`hi`: time advances over one step. Only the two stars matter.
* `Simple`: rectangular sectors only.
* `feeTag`: removal label if applicable.
* `familyInduction`: analyzing families of steps by cases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond.Step
open P3.Stars Slice

section Pointwise

variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {W : M → Window}
variable {a b : Test p}

lemma retained (e : Step p W a b) : a.center ∈ b.face := by
  cases e with
  | arr h => exact h.1 (Test.mem _)
  | cut => exact Test.mem _
  | inv _ h => rw [← h.center]; exact Test.mem _
  | remove _ _ _ h => rw [h.center]; exact Test.mem _

@[simp] def sector : Step p W a b → Set (ι → ℝ)
  | .cut s .. => s
  | .inv s .. => s
  | .arr .. | .remove .. => Set.univ

/-- Rectangular sectors only. -/
def Simple (e : Step p W a b) : Prop :=
  RectSector b.face e.sector

@[simp] lemma simple_arr (h : a ≤ b) : (@Step.arr _ _ _ p W _ _ h).Simple :=
  RectSector.univ



@[simp] lemma simple_remove (m : M) (j r) (h : a.Cover b j r (W m)) :
    (Step.remove m j r h).Simple :=
  RectSector.univ

@[simp] lemma simple_cut (s : Set (ι → ℝ)) (h : IsSector a.face s) :
    (Step.cut (W := W) s h).Simple ↔ RectSector a.face s := Iff.rfl

@[simp] lemma simple_inv (s : Set (ι → ℝ)) (h : a.Clip b s) :
    (Step.inv (W := W) s h).Simple ↔ RectSector a.face s := Iff.rfl

@[simp] def feeTag : Step p W a b → Option M
  | .remove m .. => some m
  | .arr .. | .cut .. | .inv .. => none


/-- Advances in a single step. -/
def advances (_e : Step p W a b) : Set ℝ :=
  if a.center = b.center then {0}
  else Function.support (b.wind a.center)

/-- Least advance (zero for empty set). -/
def lo (e : Step p W a b) : ℝ := sInf e.advances

/-- Greatest advance (zero for empty set). -/
def hi (e : Step p W a b) : ℝ := sSup e.advances

lemma advances_same (e : Step p W a b) (h : a.center = b.center) :
    e.advances = {0} := _root_.ite_eq_left h

lemma advances_move (e : Step p W a b) (h : a.center ≠ b.center) :
    e.advances = Function.support (b.wind a.center) := _root_.ite_eq_right h

lemma lo_same (e : Step p W a b) (h : a.center = b.center) :
    e.lo = 0 := by simp [lo, e.advances_same h]

lemma hi_same (e : Step p W a b) (h : a.center = b.center) :
    e.hi = 0 := by simp [hi, e.advances_same h]



lemma advances_bounded (e : Step p W a b) :
    Bornology.IsBounded e.advances := by
  unfold advances
  split
  · exact Bornology.isBounded_singleton
  · exact (b.wind a.center).compact.isBounded.subset (subset_tsupport _)

lemma mem_Icc (e : Step p W a b) {x : ℝ} (h : x ∈ e.advances) :
    x ∈ Set.Icc e.lo e.hi :=
  ⟨csInf_le e.advances_bounded.bddBelow h, le_csSup e.advances_bounded.bddAbove h⟩

lemma lo_le_hi (e : Step p W a b) : e.lo ≤ e.hi := by
  rcases Set.eq_empty_or_nonempty e.advances with h | ⟨x,hx⟩
  · simp [lo, hi, h]
  · exact (e.mem_Icc hx).1.trans (e.mem_Icc hx).2

lemma le_lo (e : Step p W a b) {x : ℝ} (h : ∀ y ∈ e.advances, x ≤ y)
    (z : e.advances = ∅ → x ≤ 0) : x ≤ e.lo := by
  rcases Set.eq_empty_or_nonempty e.advances with he | he
  · simpa [lo,he] using z he
  · exact le_csInf he h

lemma hi_le (e : Step p W a b) {x : ℝ} (h : ∀ y ∈ e.advances, y ≤ x)
    (z : e.advances = ∅ → 0 ≤ x) : e.hi ≤ x := by
  rcases Set.eq_empty_or_nonempty e.advances with he | he
  · simpa [hi,he] using z he
  · exact csSup_le he h

end Pointwise



inductive Kind
| arr | cut | inv | remove
deriving DecidableEq, Fintype

section

variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop} {W : M → Window}
variable {a b : Test p}

@[simp] def kind : Step p W a b → Kind
  | .arr .. => .arr
  | .cut .. => .cut
  | .inv .. => .inv
  | .remove .. => .remove

private lemma kind_arr' (e : Step p W a b) (h : e.kind = .arr) :
    ∃ k, e = .arr k := by
  cases e <;> cases h; exact ⟨_,rfl⟩

private lemma kind_cut_eq (e : Step p W a b) (h : e.kind = .cut) : a = b := by
  cases e <;> cases h; rfl

private lemma kind_cut' (e : Step p W a a) (h : e.kind = .cut) :
    ∃ s k, e = .cut s k := by
  cases e <;> cases h; exact ⟨_,_,rfl⟩

private lemma kind_inv' (e : Step p W a b) (h : e.kind = .inv) :
    ∃ s k, e = .inv s k := by
  cases e <;> cases h; exact ⟨_,_,rfl⟩

private lemma kind_remove' (e : Step p W a b) (h : e.kind = .remove) :
    ∃ m j r k, e = .remove m j r k := by
  cases e <;> cases h; exact ⟨_,_,_,_,rfl⟩

end


variable {ι I : Type} [DecidableEq ι] {M : I → Type}
variable {p : I → Aster ι Unit → Prop} {W : ∀ i, M i → Window}
variable {a b : ∀ i, Test (p i)}

/-- Cases on a family of steps with constant kind. -/
@[elab_as_elim] lemma familyInduction
    {motive : ∀ a b : ∀ i, Test (p i), (∀ i, Step (p i) (W i) (a i) (b i)) → Prop}
    (e : ∀ i, Step (p i) (W i) (a i) (b i))
    (z : Kind) (hz : ∀ i, (e i).kind = z)
    (arr : ∀ a b (h : ∀ _i : I, _),
      motive a b (fun i => .arr (h i)))
    (cut : ∀ a (s : I → _) (h : ∀ _i : I, _),
      motive a a (fun i => .cut (s i) (h i)))
    (inv : ∀ a b (s : I → _) (h : ∀ _i : I, _),
      motive a b (fun i => .inv (s i) (h i)))
    (remove : ∀ a b (m : ∀ i, M i) (j r : I → ι) (h : ∀ _i : I, _),
      motive a b (fun i => .remove (m i) (j i) (r i) (h i))) :
    motive a b e := by
  cases z with
  | arr =>
    choose k hk using fun i => (e i).kind_arr' (hz i)
    rw [funext hk]
    exact arr ..
  | cut =>
    obtain rfl : a = b := funext fun i => (e i).kind_cut_eq (hz i)
    choose s k hk using fun i => (e i).kind_cut' (hz i)
    rw [funext hk]
    exact cut ..
  | inv =>
    choose s k hk using fun i => (e i).kind_inv' (hz i)
    rw [funext hk]
    exact inv ..
  | remove =>
    choose m j r k hk using fun i => (e i).kind_remove' (hz i)
    rw [funext hk]
    exact remove ..


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond.Step
