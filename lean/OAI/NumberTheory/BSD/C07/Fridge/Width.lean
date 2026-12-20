module

import Mathlib.Data.Rat.Star
public import OAI.NumberTheory.BSD.C04.Herm.SliceGood

/-!
# Slices in finite fridges

Ambient axes: persistent axes `ι` and trial axes from `I`. Each vertex
of the fridge (root/one/pair) uses a slice with some of the trials
frozen at prescribed positive widths, other and persistent axes active.
A `Step` thaws a trial: widths match if the active widths are padded by
that trial's freezing width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C07

variable {α ι κ τ : Type}

/-- A vertex with `κ` active axes. -/
structure Vertex (ι : Type) (I : Finset α) (κ : Type) where
  e : κ ↪ ι ⊕ I
  active (i : ι) : Sum.inl i ∈ Set.range e

namespace Vertex

variable {I : Finset α} (v : Vertex ι I κ)

open scoped Classical in
/-- Frozen trials (the complement of the active axes). -/
def frozen : Finset α :=
  I.filter (fun i => ∀ h : i ∈ I, Sum.inr ⟨i, h⟩ ∉ Set.range v.e)

open scoped Classical in
lemma sub : v.frozen ⊆ I := Finset.filter_subset _ _

lemma mem {i} (h : i ∈ I) :
    i ∈ v.frozen ↔ Sum.inr ⟨i, h⟩ ∉ Set.range v.e := by simp [frozen, h]

def embed (i : v.frozen) : ι ⊕ I := .inr ⟨i, v.sub i.property⟩

def frozenEquiv : v.frozen ≃ {x // x ∉ Set.range v.e} :=
  Equiv.ofBijective
    (fun i => ⟨v.embed i, (v.mem (v.sub i.property)).mp i.property⟩) <| by
      constructor
      · intro i j h
        exact Subtype.ext (congrArg (Subtype.val (p := fun i => i ∈ I))
          (Sum.inr.inj (congrArg (fun x => x.val) h)))
      · rintro ⟨x, hx⟩
        cases x with
        | inl i => exact (hx (v.active i)).elim
        | inr i => exact ⟨⟨i, (v.mem i.property).mpr hx⟩, rfl⟩

def fill (a : α → ℚ) : ι ⊕ I → ℚ
| .inl _ => 1
| .inr i => a i.val

/-- Slice at the vertex. -/
def slice (a : α → ℚ) : Herm.Slice κ (ι ⊕ I) ℚ :=
  .padDiag v.e (fill a)

lemma good [Finite ι] [Finite κ] {a : α → ℚ} (h : ∀ i, 0 < a i) :
    (v.slice a).Good (∏ i ∈ v.frozen, a i) := by
  classical
  let := Fintype.ofFinite ι
  have hh : ∀ x : ι ⊕ I, 0 < fill a x := by
    rintro (_ | i)
    · exact one_pos
    · exact h i.val
  have := Herm.Slice.good_padDiag v.e (fill a) (fun x _ => hh x)
  rw [← v.frozenEquiv.prod_comp] at this
  rw [← Finset.prod_attach, Finset.attach_eq_univ]
  exact this

/-- Thaw trial `i` to new axis `j`; the other axes are mapped by `f`. -/
structure Step (u : Vertex ι I κ) (w : Vertex ι I τ)
    (i : α) (f : κ ↪ τ) (j : τ) : Prop where
  mem : i ∈ I
  new : w.e j = Sum.inr ⟨i, mem⟩
  same (k) : w.e (f k) = u.e k
  extra (l) : l ∉ Set.range f ↔ l = j

namespace Step
variable {u : Vertex ι I κ} {w : Vertex ι I τ} {i : α} {f : κ ↪ τ} {j : τ}
variable (h : Step u w i f j)
include h

lemma trans : f.trans w.e = u.e := by ext k; exact h.same k

lemma range (x) : x ∈ Set.range w.e ↔ x = Sum.inr ⟨i, h.mem⟩ ∨ x ∈ Set.range u.e := by
  constructor
  · rintro ⟨l, rfl⟩
    by_cases hl : l ∈ Set.range f
    · obtain ⟨k, rfl⟩ := hl
      exact Or.inr ⟨k, (h.same k).symm⟩
    · rw [(h.extra l).mp hl]
      exact Or.inl h.new
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨_, h.new⟩
    · exact ⟨_, h.same k⟩

lemma frozen : i ∈ u.frozen := by
  rw [u.mem h.mem]
  rintro ⟨k, hk⟩
  exact (h.extra j).mpr rfl ⟨k, w.e.injective (by rw [h.same, hk, h.new])⟩

lemma erase [DecidableEq α] : u.frozen.erase i = w.frozen := by
  ext t
  rw [Finset.mem_erase]
  by_cases ht : t ∈ I
  · rw [u.mem ht, w.mem ht, h.range]
    simp
  · simp [show t ∉ u.frozen from fun h => ht (u.sub h),
      show t ∉ w.frozen from fun h => ht (w.sub h)]

lemma mul_prod {M : Type*} [CommMonoid M] (a : α → M) :
    a i * ∏ k ∈ w.frozen, a k = ∏ k ∈ u.frozen, a k := by
  classical
  rw [← h.erase]
  exact Finset.mul_prod_erase _ _ h.frozen

lemma thaw (a : α → ℚ) (A : Herm κ ℚ) :
    (w.slice a).w (A.padDiag f (fun _ => a i)) = (u.slice a).w A := by
  rw [slice, slice, Herm.Slice.padDiag_w, Herm.Slice.padDiag_w, ← h.trans]
  apply Herm.padDiag_padDiag _ _ _ _ (fun _ _ => rfl)
  intro l hl
  rw [(h.extra l).mp hl, h.new]
  rfl

lemma thaw_diag {a : α → ℚ} {b : κ → ℚ} {b' : τ → ℚ}
    (hb : ∀ k, b' (f k) = b k) (hj : b' j = a i) :
    (w.slice a).w (.diag b') = (u.slice a).w (.diag b) := by
  rw [← h.thaw,
      Herm.padDiag_diag _ _ _ hb (fun l hl => by rw [(h.extra l).mp hl]; exact hj)]

end Step

variable (ι)

def root (I : Finset α) : Vertex ι I ι :=
  ⟨.inl, fun i => ⟨i, rfl⟩⟩

lemma frozen_root (I : Finset α) : (root ι I).frozen = I := by
  refine Finset.Subset.antisymm (sub _) (fun i hi => (mem _ hi).mpr ?_)
  rintro ⟨k, hk⟩
  cases hk

def extra (f : κ ↪ I) : Vertex ι I (ι ⊕ κ) :=
  ⟨Function.Embedding.sumMap (.refl _) f, fun i => ⟨.inl i, rfl⟩⟩

def one {i} (hi : i ∈ I) : Vertex ι I (ι ⊕ Unit) :=
  extra ι ⟨fun _ => ⟨i, hi⟩, fun _ _ _ => Subsingleton.elim ..⟩

def pair {i j} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) : Vertex ι I (ι ⊕ Bool) :=
  extra ι ⟨fun b => cond b ⟨j, hj⟩ ⟨i, hi⟩,
    by rintro (_|_) (_|_) <;> simp [hij, hij.symm]⟩

lemma step_one {i} (hi : i ∈ I) : Step (root ι I) (one ι hi) i .inl (.inr ()) where
  mem := hi
  new := rfl
  same _ := rfl
  extra := by rintro (_|_) <;> simp [Set.mem_range]

def toPair (b : Bool) : ι ⊕ Unit ↪ ι ⊕ Bool :=
  Function.Embedding.sumMap (.refl _) ⟨fun _ => b, fun _ _ _ => Subsingleton.elim ..⟩

lemma out_toPair (b : Bool) (l : ι ⊕ Bool) :
    l ∉ Set.range (toPair ι b) ↔ l = Sum.inr (!b) := by
  cases b <;> rcases l with _ | (_|_) <;> simp [Set.mem_range, toPair]

lemma left {i j} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    Step (one ι hi) (pair ι hi hj hij) j (toPair ι false) (.inr true) where
  mem := hj
  new := rfl
  same := by rintro (_|_) <;> rfl
  extra := out_toPair ι false

lemma right {i j} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) :
    Step (one ι hj) (pair ι hi hj hij) i (toPair ι true) (.inr false) where
  mem := hi
  new := rfl
  same := by rintro (_|_) <;> rfl
  extra := out_toPair ι true

end Vertex
end OAI.NumberTheory.BSD.C07
