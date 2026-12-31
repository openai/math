module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.State
public import Mathlib.Basic.Finite.Sum

/-!
# Gluing on guards

Derived form of the guarding argument of Paper 1 `realization:F:rules`.
Use a fixed binary state as guard. A state is a *mosaic* if it admits routing
subject to holding a guard record. This entails exact gluing (for aligned states):
comparisons may be checked on guard pieces separately. We also define the resulting
pasted state.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open Measurements Measurements.State

variable {D : ProbeData} {L M N : Type} [Finite L] [Finite M] [Finite N]

/-- Relatively to a binary guard `b`: the result of routing between two copies of `x`
costs no more than adding the guard to those copies. -/
def Mosaic (b : State D Bool) (x : State D L) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] (e : I → Bool) (f g : I → L),
    x.pull (fun i => if e i then f i else g i) ≤ b.pull e ⊔ x.pull f ⊔ x.pull g

variable {b : State D Bool} {x y : State D L}

namespace Mosaic

lemma bot : Mosaic b (⊥ : State D L) := by
  intro I _ e f g; simp

lemma mono (h : Mosaic b x) {b' : State D Bool} (le : b ≤ b') : Mosaic b' x := by
  intro I _ e f g
  exact (h e f g).trans (by gcongr)

lemma pull (h : Mosaic b x) (f : M → L) : Mosaic b (x.pull f) := by
  intro I _ e f' g
  simp only [← pull_comp, Function.comp_def, apply_ite f]
  exact h e _ _

lemma sup (hx : Mosaic b x) (hy : Mosaic b y) : Mosaic b (x ⊔ y) := by
  intro I _ e f g
  simp only [pull_sup]
  exact sup_le
    ((hx e f g).trans (sup_le_sup (sup_le_sup le_rfl le_sup_left) le_sup_left))
    ((hy e f g).trans (sup_le_sup (sup_le_sup le_rfl le_sup_right) le_sup_right))

lemma iSup {J : Sort*} {x : J → State D L} (h : ∀ j, Mosaic b (x j)) :
    Mosaic b (⨆ j, x j) := by
  intro I _ e f g
  rw [pull_iSup]
  exact iSup_le fun j => (h j e f g).trans (sup_le_sup (sup_le_sup le_rfl
    (pull_mono f (le_iSup x j))) (pull_mono g (le_iSup x j)))

/-- Collapse off an event (or on the event) to a constant, essentially for free. -/
lemma le_of_collapse (hx : Mosaic b x) (e : L → Bool) (c : L) :
    x.pull (fun l => if e l then l else c) ≤ b.pull e ⊔ x ∧
      x.pull (fun l => if e l then c else l) ≤ b.pull e ⊔ x :=
  ⟨by simpa [pull_const] using hx e id (fun _ => c),
   by simpa [pull_const] using hx e (fun _ => c) id⟩

lemma glue (hx : Mosaic b x) (hy : Mosaic b y) (e : L → Bool) (held : b.pull e ≤ y)
    (hle : ∀ (i : Bool) (f : L → L), (∀ l, e (f l) = i) → x.pull f ≤ y.pull f) : x ≤ y := by
  by_cases ht : ∃ l, e l = true
  swap
  · simp at ht
    simpa using hle false id ht
  by_cases hf : ∃ l, e l = false
  swap
  · simp at hf
    simpa using hle true id hf
  obtain ⟨c, hc⟩ := ht
  obtain ⟨d, hd⟩ := hf
  let f l := if e l then l else c
  let g l := if e l then d else l
  have id' : (fun l => if e l then f l else g l) = id := by
    funext l; cases h : e l <;> simp [f, g, h]
  have h := hx e f g
  rw [id', pull_id] at h
  refine h.trans (sup_le (sup_le held ?_) ?_)
  · exact (hle true f (by simp [f, apply_ite e, hc])).trans
      ((hy.le_of_collapse e c).1.trans (sup_le held le_rfl))
  · exact (hle false g (by simp [g, apply_ite e, hd])).trans
      ((hy.le_of_collapse e d).2.trans (sup_le held le_rfl))

lemma factor {f : M → L} (h : x.pull f ≤ y.pull f) {g : N → L}
    (hg : ∀ n, ∃ m, f m = g n) : x.pull g ≤ y.pull g := by
  choose t ht using hg
  rw [← show f ∘ t = g from funext ht, pull_comp, pull_comp]
  exact pull_mono _ h

lemma glue₂ (hx : Mosaic b x) (hy : Mosaic b y) (e : L → Bool) (held : b.pull e ≤ y)
    {m : M → L} {n : N → L} (hme : ∀ l, e l = true → ∃ a, m a = l)
    (hne : ∀ l, e l = false → ∃ a, n a = l)
    (hm : x.pull m ≤ y.pull m) (hn : x.pull n ≤ y.pull n) : x ≤ y := by
  apply hx.glue hy e held
  rintro (_|_) f hf
  · exact factor hn fun _ => hne _ (hf _)
  · exact factor hm fun _ => hme _ (hf _)

lemma glue_partition (hx : Mosaic b x) (hy : Mosaic b y)
    [DecidableEq M] (tag : L → M)
    (held : ∀ t, b.pull (fun l => decide (tag l = t)) ≤ y)
    (hle : ∀ t, x.pull (Subtype.val : {l // tag l = t} → L) ≤ y.pull Subtype.val) :
    x ≤ y := by
  let := Fintype.ofFinite M
  suffices ∀ s : Finset M, ∀ f : L → L, (∀ l, tag (f l) ∈ s) → x.pull f ≤ y.pull f by
    simpa using this Finset.univ id (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf
    have : IsEmpty L := ⟨fun l => Finset.notMem_empty _ (hf l)⟩
    exact (Subsingleton.elim ..).le
  | insert t s _ ih =>
    intro f hf
    apply (hx.pull f).glue (hy.pull f) ((fun l => decide (tag l = t)) ∘ f)
    · rw [pull_comp]
      exact pull_mono f (held t)
    rintro (_|_) g hg <;> simp at hg <;> rw [← pull_comp, ← pull_comp]
    · exact ih _ fun l => (Finset.mem_insert.mp (hf (g l))).resolve_left (hg l)
    · exact factor (hle t) fun l => ⟨⟨_, hg l⟩, rfl⟩

variable (b)

/-- Paste along the sum tag. On the opposite side a state is extended by
reading an arbitrary constant. -/
def paste (x : State D L) (y : State D M) : State D (L ⊕ M) :=
  b.pull Sum.isLeft ⊔
    (⨆ l, x.pull (Sum.elim id fun _ => l)) ⊔
    (⨆ m, y.pull (Sum.elim (fun _ => m) id))

variable (x) (z : State D M)

theorem tag_le : b.pull Sum.isLeft ≤ paste b x z := le_sup_left.trans le_sup_left

@[simp] theorem paste_inl : (paste b x z).pull Sum.inl = x := by
  cases isEmpty_or_nonempty L
  · exact Subsingleton.elim ..
  simp [paste, ← pull_comp, Function.comp_def, pull_const]
  exact pull_id _

@[simp] theorem paste_inr : (paste b x z).pull Sum.inr = z := by
  cases isEmpty_or_nonempty M
  · exact Subsingleton.elim ..
  simp [paste, ← pull_comp, Function.comp_def, pull_const]
  exact pull_id _

variable {b x z}

lemma mosaic_paste (hb : Mosaic b b) (hx : Mosaic b x) (hz : Mosaic b z) :
    Mosaic b (paste b x z) :=
  ((hb.pull _).sup (iSup fun _ => hx.pull _)).sup (iSup fun _ => hz.pull _)

lemma glue_sum {x y : State D (L ⊕ M)} (hx : Mosaic b x) (hy : Mosaic b y)
    (held : b.pull Sum.isLeft ≤ y)
    (hl : x.pull Sum.inl ≤ y.pull Sum.inl) (hr : x.pull Sum.inr ≤ y.pull Sum.inr) :
    x ≤ y :=
  hx.glue₂ hy _ held (by rintro (_|_) <;> simp) (by rintro (_|_) <;> simp) hl hr

end Mosaic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
