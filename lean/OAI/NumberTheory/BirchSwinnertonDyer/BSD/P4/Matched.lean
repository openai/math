module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P3

variable {I I' : Type} {J K : Slope} {a : Letter} {c c' c'' : ℝ}

namespace Letter

/-- Cutoff matching for a single letter. -/
def Matched (a : Letter) (J : Slope) (c c' : ℝ) : Prop :=
  if a.neg then c' ≤ c + Real.log J.lo else c + Real.log J.hi ≤ c'

@[simp] lemma matched_plus {p : Primary} :
    (plus p).Matched J c c' ↔ c + Real.log J.hi ≤ c' := Iff.rfl

@[simp] lemma matched_minus {p : Primary} :
    (minus p).Matched J c c' ↔ c' ≤ c + Real.log J.lo := Iff.rfl

lemma Matched.forall_mem (h : a.Matched J c c') {θ : ℝ} (hθ : θ ∈ J) :
    if a.neg then c' ≤ c + Real.log θ else c + Real.log θ ≤ c' := by
  unfold Matched at h
  split at h <;> simp only [*, ↓reduceIte]
  · exact h.trans (add_le_add le_rfl (Real.log_le_log J.pos hθ.1))
  · exact le_trans (add_le_add le_rfl (Real.log_le_log (J.pos_of_mem hθ) hθ.2)) h


lemma matched_iff :
    a.Matched J c c' ↔ ∀ θ ∈ J,
      if a.neg then c' ≤ c + Real.log θ else c + Real.log θ ≤ c' := by
  refine ⟨fun h _ hθ => h.forall_mem hθ, fun h => ?_⟩
  unfold Matched
  split
  · simpa only [*, ↓reduceIte, Bool.false_eq_true] using h _ J.lo_mem
  · simpa only [*, ↓reduceIte, Bool.false_eq_true] using h _ J.hi_mem

lemma Matched.mono (h : a.Matched J c c') (hle : K ≤ J) : a.Matched K c c' :=
  matched_iff.mpr fun _ hθ => h.forall_mem (K.mem_of_le hle hθ)

lemma Matched.dual (h : a.Matched J c c') : a.dual.Matched J⁻¹ c' c := by
  unfold Matched at *
  simp only [neg_dual, Slope.inv_lo, Slope.inv_hi, Real.log_inv]
  cases hneg : a.neg <;>
    simpa [hneg, ← sub_eq_add_neg, sub_le_iff_le_add, le_sub_iff_add_le] using h

end Letter

namespace WW
open Wrd

/-- Matching by identical syntax up to cutoff changes. -/
inductive Matched (J : Slope) : Wrd I → Wrd I → Prop where
  | base (s) : Matched J (.base s) (.base s)
  | ins {a : Letter} {i : I} {c c' : ℝ} (h : a.Matched J c c') :
      Matched J (.ins a i c) (.ins a i c')
  | mul {x y x' y' : Wrd I} (hx : Matched J x x') (hy : Matched J y y') :
      Matched J (x * y) (x' * y')

namespace Matched

variable {x x' : Wrd I}

lemma one : Matched (I := I) J 1 1 := .base _


lemma bare (h : Matched J x x') : x.bare = x'.bare := by
  induction h <;> simp_all

lemma ι (h : Matched J x x') : x.ι = x'.ι := congrArg (WW.ι (L := Unit)) h.bare

lemma length (h : Matched J x x') : x.length = x'.length := by
  induction h <;> simp_all

lemma axes (h : Matched J x x') : x.axes = x'.axes := by
  induction h <;> simp_all

lemma mono (h : Matched J x x') (hle : K ≤ J) : Matched K x x' := by
  induction h with
  | base => exact .base _
  | ins h => exact .ins (h.mono hle)
  | mul _ _ hx hy => exact .mul hx hy

lemma reaxis (h : Matched J x x') (σ : I → I') :
    Matched J (x.reaxis σ) (x'.reaxis σ) := by
  induction h with
  | base => exact .base _
  | ins h => exact .ins h
  | mul _ _ hx hy => exact .mul hx hy

lemma dual (h : Matched J x x') : Matched J⁻¹ x'.dual x.dual := by
  induction h with
  | base => exact .base _
  | ins h => exact .ins h.dual
  | mul _ _ hx hy => exact .mul hx hy

lemma map {L : Type} (w : WW L) (f g : L → I × ℝ)
    (h : w.All fun a t => (f t).1 = (g t).1 ∧ a.Matched J (f t).2 (g t).2) :
    Matched J (w.map f) (w.map g) := by
  induction w with
  | base => exact .base _
  | atom a t =>
    rw [all_atom] at h
    change Matched _ (.ins _ _ _) (.ins _ _ _)
    rw [h.1]
    exact .ins h.2
  | mul _ _ hx hy =>
    rw [all_mul] at h
    exact .mul (hx h.1) (hy h.2)

lemma focus {L : Type} (w : WW L) (i : I) (h : w.All fun a _ => a.Matched J c c') :
    Matched J (w.focus i c) (w.focus i c') :=
  map w (fun _ => (i,c)) (fun _ => (i,c')) (h.imp fun _ _ h' => ⟨rfl, h'⟩)

end Matched
end WW

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
