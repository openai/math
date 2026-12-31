module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Capture.Plan
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Crop

/-!
# Raw coherence of slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

variable [RawLaw] [Assembly.Theorem]
variable [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {t b : ℝ} {Y Z : Raw p Ls} {a : Apt N}

open Assembly Assembly.Model Capture
variable {s : Slice} {x : D.model.A w t}

/-- The positive certificate of a slice. -/
structure Pin (w : World D) (a : Apt N) (t b : ℝ) (s : Slice) (Z : Raw p Ls) : Prop where
  val : w.Val t Z b
  right : ∀ c ∈ s.right, w.Right t Z b c ∧ w.Sight (Set.Ici t) Z
  left : ∀ c ∈ s.left, w.Left t Z b c ∧ w.Sight (Set.Iic t) Z
  ray : ∀ f ∈ s.rays, w.Ray a Z f

omit [Assembly.Theorem] in
lemma Pin.extend (h : w.Pin a t b s Z) (hw : w ≤ v) : v.Pin a t b s Z where
  val := h.val.extend hw
  right c hc := ⟨(h.right c hc).1.extend hw, (h.right c hc).2.extend hw⟩
  left c hc := ⟨(h.left c hc).1.extend hw, (h.left c hc).2.extend hw⟩
  ray f hf := (h.ray f hf).extend h.val.1 hw

lemma Pin.on (h : w.Pin a t b s Z) :
    (D.model.cuts w t a).On s.cell (D.model.val w t Z) := by
  cases s with
  | low c hc => exact Good.on_right (h.right c (by simp [Slice.right])).1 a hc
  | high c hc => exact Good.on_left (h.left c (by simp [Slice.left])).1 a hc
  | mid C c d _ _ _ _ k =>
    have hcp : w.Compact Z := ⟨_,_,_,_,
      (h.left c (by simp [Slice.left])).1, (h.right d (by simp [Slice.right])).1⟩
    exact (Good.on_val hcp t a C k.s k.ne k.eq k.gap).mpr h.ray

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
