module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment

/-!
# Detection as kernel clause
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED
open scoped Scalar

variable {V : Type}
variable {C : Ac.{0}} [Abel C] {Y : C}

theorem Pigment.detect_iff (γ : Pigment V Y) (l : Lens V) :
    γ.Detect l ↔ γ l ⊓ ((bipro.proj _ (.inl false)).ker ⊓
      (bipro.proj _ (.inl true)).ker) ≤ ⊥ := by
  constructor
  · intro h x hx
    rw [Sb.mem_inf, Sb.mem_inf, Mor.mem_ker, Mor.mem_ker] at hx
    have hh := h (fun i => bipro.proj (fun _ => Y) i x) (by simpa [col] using hx.left)
      (fun b => by cases b; exact hx.right.left; exact hx.right.right)
    rw [Sb.mem_bot]
    exact bipro.el_ext (fun i => by simpa using congrFun hh i)
  · intro h x hx hb
    have hz : bipro.tuple x ∈ (⊥ : Sb _) := h (by
      rw [Sb.mem_inf, Sb.mem_inf]
      exact ⟨hx, by simp [hb]⟩)
    rw [Sb.mem_bot] at hz
    funext i
    simpa using congrArg (fun u => bipro.proj (fun _ => Y) i u) hz

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
