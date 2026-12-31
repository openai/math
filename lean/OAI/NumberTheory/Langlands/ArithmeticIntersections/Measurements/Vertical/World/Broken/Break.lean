module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Pin.Slice

/-!
# Raw decomposition certificate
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
variable {C : Cell Plane} {F : Plan C} {Yp : F.I → Raw p Ls} {x : D.model.A w t}

/-- Break a signal into slices, up to a null remainder. -/
structure Broken (w : World D) (a : Apt N) (t b : ℝ) (F : Plan C)
    (Z : Raw p Ls) (Y : F.I → Raw p Ls) : Prop where
  pin : ∀ i, w.Pin a t b (F.piece i) (Y i)
  rest : w.Null t (Z - ∑ i, Y i)

lemma Broken.means (h : w.Broken a t b F Z Yp) (hx : w.Means t Z x) :
    w.Means t (Yp F.target) ((D.model.cuts w t a).proj C x) := by
  have hm (i) := (Val.mean (h.pin i).val).1
  have e := (hx.sub (Means.sum Finset.univ (fun i _ => hm i))).null_iff.mp h.rest
  rw [sub_eq_zero.mp e,F.identify (fun i => (h.pin i).on)]
  exact hm _

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
