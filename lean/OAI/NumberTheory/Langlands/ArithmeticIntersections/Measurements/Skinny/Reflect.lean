module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Web.Matching

/-!
# Reflecting order through a web
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

open OC Oscillator PF.Skin

variable {s : Scale} {f : Frame s}
variable {p : ℕ} [Fact p.Prime] {N : Type} {c d : FixedScene f p N}
variable {L : Type} [Finite L]
variable {w : Web c d} {x x' : Probe c.D.data L} {y y' : Probe d.D.data L}

theorem reflect_le (h : w.Match x y) (k : w.Match x' y') (e : y ≤ y') : x ≤ x' := by
  rw [c.D.le_iff]
  intro t
  rw [(h.mul (w.match_trial t)).price, (k.mul (w.match_trial t)).price]
  exact Probe.price_mono (mul_le_mul_left e _)

theorem reflect_eq (h : w.Match x y) (k : w.Match x' y') (e : y = y') : x = x' :=
  (reflect_le h k e.le).antisymm (reflect_le k h e.ge)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
