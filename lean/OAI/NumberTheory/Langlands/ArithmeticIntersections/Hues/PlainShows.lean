module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Plain
public import OAI.NumberTheory.Langlands.Digit.WideGraph

/-!
# Plain presentation has spread bound.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit BLine

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

variable [ShellAPI] [Finite D] [PPower p D] {U : Tilt p (Cp p) → DShell p D}
variable {w : ℝ} {e : Digit.End}

theorem Plain.shows (h : Plain S V U w e) (hw : 0 ≤ w) :
    ShowsWith S V U (-w) w e ((2*(w - -w))^2 * (physical p D).mass) := by
  have hb : -w ≤ w := (neg_nonpos.mpr hw).trans hw
  cases h with
  | rows x y m eqn =>
    exact ShowsWith.rows _ _ _ x.valid y.valid m.step m.ink (x.between hw) (y.between hw) hb eqn
  | draws x y m eqn =>
    exact ShowsWith.images _ _ _ x.valid y.valid m.step m.ink (x.between hw) (y.between hw) hb eqn

theorem Plain.shell (h : Plain S V U w e) (hw : 0 ≤ w) {z : K} (hz : pt z ∈ V) :
    IsShell (U z) :=
  (h.shows hw).showsOn.presented.isShell hz
