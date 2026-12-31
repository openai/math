module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.FocusView
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.FocusTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Value

/-!
Detecting the label value.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

open Family.World

set_option backward.isDefEq.respectTransparency.types false in
theorem focus [Engine] [Nontrivial N] (A : Family p N κ) [Sound A] : Focus A := by
  constructor
  intro I _ w l t U _ pin x h y a C c z
  by_contra ne
  obtain ⟨v, g, test⟩ := test_at (U := U) h z (x l)
  -- Now narrow the robustness. Seek a contradiction: an expensive
  -- reading in the focused initial world.
  apply pin.active.limit (0, t)
  refine Read.of_free (read_back open_one ?_) open_one (g.zoom l)
  -- The outside bit reads arbitrarily high.
  let e := x ⁻¹' {x l}ᶜ
  have r (n : ℕ) : (v.zoom l).Read (0, t) (Raw.bit κ e) n :=
    read_spot _ (by simp [e]) _ _
  filter_upwards [future_free, eventually_countable_forall.mpr fun n => (r n).future]
    with u k b s
  -- A broad world where the trial vanishes and the outside bit still
  -- reads arbitrarily high. This must be trivial.
  have d : v.via s ≤ u.via s := via_le k.le s
  refine ((test s).extend d).unit ?_ (fun n => b n s) ne 3
  simpa using Vertical.World.on_alg (D := A.stage s) (w := u.via s)
    (a := a) (t := t) c 1

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
