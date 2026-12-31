module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChHall

/-!
# Packet propagation interfaces for waves and wires

This file collects primitive statements used in Ch and Ci. Also see
`PriceAPI` (post traveling geometry).

* A microlocal ellipticity lemma detecting spatial momentum.
* Test pairs `WPair` for the wave inverse.
* A criterion for identifying the response of a masked Green
  operator by a model kernel (Ci6).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Param Ultra
open scoped ContDiff

variable [Clock] [Drum]

/-- Elliptic exclusion of spacetime frequencies higher than the source
with small spatial component. Used when upgrading coarse regularity
estimates for the retarded wave inverse. -/
class NeumannAPI : Prop where
  spatial [Scale] {n : Hy Fld} {b : Hy Beam} {X u : Hy CFld} {p r d : Hy ℝ} :
    ValidN n → InCh b.x → Freq b.k r → ThinTest b X →
    Std YY p → Ev (thinWidth ≤ p ∧ p < r) → Std YY d →
    (∀ y : Hy (V 4), Mic thinWidth b.x y →
      Ev (ContDiffAt ℝ ∞ u y) ∧ ‖u y‖ ≲[sub] hh ^ d ∧ Typed p d (linWave n u) y) →
    1 ≲[powb] ‖pair X u‖ →
    Freq (sp b.k) r

class ThinAPI : Prop where
  boxTest [Scale] {b : Hy Beam} {X : Hy CFld} :
    ThinTest b X → BoxTest thinWidth b X
  found_iff [Scale] {b : Hy Beam} {f : Hy CFld} {a : Hy ℝ} :
    Scale.Ok → Std YY a →
    (∀ y : Hy (V 4), Mic thinWidth b.x y → Ev (ContinuousAt f y) ∧ ‖f y‖ ≲[powb] 1) →
    (Found thinWidth f b.x b.k a ↔
      ∃ X : Hy CFld, ThinTest b X ∧ hh ^ a ≲[sub] ‖pair X f‖)

namespace ThinTest
export ThinAPI (boxTest found_iff)
end ThinTest

/-! ## Test configuration for pairing across the inverse wave -/

section
variable [Scale]

structure WTest (l r : Hy ℝ) (b : Hy Beam) (u : Hy ℝ) (X : Hy CFld) : Prop where
  center : InCh b.x
  time : Ev (b.time ∈ Set.Icc (l + 1) (r - 1))
  freq : Freq b.k u
  range : Ev (0 ≤ u ∧ u ≤ 1)
  packet : (Ev (u ≤ 0.40) ∧ ThinTest b X) ∨ (Ev (0.40 ≤ u) ∧ NarrowTest b X)

/-- A test pair, source endpoint first. No assumption here on pairing size,
momentum direction, or relative timing. -/
structure WPair (n : Hy Fld) (l r : Hy ℝ)
    (b b' : Hy Beam) (u u' : Hy ℝ) (Y X : Hy CFld) : Prop where
  window : Ch.Showing n l r
  src : WTest l r b u Y
  tgt : WTest l r b' u' X
  high : Ev (Param.b / 4 ≤ u')

end

/-! ## Route comparison -/

/-- A compact signal local to a transmitter. -/
structure RouteSource [Scale] (σ : Hy ℝ) (s : Hy (V 4)) (f : Hy CFld) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  moderate : ∃ d : Hy ℝ, Std YY d ∧ ∀ y : Hy (V 4), Typed 1 d f y
  supp : ∀ y : Hy (V 4), Ev (f y ≠ 0) → Mic σ s y

/-- Comparison hypotheses for an input at transmitter `s` and a receiver
point `t`, send and receive beam masks `p`, `q`, and candidate
kernel `K` (including its charts). The main hypothesis is a test
identity per beam pair; `K` should already suppress other interactions. -/
structure RouteMatch [Ch.Green] [Scale]
    (n : Hy Fld) (l σ : Hy ℝ) (s t : Hy (V 4))
    (p q : Hy (Beam → Prop)) (f : Hy CFld) (K : Hy (CFld →ₗ[ℂ] CFld)) : Prop where
  stable : ∀ g : Hy CFld, RouteSource σ s g → (∀ y : Hy (V 4), ‖g y‖ ≺[powb] 1) →
    ∀ y : Hy (V 4), Mic (1/3) t y → Ev (ContinuousAt (K g) y) ∧ ‖K g y‖ ≺[powb] 1
  moderate : ∃ d : Hy ℝ, Std YY d ∧
    ∀ y : Hy (V 4), Mic (1/3) t y → Typed 1 d (K f) y
  per_test : ∀ (b b' : Hy Beam) (u u' d : Hy ℝ) (Y X : Hy CFld),
    Mic σ s b.x → Mic (1/3) t b'.x →
    Freq b.k u → Ev (u ≤ 1) → Freq b'.k u' → Ev (u' ≤ 1) →
    NarrowTest b Y → NarrowTest b' X →
    Std YY d → Narrow f b d →
    (Ev (p b ∧ q b') → Ev (0.40 ≤ u') ∧ ‖pair X (Ch.w n l Y - K Y)‖ ≺[powb] 1) ∧
    (Ev (¬(p b ∧ q b')) → ‖pair X (K Y)‖ ≺[powb] 1)

/-- Route identities lift from these beam-pair identities. -/
class RouteLiftAPI [Ch.Green] [Filters] [GreenOps] : Prop where
  lift [Scale]
      {n : Hy Fld} {l r σ : Hy ℝ} {s t : Hy (V 4)}
      {p q : Hy (Beam → Prop)} {f : Hy CFld} {K : Hy (CFld →ₗ[ℂ] CFld)} :
    RouteMatch n l σ s t p q f K →
    Ch.Showing n l r → Std YY σ → Ev (0 ≤ σ ∧ σ ≤ 1/3) →
    InCh s → Ev (s 0 ∈ Set.Icc (l + 2) (r - 2)) →
    InCh t → Ev (t 0 ∈ Set.Icc (l + 2) (r - 2)) →
    RouteSource σ s f →
    ‖scopeMask q (green n (scopeMask p f)) t - K f t‖ ≺[powb] 1

namespace RouteMatch
export RouteLiftAPI (lift)
end RouteMatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
