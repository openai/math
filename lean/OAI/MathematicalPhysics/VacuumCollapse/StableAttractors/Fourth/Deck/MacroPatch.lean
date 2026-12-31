module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro

/-!
# Geometry on a step-size chart

An optical deck with room common to both boxes. For use over *much*
shorter cylinder steps, with width small after S.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H)

variable [Epoch]

/-- Additional low-scale bounds over the host optical patch. -/
structure Easy (S : Scale) (d : ℋ Deck) : Prop where
  jac (x : ℋ (X 4)) : Ev (x ∈ d.dom) → S.Bd 0 (d.host.J x)
  inv (x : ℋ (X 4)) : Ev (x ∈ d.dom) → S.Bd 0 (d.host.J x).inv
  djac (x : ℋ (X 4)) : Ev (x ∈ d.dom) →
    ∀ i : Fin 3, S.Bd 0 (pd i.succ d.host.J x)
  lapse (x : ℋ (X 4)) : Ev (x ∈ d.dom) → S.Bd 0 (d.host.lapse x)
  lapse_inv (x : ℋ (X 4)) : Ev (x ∈ d.dom) → S.Bd 0 (d.host.lapse x)⁻¹
  shift (x : ℋ (X 4)) : Ev (x ∈ d.dom) → ∀ i, S.Bd 0 (d.host.shift i x)
  v (x : ℋ (X 4)) : Ev (x ∈ d.dom) → S.Bd 0 (d.host.v x)
  gamma (x : ℋ (X 4)) : Ev (x ∈ d.dom) → ∀ i j, S.Bd 0 (d.host.gamma i j x)
  ell : Opt.Elliptic S.g d.host

/-- Prepared macro chart, either free (act = host) or true (act = actual).
`easy` controls selected low bounds by S. -/
structure Stage (R : Region) (δ : ℋ ℝ) (S : Scale) (free : ℋ Bool) (d : ℋ Deck) :
    Prop extends Opt.Table K d (K.val ^ R.soft) (H.val ^ (10000 : ℝ)), Opt.Fast d where
  bounds : Opt.MacroBounds K d (K.val ^ R.soft) (d.host.y 0 0)
  host : Ev (Opt.Taken R (d.host.y 0 0) R.host d.host)
  act : Ev (free = false → Opt.Taken R (d.host.y 0 0) R.actual d.act)
  same : Ev (free → d.act = d.host)
  registered : Ev (free = false) → ∃ l, Opt.Registered R l d
  safe : Ev (∀ p ∈ d.host.patch ∪ d.act.patch, R.safeAt (0.25*δ) p)
  easy : Deck.Easy S d
  cover : Ev (Metric.closedBall (d.host.y 0) S.val⁻¹ ⊆ d.host.patch ∩ d.act.patch)
  room : Ev (Metric.closedBall 0 S.val⁻¹ ⊆ d.dom)
  radius (x : ℋ (X 4)) : Ev (x ∈ d.dom) → K.Bd 0 x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck
