module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Round screen change of coordinates at zoom

The radial identity in the core also gives the inverse explicitly there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

namespace AxK

open ZoomCalc

variable [Zoom]

structure IsRoundMap (w : ℝ) (f : KV 4 → KV 4) : Prop where
  lifts : Lifts f
  hol (x : KV 4) : Hol f (disc w x)
  high (x : KV 4) : High 0 (f x - x)
  high_jac (x : KV 4) : High 0 (Cal.Jac f x - 1)
  det_pos (x : KV 4) : 0 < (Cal.Jac f x).det
  time (x : KV 4) : f x 0 = x 0
  shift (t : K) (x : KV 4) : f (shiftT t x) = shiftT t (f x)
  dir (x : KV 4) : sdir (f x) = sdir x
  disc {p : ℝ} : w ≤ p → ∀ x, Set.MapsTo f (ZoomCalc.disc p x) (ZoomCalc.disc p (f x))
  off {x : KV 4} : srad x ∉ Set.Ioo 2.7 3.7 → f x = x

structure RoundFacts (w : ℝ) (h : KV 3 → K) : Prop where
  toRaw : IsRoundMap w (roundToRaw h)
  fromRaw : IsRoundMap w (rawToRound h)
  left (x : KV 4) : rawToRound h (roundToRaw h x) = x
  right (x : KV 4) : roundToRaw h (rawToRound h x) = x
  radius (x : KV 4) :
    srad (roundToRaw h x) = srad x + roundCut (srad x) * h (sdir x)
  core {x : KV 4} :
    srad x ∈ Set.Icc 2.8 3.6 →
    roundToRaw h x = x + h (sdir x) • dr x
  core_inv {x : KV 4} :
    srad x ∈ Set.Icc 2.81 3.59 →
    rawToRound h x = x - h (sdir x) • dr x

end AxK

open ZoomCalc Ultra AxK

class RoundTheory : Prop where
  facts [Zoom] {w : ℝ} {h : KV 3 → K} : Height w h → RoundFacts w h
  model [Zoom] {w : ℝ} {h : KV 3 → K} {hr : Hy (V 3 → ℝ)} :
    Height w h → ModelsOn h hr heightDom →
    ModelsOn (roundToRaw h) (Ax.roundToRaw hr) Set.univ ∧
    ModelsOn (rawToRound h) (Ax.rawToRound hr) Set.univ

alias AxK.Height.facts := RoundTheory.facts
alias AxK.Height.model := RoundTheory.model

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
