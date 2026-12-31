module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene

/-!
# Printing patch and individual spots: estimates

Label and phase on the patch, transverse spot interaction,
and disjointness by timing. See `Patch` for proofs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

@[expose] public section

variable [Epoch]

/-- `f` prints at the cell; identify patch labels and phase through `printY`. -/
structure PatchLaw (f : ℋ Fibre) (n : ℋ ℤ) (c : ℋ Cell) : Prop where
  ok : Ev c.Ok
  has : Ev (c.Has f.port)
  input : Ev (f.gate ∈ c.inputs)
  slot : Ev (c.slot f.port = f.gate)
  port : Ev (c.port f.gate = f.port)
  view (x : ℋ (X 4)) (hx : K.Bd (-0.8 * l) x) :
    (Cell.view c).has (fromPrint f.sender n x)
  labels (x : ℋ (X 4)) (hx : K.Bd (-0.8 * l) x) :
    Ev ((c.tube f.port).labels (fromPrint f.sender n x) = printY f x)
  allowed (x : ℋ (X 4)) (hx : K.Bd (-0.8 * l) x) (j : ℋ ℤ) (hj : Tone j) :
    K.Allowed carrier (.harm f.port j) (fromPrint f.sender n x)
  phase (x : ℋ (X 4)) (hx : K.Bd (-0.8 * l) x) (j : ℋ ℤ) (hj : Tone j) :
    Ev (carrier.phase (.harm f.port j) (fromPrint f.sender n x) =
      j * (K.val * printY f x 2))

class PatchKit : Prop where
  law {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) (n : ℋ ℤ) :
    PatchLaw f n (Cell.print f.sender n)

/-- Spot tube on one incident ray at a cell. -/
def InDab (w : ℝ) (c : ℋ Cell) (s : ℋ Spot) (b : Bool) (x : ℋ (X 4)) : Prop :=
  K.Bd (-w) ((c.tube (s.loom.beam b).port).labels x - spotY s b)

/-- Geometric estimates at a printing spot, `c` the print interaction. -/
structure DabLaw (s : ℋ Spot) (c : ℋ Cell) : Prop where
  small (b : Bool) : K.Bd (-z) (spotY s b)
  center_view : (Cell.view c).has (fromPrint s.loom.sender c.ep s.center)
  center_close : K.Bd (-l) (fromPrint s.loom.sender c.ep s.center - c.loc)
  contact {w : ℝ} (hw : r/2 ≤ w) {x : ℋ (X 4)} (hx : (Cell.view c).has x)
      (h : ∀ b, InDab w c s b x) :
    K.Bd (-w) (x - fromPrint s.loom.sender c.ep s.center) ∧
    K.Bd (-w) (toPrint s.loom.sender c.ep x - s.center)
  transverse (b : Bool) :
    let x : ℋ (X 4) := fromPrint s.loom.sender c.ep s.center
    K.Lo 0 ((jac (c.tube (s.loom.beam b).port).labels x).mv
      (pd 0 (c.tube (s.loom.beam (!b)).port).emb
        ((c.tube (s.loom.beam (!b)).port).back x)) ⬝ᵥ s.fastDir b)

/-- Distinct scheduled spots: even on a common beam the first-label
addresses separate, and tubes from any two of their beams do not meet. -/
structure DabApart (s s' : ℋ Spot) (c : ℋ Cell) : Prop where
  address (b b' : Bool) (h : Ev (s.loom.beam b = s'.loom.beam b')) :
    K.Lo (-l) (spotY s b 0 - spotY s' b' 0)
  tubes (b b' : Bool) {x : ℋ (X 4)} (hx : (Cell.view c).has x) :
    InDab (r/2) c s b x → ¬ InDab (r/2) c s' b' x

class DabKit : Prop where
  law {t : Tint} {s : ℋ Spot} (h : Spot.Ready t s) (n : ℋ ℤ) :
    DabLaw s (Cell.print s.loom.sender n)
  apart {t t' : Tint} {s s' : ℋ Spot} (h : Spot.Ready t s) (h' : Spot.Ready t' s')
      (he : Ev (s.loom.sender = s'.loom.sender)) (ha : Spot.Apart s s') (n : ℋ ℤ) :
    DabApart s s' (Cell.print s.loom.sender n)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
