module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Urn
public import OAI.NumberTheory.EllipticRank.Oscillator.Wind.Music

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

/-- Note-wise truncate toward zero. -/
@[internal] def annotate (x : MVec) : MVec := opack fun i => notate (x i)

theorem annotate_val (x : MVec) (i : Marker) : annotate x i = notate (x i) := by
  standardize; rfl

theorem terse_annotate {x : MVec} (b : ∀ j, |x j| ≤ U) : Terse (annotate x) :=
  terse_string _
    (fun _ => by rw [annotate_val]; exact locked_notate _)
    (fun j => by rw [annotate_val]; trop [b j])

namespace Console

variable {A : Arena topS} {V : A.Obj} {E : EC.Env} (c : Console E V)

open Drift Arena.Pt

/-- Two measurements on the scalar curves: one across width W,
one after clock smoothing at the calibration reach. -/
def Heard :=
  ∀ j : Marker, WideEnough (c.stringAt (note E j)) ∧ Measured (c.stringAt (note E j))

/-- Can furnish the enamel (trial recipes) with their cost etc. guarantees. -/
def Tested := ∃ e : Enamel E, (c.urn e).Costed

/-- Fine price and related UI law for marker-only displacement under dilations
(using snapped inputs to the words). -/
def Placed :=
  ∃ f : Profile, ∀ {x : MVec}, (∀ j, |x j| ≤ U) → ∀ b : Tile,
    let X := c.aim (frame b)
    let Y := c.aim (dil (-annotate x) * frame b)
    (X.d Y).val ^ 2 =ₐ[Q 790] f.sum x ∧ ((hsum fun j => |x j|) ≼ 1 → X.UI Y)
