module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Badge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Moorage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Accord
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bonus.Spread
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Replays

/-!
# Vertical campaign (drums)

The narrow end fee-difference problem for one drum: ingredients
and trajectory licenses, without the actual sight geometry.
`Drum` fixes a vertical Era and syntax for the paired wage comparison;
`d.Offer` pays explicitly for activation and Intern origin accord.
`Quiet` asks for convergence to zero at any pilot (aglet) of appointed
signed width and passenger payload, as vertical width tends to zero.
The Year Badge campaign will prove more advanced quieting in sufficiently
narrow rooms when operating on suitably certified sights.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission Supply PIT
open Tempest VHS Caravel
open _root_.CategoryTheory Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs}

/-- Helper record. We abstract the visible face here to keep structure
elaboration fast. -/
structure Draft (c : Cumulus W S h hs) (tune : Spark g → Bool → Face) where
  b : Spark g
  ι : Bool
  B : Bonus (bareDepot W.bg.N.op .direct) c.v
  C : Bonus (bareDepot W.bg.N.op .direct) c.v
  ν : Multiplier
  ζ : Qty
  z : tune b ι → ℂ
  zone : z ∈ (Lab.orthant (tune b ι)).tube

abbrev Drum (c : Cumulus W S h hs) :=
  Draft c fun b i => (VHS.side b (!i)).face

namespace Drum

variable (d : Drum c)
variable {I : Type} {U : UFrame I}

abbrev K (_d : Drum c) := W.bg.N.op
abbrev G (_d : Drum c) := W.G S (h.next hs)
abbrev X := VHS.side d.b d.ι
abbrev Y := VHS.side d.b (!d.ι)
abbrev t := xy d.b d.ι
abbrev face := d.Y.face

abbrev course : Course := ⟨d.face, .direct, d.z, d.zone, sequence g⟩
abbrev yard : Yard c.d.s :=
  ⟨d.G.script, c.d.seed, c.d.vessel W.shop, d.course⟩

abbrev lock (U : UFrame I) (w : I → Multiplier) : Lock d.yard := ⟨I, U, w⟩

abbrev fee (f : ℂ →L[ℝ] ℝ) (w : I → Multiplier) (i : Node d.G U) :
    ((d.lock U w).pier i.data).Rate :=
  d.B.spread d.C f w (fun _ => d.ν) d.Y d.b.union (i.stop d.b.union)

abbrev quay (i : Node d.G U) : Quay d.yard := ⟨I, U, i.data⟩

abbrev income (f : ℂ →L[ℝ] ℝ) (i : Node d.G U) : (d.quay i).Fee :=
  fun w => d.fee f (fun _ => w) i

structure Offer : Prop where
  capsule : c.Capsule
  moorage : Moorage d.b c.d
  short : d.b.Short
  supported : d.face.supports d.ζ
  sound : c.v.Sound
  reg : d.B.Regular d.Y d.b.union
  reg' : d.C.Regular d.Y d.b.union
  replays : d.B.Replays c.U c.replay
  replays' : d.C.Replays c.U c.replay
  accord (r : Regatta) (rh : r.Brisk)
    (i : d.G.Pad r.y) (j)
    (hi : d.G.Works d.Y d.b.union i)
    (hj : Bonus.Boards (v := c.v) (d := c.d.lateW (B := W.bg) r)
      (c.d.helm W.shop r).intern d.Y d.b.union i j) :
    d.B.Accord (d := c.d.lateW (B := W.bg) r) d.C d.Y d.b.union (fun _ => d.ν)
      (c.d.helm W.shop r).intern i j

def Quiet (i : Node d.G U) : Prop :=
  ∀ (f : ℂ →L[ℝ] ℝ) (P : Bench.thread U (fun _ => c.d.s.D.bench)),
    ∀ ε > 0, ∃ δ > 0, ∀ (w : Multiplier), w.val < δ →
    ∀ a : Pilot ((d.quay i).captain w), a.v.width = d.ζ →
      |d.income f i w (a.seat P)| < ε

def Par (f : ℂ →L[ℝ] ℝ) : Prop :=
  ∀ {I : Type} {U : UFrame I} (w : I → Multiplier) (i : Node d.G U),
    Stem d.b d.G i → ∀ X, |d.fee f w i X| ≤ ((d.lock U w).pier i.data).price.mass X

end Drum
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
