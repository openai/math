module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Yard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.BoxSplit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip

/-! Warranty on the finite packet parameters in the horizontal wire equation.

The Credential here is to be asserted at the actual pulses and Radar; in
particular it refers to the **comb picked by the definition**, not existence
of some good sample. It concerns pulse geometry (including credibility of
the sampled term for an arbitrary y-side pulse). It deliberately says nothing
about severity of a *whole* equation at a single label. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation

open Gait Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type}

open Filter Wing Echo
open scoped High

/-- Bookkeeping for the pulse test.
`a` and `b` origin rooms for x and y inputs;
`g` common (global) term; `w` leeway; `v` test room.
Asserts:
* can bring all pulses up, including y even with sampling fee;
* yard has more than the widths asked by Comb;
* nothing in x origin is already a sum of bank- and wharf-terms.
  This is **before** restriction modulo the seam! -/
structure YardLayout (D : Cadre K) (r : Radar K J) (x y p : ℕ) (e : Seam K)
    (a b g w v : ℕ →₀ Pole K) : Prop where
  fits_a : a ≤ v
  fits_fee : b + Finsupp.single x (Pole.pin K (sticker r.S p)) ≤ v
  fits_g : g ≤ v
  fits_w : w ≤ v
  room_x : r.span p e < D.b x + Pole.width (v x)
  room_y : r.span p e < D.b y + Pole.width (v y)
  stake (U) : D.X U a ⊓ (D.X U g ⊔ D.X U w) = ⊥

/-- Adds accuracy and the possibility of stitching the samples for
arbitrary y-origin pulses: each pulse has an output in the yard
agreeing toothwise with the input times the sampled integers. -/
structure TestLayout (D : Cadre K) (r : Radar K J) (x y p : ℕ) (e : Seam K)
    (a b g w v : ℕ →₀ Pole K) : Prop extends YardLayout D r x y p e a b g w v where
  height (z) : e z ≤ Real.log p
  reads : r.Reads p e (r.comb p e)
  stitch (U i j z) : z ∈ D.X U b → ∃ c, Hit r D U x y p e v i j z c
  stitch_bank (U i j z) : z ∈ D.X U (g - Finsupp.single x (Pole.pin K (sticker r.S p))) →
    ∃ c, Hit r D U x y p e g i j z c

/-- Credibility of the finite pulse equipment used to state equations.
Layouts eventually (at each fixed label).
Also quasi-polynomial upper bound (in p) on span —
so subexponential increase for Bank parameters. -/
structure Warranty (D : Cadre K) (r : Radar K J) (d : Desk K) : Prop where
  price (k) : Pole.width (d.run k) = d.S.card * days k
  warm (x k i) : 0 < boxWidth D.b (d.page x k) i
  pad (x k m) : k ≤ m →
    BoxSplit D.b x (d.outlay (d.run m - d.run k)) (d.run k)
      (d.page x m) (d.page x k) (d.page x m - Finsupp.single x (d.run k))
  layout (x y : ℕ) (l : Label K) : x ≠ y → l.Valid → ∀ᶠ k in atTop,
    let s := r.span (dy k) l.e
    TestLayout D r x y (dy k) l.e
      (d.page x k) (d.page y (l.next k))
      (bank d x y k s) (wharf d x y l k) (yard d x y l k s)
  span (l : Label K) : l.Valid →
    ∃ m : ℕ, ∀ᶠ p in atTop, r.span p l.e ≤ Real.exp ((Real.log p)^m)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Equation
