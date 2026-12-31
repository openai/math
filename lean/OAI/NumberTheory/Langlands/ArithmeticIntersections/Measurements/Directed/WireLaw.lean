module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Box.BoxMat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Additional deck laws for horizontal pricing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open ProbabilityTheory
open scoped Ac

/-! ## Deck laws on horizontal leaves (wires) -/

section

namespace Deck

variable {I H : Type} {C : Ac.{0}} [Tensor C] [QLinear C]
variable (p : Deck I C H)

structure WireLaw (t : Timer I) (k : Kit C) (d : H → H → ℝ) : Prop where
  /-- Matrix gates are free at identical site. -/
  matrix {A B} {e} (ha : WireSize t A e) (hb : WireSize t B e)
      (m : ∀ i, Matrix (B i).Ix (A i).Ix ℚ) (x : H) :
    p.clean (.hor A e x) (.hor B e x) (fun i => (A i).mat C (B i) (m i))
  /-- Distance law. -/
  change {A} {e} (ha : WireSize t A e) (x y) (s) :
    p.call (.hor A e x) (.hor A e y) (fun _ => aid _) s =
      (Rack.hor A e x).mass t k *
        callPayoff (gaussianReal 0 (t.duration e * d x y ^ 2).toNNReal) s
  /-- Distance law for simultaneous exchanges (would also follow by convolution). -/
  exchange {A} {e} (ha : WireSize t A e) (x y) (s) :
    p.call (.pair (.hor A e x) (.hor A e y)) (.pair (.hor A e y) (.hor A e x))
        (fun _ => aid _) s =
      (Rack.hor A e x).mass t k ^ 2 *
        callPayoff (gaussianReal 0 (2 * t.duration e * d x y ^ 2).toNNReal) s

end Deck

end

/-! ## Binary wires and the star motion law -/

section

variable {I H : Type} {C : Ac.{0}} [Tensor C]

namespace Timer

variable (t : Timer I)

abbrev Bits (i : I) := Fin (t.n i ^ 2) → Bool
abbrev bit (i : I) : Box.Model (t.Bits i) := Box.model _

abbrev bitEnergy (i : I) := ((t.n i ^ 2 : ℕ) : ℝ) * Real.log 2

/-- Binary wire of duration log 2. -/
abbrev bitRack (x : H) : Rack I C H :=
  .hor (fun i => (t.bit i).box) t.bitEnergy x

abbrev starRack [Zero H] (x y : H) : Rack I C H :=
  .pair (t.bitRack 0) (.pair (t.bitRack x) (t.bitRack y))

abbrev starBit (i : I) := (t.bit i).prod ((t.bit i).prod (t.bit i))

open Classical in
def starMatrix (i : I) : Matrix (t.Bits i × t.Bits i × t.Bits i)
    (t.Bits i × t.Bits i × t.Bits i) ℚ :=
  .of fun a b => if a = (b.1, (fun j => b.1 j ^^ b.2.1 j), (fun j => b.1 j ^^ b.2.2 j))
    then 1 else 0

end Timer

/-- Star motion with variance bounded below by 2 log 2. -/
def Deck.Star [Zero H] [QLinear C] (p : Deck I C H) (t : Timer I) (x y : H) : Prop :=
  ∃ v : ℝ, 2 * Real.log 2 ≤ v ∧
    p.call (t.starRack x y) (t.starRack x y)
      (fun i => (t.starBit i).mat C (t.starBit i) (t.starMatrix i)) =
        callPayoff (gaussianReal 0 v.toNNReal)

end

/-! ## Horizontal wedges -/

section

variable {H E : Type}
variable [Zero H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Eucone (d : H → H → ℝ) (S : Set E) (put : E → H) : Prop where
  zero_mem : 0 ∈ S
  add_mem : ∀ {x y}, x ∈ S → y ∈ S → x + y ∈ S
  smul_mem : ∀ {a : ℝ} {x}, 0 ≤ a → x ∈ S → a • x ∈ S
  put_zero : put 0 = 0
  distance {x y} (hx : x ∈ S) (hy : y ∈ S) : d (put x) (put y) = ‖x - y‖

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
