module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Twig

/-!
# Witness interface for a normalized trace test

ADS `jfabric`, "Recovering the test from the measurements." See
also `jbelt` (reserve).

We work with a collection of experiments at various pitches
(their centers or seats). We rescale the coordinate specifying the
seat so it's of price zero or better. We decode by interpolation in
this normalized position.

For a unit test we want:

* Upper bounds at every position.
* If enough positions are included, a lower bound at one of them.
* In addition to the geometric data (captured in a `Pose`), we
  measure the frequency response of the test through many hard
  modes. We use polynomial approximation for this large collection
  of measurements.

The `Exhibition` predicate is a precise version:

* At each node we get a `Portrait`, the data to be detected.
  This data works for all seats close enough to that node.
* In any suitable grid there's a node with a non-small portrait.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-- Extract reversal-odd part. -/
def dark (H : MF) := (1/2 : KC) • (H - revF H)

def darkWind (Z : Wind) := (1/2 : KC) • (Z - windRev Z)

/-- Polynomial for the frequency response at a position,
after clearing denominators. Arguments: spin, normalized charge,
action. -/
abbrev Stamp := K → K → K → KC

def SpinOK (a : K) : Prop := a = 1 ∨ a = -1

/-- Data at one position. -/
structure Portrait where
  A : K
  χ : KC
  L : MF
  stamp : Stamp

variable [Request] [Design] [Forecast]

/-! ## Positions and grids -/

/-- Normalized position on the belt. -/
def seat (s : Stage) (d : K) : K :=
  mon (s.ny s.R) * d

def unseat (s : Stage) (z : K) : K :=
  z / mon (s.ny s.R)

def Sits (s : Stage) (d : K) : Prop :=
  Price 0 (seat s d)

abbrev tiny (s : Stage) : ℝ := s.ny (s.v 230.205)

/-- The seat d is close to the normalized position z. -/
def near (s : Stage) (z d : K) : Prop :=
  Price (tiny s) (seat s d - z)

abbrev shadeDegree (s : Stage) : ℕ := s.m.v 230.085

abbrev Node (s : Stage) := Fin (shadeDegree s + 1)

/-- Denominator power. -/
abbrev inkPower (s : Stage) : ℕ := s.m.v 230.08

variable (s : Stage)

theorem seat_unseat (z : K) : seat s (unseat s z) = z :=
  mul_div_cancel₀ _ (mon_pos _).ne'

theorem sits_iff {d : K} : Sits s d ↔ Price (-s.ny s.R) d := by
  constructor
  · intro h
    have i := Price.div h (ExactPrice.mon (s.ny s.R)).low
    unfold seat at i
    rwa [zero_sub, mul_div_cancel_left₀ _ (mon_pos _).ne'] at i
  · intro h
    simpa only [add_neg_cancel, Sits, seat] using (Price.mon (s.ny s.R)).mul h

theorem near_unseat (z : K) : near s z (unseat s z) := by
  rw [near, seat_unseat, sub_self]
  exact .zero

theorem near_seat (d : K) : near s (seat s d) d := by
  rw [near, sub_self]
  exact .zero

/-! ## Conditions -/

namespace Stamp

def read (f : Stamp) (s : Stage) (a q I : K) : KC :=
  (q ^ inkPower s)⁻¹ • f a q I

def Blot (f : Stamp) (p : ℝ) : Prop :=
  ∀ a q I, SpinOK a → Price 0 q → Price 0 I → Price p (f a q I)

structure Valid (f : Stamp) (s : Stage) : Prop where
  q (a I) : SpinOK a → LowDegree (shadeDegree s) (fun x => f a x I)
  action (a q) : SpinOK a → LowDegree (shadeDegree s) (f a q)
  price : f.Blot 0

end Stamp

/-- Pose at one seat; include a pose for the odd part (nonfast),
and provide for a flag `mirror` when we want even wind.
`turn d` pulls back to the chart at seat d. `T` is the global proxy. -/
structure Posing (s : Stage) (k : K) (T : MF) (turn : K → MF → MF)
    (mirror : Prop) (d : K) (A : K) (χ : KC) (L : MF) (Z : Wind) :
    Prop extends Pose s (tag s k).ell (turn d T) Z χ A L where
  odd : k = 0 →
    Pose s (tag s k).ell (turn d (dark T)) (darkWind Z) 0 A (dark L)
  even : mirror → windRev Z = Z

namespace Portrait

def Faint (p : Portrait) (s : Stage) : Prop :=
  Price (s.ny 0.001) p.A ∧
  Price (s.ny 0.001) p.χ ∧
  p.stamp.Blot (s.ny 0.001)

/-- A portrait good at the node z.

`paint` is the desired frequency response. Ignore in the fast case.
`dead` is a flag set when it's known to vanish (then we should
have no need to decode the stamp).
-/
structure Seen (p : Portrait) (s : Stage) (k : K) (T : MF) (turn : K → MF → MF)
    (mirror : Prop) (paint : Reed → KC) (dead : Prop) (z : K) : Prop where
  center : ∃ Z, Posing s k T turn mirror (unseat s z) p.A p.χ p.L Z
  close (d : K) : near s z d →
    ∃ χ L Z, Posing s k T turn mirror d p.A χ L Z ∧
      Price (tiny s) (χ-p.χ) ∧
      Balm (s.ny (s.v 230.20)) (L-p.L)
  /-- Once we see that the residual is nearly pure gauge, its
  prefactor is actually down at the floor. -/
  guard (n : ℕ) (Z : Wind) (χ : KC) :
    Twig s (tag s k).ell n Z →
    (k ≠ 0 → χ = 0) →
    Balm (s.ny 0.001) (p.L - outline s Z χ) →
    Price (s.ny (s.v 230.14)) p.A
  stamp : p.stamp.Valid s
  read (r : Reed) :
    k = 0 → s.TestReed r → 0 < r.q →
    let a := asLeg s r
    near s z a.y →
    ExactPrice 0 a.q → Price 0 a.I →
    Price (tiny s) (paint r - p.stamp.read s r.spin a.q a.I)
  blank : k ≠ 0 ∨ dead → p.stamp.Blot (s.ny 0.001)

end Portrait

structure Exhibition (s : Stage) (k : K) (T : MF) (turn : K → MF → MF)
    (mirror : Prop) (paint : Reed → KC) (dead : Prop) : Prop where
  every (z : K) : Price 0 z → ∃ p : Portrait, p.Seen s k T turn mirror paint dead z
  bold (z : Node s → K) : Roomy z →
    ∃ i, ∃ p : Portrait, p.Seen s k T turn mirror paint dead (z i) ∧ ¬p.Faint s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
