module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Density
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Pilot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Statement

/-!
# Test and Signal

Interface between

* pairing stations: produce test forms (both orientations)
  and, for one orientation, transmit a detected gap;
* arithmetic geometry of detection: clear a station for any needed finite
  tests and obtain a gap from Extreme.detection.

No station/venue implementation here; parameter `Budget` will be a predicate
about costs at a spark and positive integer price scale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

/-- Cost at a spark bounded at the indicated price scale. -/
def Budget (G : Galaxy g K) :=
  ∀ q : Pole g K, Vista g K → Spark g → (q.orbit G).V → ℕ → ℝ → Prop

/-- Decay over the whole ray of prices. -/
def Budget.All {G : Galaxy g K} (w : Budget G) (q : Pole g K) (v : Vista g K)
    (b : Spark g) (u : (q.orbit G).V) (L : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → w q v b u n (L / (n:ℝ) ^ (g.clock.totalDim / 2))

variable (Y X : Galaxy g K) (q p : Pole g K)

/-- Opposite roots at split primes. -/
def Opposite : Prop :=
  ∀ q : Pole g K, Extreme.Opposite (Y.roots q.d) (X.roots q.d)

/-- Order: fixed prime (slot Y), varying prime (slot X). -/
abbrev Form := Extreme.Form (q.orbit Y) (p.orbit X)

/-- The stencil and bound coefficient for a test. -/
structure Dial where
  m : Meter
  c : ℝ
  pos : 0 < c

variable {Y X q p} (wy : Budget Y) (wx : Budget X) (b : Spark g) (d : Dial)

/-- The test-form bounds required of a pairing at this pilot. -/
structure Safe (a : Pilot q p) (B : Form Y X q p) : Prop where
  row : ∀ w, B (q.orbit Y).z w = (p.orbit X).row w
  bound {y x} (fy : Fresh b.twin y) (fx : Fresh b x)
      {l k} (hl : q.Site l a.v) (hk : p.Site k a.v)
      {u w Ly Lx} (py : 0 < Ly) (px : 0 < Lx)
      (hy : wy.All q a.v (q.atLag l y) u Ly)
      (hx : wx.All p a.v (p.atLag k x) w Lx) :
    ‖B u w‖ ≤ d.c * Lx * Ly * d.m.rho a.v.r (q.atLag l y) (p.atLag k x)

/-- For each pair of distinct poles (in either order, roles Y X dictated by
order), can produce a test form. -/
def Test : Prop :=
  ∀ {q p : Pole g K} (a : Pilot q p), a.Valid b → a.Full Y X →
    ∃ B, Safe wy wx b d a B

/-- If a pilot detects in all test forms on a given pair of states
(in the original cut), so in the venue pairing used for transmission.
The states we'll use are `q.back Y ... u` and `p.z X ...`. -/
def Signal (a : Pilot q p) (u : (q.orbit Y).V) (w : (p.orbit X).V) : Prop :=
  ∀ B, Safe wy wx b d a B → Extreme.unitMass g.d / 2 < ‖B u w‖

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
