module

public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Calibration.Move
public import OAI.NumberTheory.Beal.Rate
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

/-- A calibration snapshot with past data and a current band. The index
`A` carries the other tensor factors (outside the current level). -/
structure State (s : Input K) (q : ℕ) (A : Type) where
  P : Packet K q (A × Letter s.m)
  /-- Priming basis on the A-index. -/
  B : Matrix A A (𝓞 K)
  /-- Basal tap depths. -/
  d : A → ℝ
  /-- Priming marker slots, the same for all letters in the current factor. -/
  old : A → Multiset (Slot K)
  /-- Frequency scale for current level: markers generating jets on κ times
  the spectral band. This will be the thermal coefficient in synthesis. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- Marker depth. -/
  top : ℝ

variable {s : Input K}

/-- Current slots assign marker τ to the `slot τ` row in the first block
of packets ("X"). -/
def currentSlots (s : Input K) (D : Band) (i : Letter s.m) : Multiset (Slot K) :=
  (Finset.univ.filter (fun τ => i = .inl (.inl (s.slot τ)))).val.map fun τ => ⟨τ, D⟩

namespace State

variable {q : ℕ} {A : Type} (S : State s q A)

/-- Current band (target, actual frequencies). -/
def band : Band := s.band.scale S.κ S.κ_pos

def oldSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  S.old j.1

def newSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  currentSlots s S.band j.2

variable [Fintype A]

/-- Normalize system costs by the output sector mass times batch size
times #A. Costs for different letters are summed, not averaged. -/
def denom : ℝ := S.P.angle.ω * q * Fintype.card A

def oldMarks : Test K S.P.env :=
  S.P.markers S.oldSlots S.top

def newMarks : Test K S.P.env :=
  S.P.markers S.newSlots S.top

def marks : Test K S.P.env :=
  S.oldMarks + S.newMarks

/-- Exact taps after priming basis and current move. -/
def taps (a : Act K s.m) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun j => S.d j.1 + a.h j.2)

/-- Reserve after priming basis and current move. -/
def reserve (a : Act K s.m) (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m

/-- Capacity increment from the exact taps to the reserve, in system
normalization (assuming H above all depths). -/
def resCost (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  𝔼 x : A, ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * log m)

/-- Mean number of old markers per packet per leaf. -/
def h : ℝ := 𝔼 x : A, (Multiset.card (S.old x) : ℝ)

/-- Average X packet width (we impose agreement across X letters). -/
def width : ℝ :=
  𝔼 x : A, (S.P.leaf (x, .inl (.inr 0))).width

/-- Budget for all markers, ignoring leaf band enlargement, normalized. -/
def budget : ℝ :=
  2 * s.band.len * S.top *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

/-- Effective coefficient per depth, after old-slot corrections. -/
def b : ℝ :=
  2 * Module.finrank ℚ K * S.width - 2 * s.band.len * S.h

/-- Scale conditions also useful in calibration itself. -/
structure Regular (g : Rate) (ε : ℝ) : Prop where
  d_bounds (x : A) : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le (i) : (S.P.leaf i).width ≤ g.r 510000
  width_flat (x : A) (i j : Coord s.m) :
    (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j)).width
  shaped (i) : (S.P.leaf i).Shaped ε
  count (x : A) : Multiset.card (S.old x) ≤ g.n 12000
  len (x : A) (z : Slot K) : z ∈ S.old x → z.band.len = s.band.len
  freq (x : A) (z : Slot K) : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000))

end State

end OAI.NumberTheory.Beal.Calibration
