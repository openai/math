module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEvent
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds

/-! # Placement of carrier phases and length cutoff (Far.1)

This file sits privately behind
Far.Installed. Phases and supports here; also choose the infinite
cutoff `Nword` (here `cutoff`) under no hypotheses: via saturation,
make it grow slowly enough to inherit tests at standard length.
Later files apply this after verifying tests. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Placement

set_option autoImplicit false

open scoped Sat.Tactic

open Far

variable [Epoch]

section
variable [Cur]

def birth (v : Vertex) (i : ℤ) (p : Port) : ℤ :=
  if v = p.birth then i else i - board.shift p

def localTube (v : Vertex) (i : ℤ) (p : Port) : Duct :=
  duct p (birth v i p)

def tube (v : Vertex) (i : ℤ) (a : Addr) : Duct :=
  localTube v i (board.ofSlot v a)

def moment (v : Vertex) (i : ℤ) (w : Word) (x : X 4) : X 4 :=
  eval (fun a => (tube v i a).cov x) w

def form (v : Vertex) (i : ℤ) (w : Word) (x : X 4) : ℝ :=
  eval (fun a => K.val * (tube v i a).phase x) w

/-- Signal phase near one occurrence of a charge. -/
def raw (q : Charge) (i : ℤ) (x : X 4) : ℝ :=
  match q with
  | .lf => 0
  | .harm p n => n * (K.val * (duct p i).phase x)
  | .mixed v w => form v i w x

/-- Clock interval on which to center the width-neighborhood of a
track. Includes a stop buffer to get width support on the whole cell
aperture, including its collar beyond the stopping cut. -/
def times (d : Duct) : Set ℝ :=
  Set.Icc d.birth (d.stop + H.val ^ (-0.998 : ℝ))

def ray (d : Duct) : Set (X 4) :=
  (fun t => d.emb (X.cons t 0)) '' times d

def core (q : Charge) (i : ℤ) : Set (X 4) :=
  match q with
  | .lf => Set.univ
  | .harm p _ => ray (duct p i)
  | .mixed v _ => {event v i}

def zone (q : Charge) : Set (X 4) := ⋃ i, core q i

def radius (q : Charge) (x : X 4) : ℝ :=
  H.val * Metric.infDist x (zone q)

def buffer : ℝ := H.val ^ (-0.9998 : ℝ)

def mask (q : Charge) : X 4 → ℝ :=
  fog (zone q) buffer

def phase (q : Charge) (x : X 4) : ℝ :=
  ∑' i, fog (core q i) (3 * buffer) x * raw q i x

def square (v : Vertex) (i : ℤ) (w : Word) (x : X 4) : ℝ :=
  (ER.tensor g0 x).inv.bil (moment v i w x) (moment v i w x)

end

/-- Geometry tests through a cutoff. -/
def nullGap (N : ℋ ℕ) : Prop :=
  ∀ (v : ℋ Vertex) (i : ℋ ℤ) (w : ℋ Word) (x : ℋ (X 4)),
    Ev (board.HasVertex v) → Ev (w.support ⊆ board.slots v) →
    Ev (mass w ≤ 3 * N) →
    Ev (‖x - event v i‖ ≤ H.val ^ (-0.997 : ℝ)) →
    (Ev ((book.recipe v).Mixed w) → K.Lo 0 (square v i w x)) ∧
    (Ev ((book.recipe v).proj w ≠ 0) → K.Lo 0 (moment v i w x))

/- Variants of `PairStep`, `FiltersAt`, `Filters`: one cutoff in place
of testing at every standard length. -/

def pair (N : ℋ ℕ) (p q : ℋ Port) : Prop :=
  PairGapAt K N (book q.gate) (board.slots (.gate q.gate))
    (optic.labels q.gate) (board.dst p).label q.label

structure filterAt (N : ℋ ℕ) (p q r s : ℋ Port) : Prop where
  pq : pair N p q
  qr : pair N q r
  rs : pair N r s
  transv : K.Lo 0 (triple board optic p q r s).det
  thick : Ev (board.thick q = true ∧ board.thick r = true ∧ board.thick s = false)

def filterGap (d : ℕ) (N : ℋ ℕ) : Prop :=
  ∀ p : ℋ (ℕ → Port), Ev (WirePath board p d) →
    ∃ i : Fin (d - 3), filterAt N (p i) (p (i.val + 1)) (p (i.val + 2)) (p (i.val + 3))

def card (N : ℋ ℕ) : Prop :=
  K.Bd 0 (Nat.cast (R := ℝ) (Charge.bank board book N).card)

/-- Specifications of a candidate word cutoff. -/
structure Good (N : ℋ ℕ) : Prop where
  small : K.Bd 0 (Nat.cast (R := ℝ) N)
  null : (∀ n : ℕ, nullGap n) → nullGap N
  filter (d : ℕ) : (∀ n : ℕ, filterGap d n) → filterGap d N
  count : (∀ n : ℕ, card n) → card N

lemma good_const (n : ℕ) : Good n :=
  ⟨K.const_bd _, fun h => h n, fun _ h => h n, fun h => h n⟩

lemma exists_cutoff : ∃ N : ℋ ℕ, ∀ i : ℕ, Good N ∧ Ev (i ≤ N) := by
  refine Sat.compact_nat (P := fun i (N : ℋ ℕ) => Good N ∧ Ev (i ≤ N))
    (fun _ => by sati) ?_
  exact fun n => ⟨n, fun _ h => ⟨good_const n, by evt []; exact h⟩⟩

def cutoff : ℋ ℕ := exists_cutoff.choose

lemma cutoff_infinite (n : ℕ) : Ev (n ≤ cutoff) :=
  (exists_cutoff.choose_spec n).2

lemma cutoff_good : Good cutoff :=
  (exists_cutoff.choose_spec 0).1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Placement
