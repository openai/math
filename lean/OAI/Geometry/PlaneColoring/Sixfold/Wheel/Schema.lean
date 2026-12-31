module

public import OAI.Geometry.PlaneColoring.Fan.Schema

/-!
# Wheel schema for the Sixfold exclusion

Consider a center where all six colors occur. Sample the inscribed hexagon at phases spanning
an interval of length less than π/3. Project to the same minimal blocker wherever observations
coincide. The left and right senses are encoded by false and true.

We don't require two sampled words at a phase to be different. Strengthen
`may` (letter can occur on a side) to exact definition from rail cluster
and projection within schema. Allow marking any phase(s) as ordinary or
regular.
-/

open OAI.Tactic

@[expose] public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel
open FiniteModel Fan Fan.Schema

/-- A potential blocker at center. -/
def letter (p : Mask) : Prop := 2 ≤ p.card ∧ p.card ≤ 3

/-- Symbols used for outward communication. -/
structure Data (s : Stage) extends Fan.Sig s where
  /-- Minimal blockers. -/
  eligible : s.Slot → Mask → Prop
  /-- Residue pairs. -/
  res : s.Slot → Mask → Prop
  /-- Sampled letter. -/
  pick : s.Slot → D → Bool → Mask → Prop
  /-- Color of sampled letter. -/
  here : s.Slot → D → Bool → C → Prop
  /-- Letter of a cluster word. -/
  may : s.Slot → D → Bool → Mask → Prop
  /-- Color unanimous over the possible letters. -/
  unanimous : s.Slot → D → Bool → C → Prop
  /-- Ordinary phase. -/
  ord : s.Slot → J → Prop
  /-- Regular phase. -/
  reg : s.Slot → J → Prop

structure DataRules {s : Stage} (x : Data s) : Prop where
  prev : Fan.Rules x.toSig

  six : s.All fun i => x.m i rootV 6

  ord_Y (d : D) (u : Bool) (c : C) : d.ok s.lot →
    s.All fun i => x.ord i d.j → x.Y i rootV d.even c → x.innerY i rootV (d.flip u).even c
  ord_H (d : D) (u : Bool) (c : C) : d.ok s.lot →
    s.All fun i => x.ord i d.j → x.H i rootV d.even c → x.innerH i rootV (d.flip u).even c
  ord_R (d : D) (p : Mask) : d.ok s.lot →
    s.All fun i => x.ord i d.j → x.E i rootV p → ¬ x.R i (rootV.step d) p

  reg_rail (d : D) (t u : Bool) (c : C) :
    s.All fun i => x.reg i d.j → x.railY i rootV d t c → x.railH i rootV d u c
  reg_junction (d : D) (t : Bool) (c : C) : d.ok s.lot →
    s.All fun i => x.reg i d.j → x.M i (rootV.step d) c → x.railH i rootV d t c

/-! Projection and sampling -/

structure Sample (s : Stage) extends Data s where
  target : s.Slot → Mask → Mask → Prop

def projects (p q : Mask) : Prop := letter p ∧ letter q ∧ q.subset p

structure SampleRules {s : Stage} (x : Sample s) : Prop where
  prev : DataRules x.toData

  minimal (p : Mask) :
    s.All fun i => ¬ x.eligible i p ↔ ¬ x.G i rootV p ∨
        ∃ q : Mask, (projects p q ∧ p ≠ q) ∧ x.G i rootV q

  target_total (p : Mask) :
    s.All fun i => x.G i rootV p ↔ ∃ q, projects p q ∧ x.target i p q
  target_unique (p q r : Mask) : q ≠ r →
    s.All fun i => x.target i p q → ¬ x.target i p r
  target_eligible (p q : Mask) :
    s.All fun i => x.target i p q → x.eligible i q
  target_self (p : Mask) :
    s.All fun i => x.eligible i p → x.target i p p

  may_exact (d : D) (t : Bool) (q : Mask) :
    s.All fun i => x.may i d t q ↔
        ∃ p, projects p q ∧ x.B i rootV d t p ∧ x.target i p q
  may_eligible (d : D) (t : Bool) (q : Mask) :
    s.All fun i => x.may i d t q → x.eligible i q
  unanimous_def (d : D) (t : Bool) (c : C) : c < 6 →
    s.All fun i => ¬ x.unanimous i d t c ↔
        ∃ q, (letter q ∧ ¬ q.has c) ∧ x.may i d t q
  unanimous_core (d : D) (t : Bool) (c : C) :
    s.All fun i => x.unanimous i d t c → x.railH i rootV d t c

  sample_pick (d : D) (t : Bool) (p q : Mask) :
    s.All fun i => x.target i p q → Exactly p (x.A i rootV d t) → x.pick i d t q
  pick_may (d : D) (t : Bool) (q : Mask) :
    s.All fun i => x.pick i d t q → x.may i d t q
  pick_total (d : D) (t : Bool) :
    s.All fun i => ∃ q, letter q ∧ x.pick i d t q

  here_def (d : D) (t : Bool) (c : C) : c < 6 →
    s.All fun i => x.here i d t c ↔ ∃ q, (letter q ∧ q.has c) ∧ x.pick i d t q
  here_neg (d : D) (t : Bool) (c : C) : c < 6 →
    s.All fun i => ¬ x.here i d t c ↔ ∃ q, (letter q ∧ ¬ q.has c) ∧ x.pick i d t q
  here_sub (d : D) (t : Bool) (c : C) :
    s.All fun i => x.here i d t c → x.A i rootV d t c

/-! Rim clauses. The ray from one neighbor of center to the next is a rotation by ±2
of the original direction (so still in the grid). The clauses are addressed starting
at that neighbor. -/

def step (d : D) (b : Bool) : D := if b then d.rot.rot else d.rotBack.rotBack

def rimNext (d : D) (b : Bool) : V := (rootV.step d).step (step d b)

structure Rim (s : Stage) extends Sample s where
  seen : s.Slot → D → Bool → Prop

structure RimRules {s : Stage} (x : Rim s) : Prop where
  prev : SampleRules x.toSample

  rim_hard (d : D) : d.ok s.lot → s.All fun i => x.hard i (rootV.step d)
  rim_two (d : D) : d.ok s.lot → s.All fun i => x.m i (rootV.step d) 2

  rim_core (d : D) (b : Bool) (c : C) : d.ok s.lot →
    s.All fun i =>
      x.railH i (rootV.step d) (step d b) false c →
      ¬ x.railH i (rootV.step d) (step d b) true c
  seen_def (d : D) (b : Bool) : d.ok s.lot →
    s.All fun i => x.seen i d b ↔
        (∃ p, letter p ∧ x.B i (rootV.step d) (step d b) false p) ∨
        ∃ p, letter p ∧ x.B i (rootV.step d) (step d b) true p
  seen_four (d : D) (b : Bool) : d.ok s.lot →
    s.All fun i => x.seen i d b → x.m i (rootV.step d) 4
  seen_three (d : D) (b : Bool) : d.ok s.lot →
    s.All fun i => x.seen i d b → x.m i (rimNext d b) 3
  unseen (d : D) (b : Bool) (a : C) : d.ok s.lot →
    s.All fun i => x.seen i d b ∨
      AnyOther a (fun c => x.M i (rimNext d b) c ∧ ¬ x.M i (rootV.step d) c)
  rim_shared (d : D) (b : Bool) (c : C) : d.ok s.lot →
    s.All fun i => x.M i (rootV.step d) c → x.M i (rimNext d b) c → x.m i (rimNext d b) 3

/-! The Band, Separation and Residue clauses. Order the two colors when grounding an undirected
pair. -/

structure Atoms (s : Stage) extends Rim s where
  /-- On the selected axis (projected samples). -/
  axis : s.Slot → D → Bool → C → Prop
  /-- Selector for separation. -/
  sep : s.Slot → C → C → D → Prop
  /-- Selector for binary beams. -/
  bin : s.Slot → C → C → D → Prop

structure Rules {s : Stage} (x : Atoms s) : Prop where
  prev : RimRules x.toRim

  band4 (p q r : Mask) :
      p.card = 2 → q.card = 2 → r.card = 2 → p.disj q → p.disj r → q.disj r →
    s.All fun i => x.E i rootV p → ¬ Bipartite q r (x.R i rootV)
  band_tame (a b c : C) : VPair a b → VPair a c → b ≠ c →
    s.All fun i =>
      x.E i rootV (pair a b) → x.G i rootV (pair a c) →
      (∀ d : C, (d < 6 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) → x.R i rootV (pair c d)) →
      x.tame i rootV c

  axis_def (d : D) (t : Bool) (c : C) :
    s.All fun i => x.axis i d t c ↔ x.here i d t c ∨ x.here i d.opp t c
  axis_res (d : D) (t : Bool) (p : Mask) : d.ok s.lot → p.card = 2 →
    s.All fun i => Contains (~~~p) (x.axis i d t) → x.res i p
  res_R (p : Mask) :
    s.All fun i => x.res i p → x.R i rootV p

  sep_some (a b : C) : VPair a b →
    s.All fun i => x.G i rootV (pair a b) → ∃ d : D, d.ok s.lot ∧ x.sep i a b d
  sep_a (a b : C) (d : D) :
    s.All fun i => x.sep i a b d → ¬ x.innerH i rootV d.gap.opp a
  sep_b (a b : C) (d : D) :
    s.All fun i => x.sep i a b d → ¬ x.innerH i rootV d.gap b
  sep_ya (a b : C) (d : D) :
    s.All fun i => x.sep i a b d → x.thru i rootV b → ¬ x.innerY i rootV d.gap.opp a
  sep_yb (a b : C) (d : D) :
    s.All fun i => x.sep i a b d → x.thru i rootV a → ¬ x.innerY i rootV d.gap b

  bin_some (a b : C) : VPair a b →
    s.All fun i => x.R i rootV (pair a b) → ∃ d : D, d.ok s.lot ∧ x.bin i a b d
  bin_a (a b : C) (d : D) :
    s.All fun i => x.bin i a b d → x.Y i rootV d.gap a
  bin_b (a b : C) (d : D) :
    s.All fun i => x.bin i a b d → x.Y i rootV d.gap.opp b
  bin_ha (a b : C) (d : D) :
    s.All fun i => x.bin i a b d → x.tame i rootV b → x.H i rootV d.gap a
  bin_hb (a b : C) (d : D) :
    s.All fun i => x.bin i a b d → x.tame i rootV a → x.H i rootV d.gap.opp b
  bin_res (a b : C) (d : D) (c : C) : c < 6 → c ≠ a → c ≠ b →
    s.All fun i => x.bin i a b d → x.res i (pair a b) →
      x.innerH i rootV d.gap c → ¬ x.innerH i rootV d.gap.opp c
