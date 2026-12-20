module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Grid

/-!
# Public reports: the expanded index and its filters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

variable {c : Scale}

namespace Stage

variable (s : Stage c)

/-- Assignment of cells (within grids) to old blocks -/
def cell : s.Grid × s.Pos ≃ s.src.Block :=
  Fintype.equivOfCardEq (by oom)

/-- One cell score per cell of all grids -/
@[oom_inline] abbrev Report := s.Grid → s.Descriptor

@[oom_inline] abbrev Total :=
  Score (Nat.card s.Grid * (Nat.card s.Pos * s.cellM))
    (Nat.card s.Grid * (Nat.card s.Pos * s.cellP))

def total (a : s.Report) : s.Total :=
  aggregate (fun i => aggregate (a i))

/-- New representation index -/
@[oom_inline] abbrev Index (r : Rep s.src) := r.index.α × s.Report

lemma index_small (r : Rep s.src) : width (s.Index r) ≤ s.dst.bits := by oom

@[oom_hint] def cutLine := s.src.U / c.r0
@[oom_hint] def clipLine := 1024 * s.src.cap
@[oom_hint] def roomLine := 2 ^ ⌜50⌝ * s.src.U

def Pass (k : s.Total) : Prop :=
  ∀ i j, k.meter i j ≤ s.cutLine

/-- Meter cut and exponent clip. Removing unsafe terms will be
covered by `Near` error. -/
def Safe (k : s.Total) : Prop :=
  s.Pass k ∧ k.exp.val.natAbs ≤ s.clipLine

/-- Light visit allowance (across all grids) -/
def Light (k : s.Total) : Prop :=
  k.room.val * s.dst.hop ≤ s.roomLine

def Keep (k : s.Total) : Prop :=
  s.Safe k ∧ s.Light k

def Waste (k : s.Total) : Prop :=
  s.Safe k ∧ ¬ s.Light k

@[wire_rule] lemma total_gates : Gates s.total (c.T ^ 16) := by
  wire [total]; oom

@[wire_rule] lemma keep_gates : Gates s.Keep (c.T ^ 16) := by
  wire [Keep, Light, Safe, Pass]
  unfold Score.meter
  oom

@[oom_hint] def totalMass := Nat.card s.Grid * s.gridMass

end Stage

variable {π : c.Partition} {s : Stage c} {r : Rep s.src}

lemma total_exp_safe (p : Ticket s.src r.key) (k : s.Total) (h : s.Safe k) :
    (p.exp.val + k.exp.val).natAbs ≤ s.dst.cap := by oom [h.2]

namespace Spliced

variable (g : Spliced π s r)

/-- Product of grid coefficients -/
def product (p : Ticket s.src r.key) (a : s.Report) (x : Tape c) : ℚ :=
  ∏ i, g.coeff (a i) (fun j => (p.cmd (s.cell (i, j))).frame x)

/-- Expanded summand -/
def term (p : Ticket s.src r.key) (a : s.Report) (x : Tape c) : ℚ :=
  if p.ok then
    2 ^ (p.exp.val + (s.total a).exp.val) * g.product p a x
  else 0

/-- Part of the expansion selected by a condition on report total score.
`Keep` gives the next representation; `Waste` the discard. -/
def part (filter : s.Total → Prop) (x : Tape c) : ℚ :=
  ∑ i : s.Index r,
    if filter (s.total i.2) then g.term (r.issue i.1) i.2 x else 0

lemma splitSafe (x : Tape c) : g.part s.Safe x = g.part s.Keep x + g.part s.Waste x := by
  unfold part
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases l : s.Light (s.total i.2) <;> simp [Stage.Keep, Stage.Waste, l]

end Spliced
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
