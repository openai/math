module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverApprox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCatalog

/-!
# Assembler plots of the ribbons (interior)

The assembler `Album` uses tapes individually; `Reel` packages plots of the whole
layout and ribbon fields for use in coupling. `Reel.Full`: actual solutions
(in the plotted `Graph` sense) on each tape. `p` is the common base parameter,
`R` the common slow derivative rate; `pc` the parameter costs (as function of
lens and time). `On` records coverage via a tape at the base.

Bounds: `Ledger`, `ReelAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon ER Wedge
variable [Epoch]

/-- Spool at a given working rate. -/
def roll (R : ℋ ℝ) : Spool := ⟨R, stripe⟩

/-- A plot of the tubes and ribbon fields. Each lens (including echo)
may have its own plot of the host (Loom), its own parameter budgets.
All plotted at a common rate. Used for coherence of the nonlinear solver,
retarded responses and cutting. -/
structure Reel (n : ℕ) where
  p : ℋ (X n)
  R : ℋ ℝ
  L : ℋ (Kit.Lens → X n → Loom)
  pc : ℋ (Kit.Lens → ℝ → X n)
  seed : ℋ (Kit.Lens → X n → Seed)
  inc : ℋ (Kit.Lens → X n → Incoming)
  Q : ℋ (Kit.Lens → X n → Fields)

namespace Reel
variable {n : ℕ} (r : Reel n)

def reed (i : ℋ Kit.Lens) : Reed n := ⟨r.L i, r.p, r.R, r.pc i⟩
def test (i : ℋ Kit.Lens) := (r.reed i).test (rail i)

def tube : ℋ (Kit.Lens → X n → Tube) :=
  fun i q => (rail i).build (r.L i q) (r.seed i q)

def tubes : ℋ (X n → Kit.Lens → Tube) := fun q i => r.tube i q

/-- Eulerian ribbon assembly (total addition). -/
def waves : ℋ (X n → TenF) :=
  fun q => album.waves (r.tubes q) (fun i => r.Q i q) 0

/-- Eulerian forcing assembly. -/
def noise : ℋ (X n → TenF) :=
  fun q => album.noise (r.tubes q) (fun i => r.Q i q)

structure Valid : Prop where
  count : n ≤ 2
  cap : Ev (RI ≤ r.R ∧ r.R ≤ RSolver)
  inner {i : ℋ Kit.Lens} : Ev i.Ok → (r.reed i).Inner (rail i)
  seed {i : ℋ Kit.Lens} : Ev i.Ok → (r.reed i).Loaded (rail i) (r.seed i)

/-- A reel ready for field selection. -/
structure Ready : Prop extends r.Valid where
  inc {i : ℋ Kit.Lens} : Ev i.Ok → (r.test i).IncomingOK r.p (r.inc i)

/-- A solution (for each ribbon). -/
structure Full : Prop extends r.Ready where
  graph {i : ℋ Kit.Lens} :
    Ev i.Ok → (r.test i).Graph r.p (r.tube i) (r.inc i) (r.Q i)

/-- Tape coverage of Eulerian point `x`, by lens `i`, at tube label `y`. -/
structure On (i : ℋ Kit.Lens) (y x : ℋ (X 4)) : Prop where
  ok : Ev i.Ok
  box : Ev (y ∈ (album i).box)
  place : Ev (album.place (r.tubes r.p) i y = x)

/-- The covered region is the zone. -/
theorem cover_iff {x : ℋ (X 4)} :
    Ev (x ∈ album.zone (r.tubes r.p)) ↔ ∃ i y, r.On i y x := by
  simp only [Album.zone, Set.mem_iUnion, Album.foot, Set.mem_image, exists_prop,
    Ev.exists_iff, Ev.and_iff]
  exact ⟨fun ⟨i, a, y, b, e⟩ => ⟨i, y, a, b, e⟩, fun ⟨i, y, a, b, e⟩ => ⟨i, a, y, b, e⟩⟩

variable {r}

/-- Anywhere on the tape is within the test domain. -/
theorem On.test_in {i : ℋ Kit.Lens} {y x : ℋ (X 4)} (t : r.On i y x) :
    (r.test i).In y :=
  ⟨t.box.mono fun b => b.1, 0, by simpa using! t.box.mono fun b => b.2⟩

end Reel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
