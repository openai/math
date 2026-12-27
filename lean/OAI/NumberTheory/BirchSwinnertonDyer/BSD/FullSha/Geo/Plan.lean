module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

/-!
# Ferry plan

Bundle up packet data with marker coefficients.
A match at a finite place prescribes a dial shift at each marker value.
It is the negative of the weighted sum of the coarse and fine endpoint
labels. The ferry approximately implements this shift on the signal.
For existence of a ferry, see
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.eventually_ready`.
-/

variable {k : Knob} {s : Stage k} {K : Level} {Y : Type}

/-- A coarse term, many terms using the same fine packet, marker coefficients. -/
structure Plan (b : BinGame s K Y) (α : Type) where
  O : Type
  C : Type
  J : Type
  [finiteJ : Fintype J]
  count : (Fintype.card J : ℝ) ≤ s.P ^ (k.u : ℝ)
  fine : Packet .fine b O
  coarse : Packet .coarse b C
  β : J → α → Fin s.r
  γ : α → Fin s.r

attribute [instance] Plan.finiteJ

namespace Plan

variable {b : BinGame s K Y} {α : Type} (p : Plan b α)

/-- One option per term. -/
abbrev Tuple := p.C × (p.J → p.O)

variable [AddCommGroup Y]

/-- Coarse option unchanged and all fine options walk with *common* π. -/
def Walk (v : FPlace K) (κ : ℝ) (x y : p.Tuple) : Prop :=
  x.1 = y.1 ∧ ∃ q : Request b, q.v = v ∧ q.κ = κ ∧
    ∀ j, p.fine.Walk q (x.2 j) (y.2 j)

/-- At this finite place, matches endpoints prescribing the shift `f`. -/
def Match (v : FPlace K) (x : p.Tuple) (f : α → Y) : Prop :=
  ∃ (c : p.C) (o : p.J → p.O) (ee : Y) (e : p.J → Y),
    p.coarse.Skips v x.1 c ∧
    p.Walk v s.P x (x.1, o) ∧
    p.coarse.Endpt c ee ∧
    (∀ j, p.fine.Endpt (o j) (e j)) ∧
    ∀ m, f m = - ((p.γ m).val • ee + ∑ j, (p.β j m).val • (e j))

end Plan

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
