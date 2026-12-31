module

public import OAI.NumberTheory.Langlands.BlochKato.Script
public import OAI.NumberTheory.Langlands.BlochKato.Remote
public import OAI.NumberTheory.Langlands.BlochKato.Lottery

/-!
# Energy test plans (P9)

Instruments for SR/SW. An act makes a reference change on the surface; a plan
also allows independent lotteries for the horizontal and vertical axes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {X : Geo finiteKit} {A A' : Lab finiteKit} {R : Remote B X}

/-- A reference choice. Ordinary thermal readings and remote sites. -/
@[ext] structure Act (R : Remote B X) (A : Lab finiteKit) where
  s : Script B.D A
  rig : R.Refs A

instance : Zero (Act R A) := ⟨⟨0,0⟩⟩

@[simp] theorem Act.zero_s : (0 : Act R A).s = 0 := rfl
@[simp] theorem Act.zero_rig : (0 : Act R A).rig = 0 := rfl

/-- Validity of an act. -/
abbrev Act.Valid (m : Act R A) : Prop := m.s.Valid

/-- Independent lottery for ordinary axes. Relative readings and remote rig are fixed.
Fields `rel` and `axis` must contain *only* relative and axis scripts respectively. -/
structure Plan (R : Remote B X) (A : Lab finiteKit) where
  L : Bool → Lottery
  rel : Script B.D A
  axis : ∀ i, L i → Script B.D A
  rig : R.Refs A

/-- Deterministic plan. -/
@[instance_reducible] def Act.plan (m : Act R A) : Plan R A where
  L _ := .unit
  rel := m.s.relOnly
  axis i _ := m.s.axisOnly i
  rig := m.rig

instance : Zero (Plan R A) := ⟨(0 : Act R A).plan⟩

namespace Plan

variable (P : Plan R A)

/-- Joint lottery. -/
@[instance_reducible] def both : Lottery := (P.L false).prod (P.L true)

def key (i : Bool) (k : P.both) : P.L i :=
  match i with
  | false => k.1
  | true => k.2

/-- The individual act for a lottery outcome. -/
def cell (k : P.both) : Act R A where
  s := P.rel + P.axis false k.1 + P.axis true k.2
  rig := P.rig

structure Valid : Prop where
  rel : P.rel.Valid
  axis i k : (P.axis i k).Valid
  relOnly : P.rel.relOnly = P.rel
  axisOnly i k : (P.axis i k).axisOnly i = P.axis i k

@[simp] theorem both_key (i : Bool) (f : P.L i → ℝ) :
    P.both.avg (fun k => f (P.key i k)) = (P.L i).avg f := by
  unfold both
  rw [Lottery.prod_avg]
  cases i <;> simp [key]

@[simp] theorem cell_rig (k) : (P.cell k).rig = P.rig := rfl

end Plan

@[simp] theorem Act.plan_rel (m : Act R A) : m.plan.rel = m.s.relOnly := rfl
@[simp] theorem Act.plan_axis (m : Act R A) (i k) : m.plan.axis i k = m.s.axisOnly i := rfl
@[simp] theorem Act.plan_rig (m : Act R A) : m.plan.rig = m.rig := rfl

@[simp] theorem Act.plan_cell (m : Act R A) (k) : m.plan.cell k = m := by
  refine Act.ext ?_ rfl
  funext a b
  exact B.decomp false (m.s a b)

end OAI.NumberTheory.Langlands.BlochKato
