module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.WeightConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Afterglow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTIssueAPI.IssueAPI

import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BasisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.IssueClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.UniformClosure
import OAI.NumberTheory.Langlands.LatticeModifications.AfterglowClosure

/-!
# Staff: WT activation at concrete wages

Open scope `Staff` at concrete activations, especially for
rosters of arcs. Thus in addition to scopes `AG.Concrete` and
`LatticeModifications.Concrete` (usual data instances). Closure module.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff

open LatticeModifications Wall
open scoped AG.Concrete Concrete

theorem valid : J.HaveValid := by
  exact J.haveValid

attribute [scoped instance] valid

theorem proper (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [IsAlgClosed k] (n : ℕ) (E : Type) [Finite E] :
    MarkProper p k n E := by
  exact Concrete.activateMarkProper ..

attribute [scoped instance] proper

theorem reel (R : Roster) : ReelBase R := by
  obtain ⟨_,_,h,-⟩ := Closure.wt_basis R
  exact h

attribute [scoped instance] reel

theorem staff (R : Roster) [Subsingleton R.I] :
    WTBasicAPI R ∧ WTCoarsenAPI R ∧ WTUniformAPI R ∧ WTInjectAPI R ∧ WTIssueAPI R := by
  obtain ⟨_,_,_,_valid,-⟩ := Closure.wt_basis R
  exact ⟨Closure.wt_basic R, inferInstance, Closure.wt_uniform R,
    Closure.wt_inject R, Closure.wt_issue R⟩

variable (R : Roster) [Subsingleton R.I]

scoped instance : WTBasicAPI R := (staff R).1

scoped instance : WTCoarsenAPI R := (staff R).2.1

scoped instance : WTUniformAPI R := (staff R).2.2.1

scoped instance : WTInjectAPI R := (staff R).2.2.2.1

scoped instance : WTIssueAPI R := (staff R).2.2.2.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
