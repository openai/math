module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Problem.GetStart

/-!
# Initial transport for assembly
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject Filter
open scoped Classical

namespace BSD.P2.Primary

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count SharedCat


namespace Problem

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Start (p : Problem ι) (a : Addenda) (r : Option Level → ℝ) where
  reg : ℕ → Register p
  grows : Tendsto (fun n ↦ (reg n).F) atTop atTop
  tests (n) : a.tests r (reg n).world (reg n).coords p.W
  u : Ultrafilter ℕ
  le : (u : Filter ℕ) ≤ atTop
  Y : Type
  [lat : CompleteLattice Y]
  [met : MetricSpace Y]
  [ll : LengthLattice Y]
  [cp : CompleteSpace Y]
  tr : Transport u (fun n ↦ (reg n).L) Y
  support : a.support (fun n ↦ (reg n).world) (fun n ↦ (reg n).coords) p.W u Y tr
  jet (i x) : tr.Rec (fun n ↦ (reg n).jet i x)
  anchor {d : Pole} (h : d.IsAnchor) (hd : 0 < d) : tr.Rec (fun n ↦ (reg n).depth d)

attribute [instance] Start.lat Start.met Start.ll Start.cp

theorem start [Nonempty ι] (p : Problem ι) (hp : ∀ i, (p.P i).Fit)
    (a : Addenda) (r : Option Level → ℝ) (hr : 0 ≤ r) (h : a.At r p.W) :
    Nonempty (Start p a r) := by
    obtain ⟨reg,grows,tests,u,le,Y,lat,met,ll,cp,tr,support,jet,anchor⟩ :=
      kickoff p hp a r hr h
    exact ⟨{ reg := reg, grows := grows, tests := tests, u := u, le := le, Y := Y, tr := tr,
             support := support, jet := jet, anchor := anchor }⟩

end Problem
end BSD.P2.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
