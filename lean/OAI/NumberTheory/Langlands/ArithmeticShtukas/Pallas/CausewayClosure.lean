module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Lodge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
public import OAI.NumberTheory.Langlands.LatticeModifications.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Concert
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Stroll
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Orangerie
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.EdgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Choir.Valid.AuthorEchoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.LibraryValid
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Closure.SailClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Pallas

variable [ScopeAPI W.T] [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Picard W.T.K] [HasDonors g W.T.K]
    [VelocityKit.{0}] [W.ConcertLaw]

attribute [local instance]
  haveKinematics'
  Author.Closure.jogKit
  rankQuotients

theorem strollReady : W.Stroll := by
  exact stroll W (fun _ S _ => g.edgeLaw S _)

variable [W.T.SecantLaws] [W.toAtrium.Physical]

theorem promenadeReady (ready : W.YearReady)
    (inc : ∀ d hd, (W.o d hd).Income (W.scope d hd)) :
    W.Promenade := by
  refine promenade W ready.treesTrue inc ?_ ?_ ready.guide (fun S _ _ _ => g.edgeLaw S _) ?_
  · -- Compare ../../LatticeModifications/Place/Lattice.
    intro w
    exact { toValid := W.bg.rep.valid _ _
            mul_iso := fun h _ => W.bg.rep.lib_mul_isIso _ h }
  · intro d hd
    exact ((W.toAtrium.calibrated d.p).choir d.eval).jobEcho
  · intro S _ s τ
    constructor
    intro I U e hd hs x h
    exact W.lane_spin τ hd hs h

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
