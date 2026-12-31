module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Promenade
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sway
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Buoy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Scan

/-!
# Passport from Promenade
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas

open ArithmeticIntersections

open LatticeModifications WireSys Hall Supply Tender

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Pallas g} [VelocityKit.{0}]

variable (pr : W.Promenade)
include pr

lemma Promenade.laneTest : W.LaneTest W.grove := by
  intro I U S s τ ok e hd hs x r h A z rate p
  exact pr.gpass ok τ h rate

lemma Promenade.giveTest : W.GiveTest W.grove := by
  intro I U S s τ ok T _ _ μ e hd hs x r h A z rate p
  exact pr.give ok τ h rate

lemma Promenade.passport
    [ScopeAPI W.T] [W.T.SecantLaws] [RankQuotients.{0}] [HasDonors g W.T.K]
    (sway : W.Breeze) :
    W.Passport W.grove :=
  passport_of_test pr.laneTest sway

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
