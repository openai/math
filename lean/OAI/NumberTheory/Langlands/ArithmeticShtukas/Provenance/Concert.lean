module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Billed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Whistle
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Timing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.StraightLag

/-!
# Movement credentials in the Hanger

Year junction for each procedure (moving and taking salary).
Ensemble with these junctions. Thus one can use these directly
as the criterion for pinning the movement arrows in the itinerary.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Supply _root_.Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g) (S : Finset Nat.Primes)


abbrev playing (z : Fin g.n → ZF W.T.K g.ι) :=
  pipe W.hall (W.gdress S (loose g)) (.id mainU)
    (fun _ => W.glook S (loose g))
    (fun _ _ => Hall.wspec (W.lock S) (g.start z))

variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (c : Multiplier)

abbrev recording :=
  pipe W.hall (W.gdress S (loose g)) schedule
    (fun j => W.visa d (width c j.1))
    (fun _ j => W.pspec S (loose g) (W.τ _) d hd (d.frobs (turns g j.1.1)))

structure Concert : Prop where
  moves (z : Fin g.n → ZF W.T.K g.ι) :
    Ensemble (playing W S z) (motors (W.traffic S (loose g)) z)
  reads :
    Ensemble (recording W S d hd c)
      (exposes d (W.Q d hd) (W.gHitch S (loose g) d hd) c)

variable {W S d} [RankQuotients.{0}]

theorem concert (h : W.Seal)
    (ss : g.S₀ ⊆ S) (out : d.p ∉ S) {p : Spark g} (q : p.Short) :
    Concert W S d hd c where
  moves z := whistle (h.weave S (loose g) (.id mainU) (fun _ => g.start z))
  reads := by
    have t := h.drive ss ((q.straight mainU (loose g) out).straight_lag (fresh_turns g))
    rw [Excursion.straight_drive] at t
    have f := h.probe d hd t ((width_far c).post padding)
    rw [← UFrame.Branch.trans_assoc] at f
    exact whistle f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
