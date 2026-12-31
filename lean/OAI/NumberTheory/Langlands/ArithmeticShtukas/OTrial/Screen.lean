module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Rank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Market
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Timing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.WindOps

/-!
# Through an exposure

Rank assay through exactly the salary Shoot schedule, with representative
the exposed plan. Runs through any such Shot (at plan level), at a.e.
rank-design. So one is eligible for the actual salary assays to count
as the rank assays, even through arbitrarily varying width after lag,
and to read back RR of the rank cut from there.

'Varying width' as always via the Verdict. The lag prescription is
the salary one; the rank's authentication is not restricted to
these lag prescriptions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun Provenance
open Filter _root_.Topology
variable {F : Type} [Field F] [NumberField F] {g : Config F}

/-- Salary lag sweep: through the actual schedule. -/
def reelSweep (g : Config F) : Sweep MainIdx (loose g).Packet :=
  ⟨Provenance.Run, schedule.over, fun _ j => turns g j.1.1⟩

theorem reelSweep_escapes (U) : (reelSweep g).Escapes U :=
  Eventually.of_forall (((fresh_turns g).trans (Draw.after _)).trans padding)

variable
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

variable (W : Hanger g)
  (S : Finset Nat.Primes) (p : Spark g)
  (d : Donor W.T.K) (hd : d.p ∉ g.S₀)
  (m : ((W.G S (loose g)).script.theme MainIdx).Records)
  (n : ((W.Q d hd).script.theme Provenance.Run).Records)

/-- Probe run at the schedule. -/
abbrev screen :=
  direct W.toPallas S (W.τ (loose g)) (p.ramp MainIdx)
    (Excursion.straight g (loose g) MainIdx d) hd (reelSweep g)


omit [Reamp] in
lemma screen_site (i : MainIdx) (j : Provenance.Run) :
    (screen W S p d hd).site ⟨i,j⟩ = terrain (W.Q d hd) p j.1 := by
  have e : (Excursion.straight g (loose g) MainIdx d).hues (p.ramp MainIdx) = _ :=
    Config.relagRamp_one
  exact congrArg
    (fun (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock MainIdx) =>
      g.plainLag (W.scope d hd) (turns g j.1.1 ∘ (loose g).pack) (x.colors i)) e

/-- Premise at an exposure: passive specialization success on these plans. -/
def Exposed :=
  ∀ᶠ i in mainU.f, ∀ A, A ⊆ (m i).tray.sigils →
    Tendsto (fun j : Provenance.Run => dist
      ((W.pspec S (loose g) (W.τ _) d hd (d.frobs (turns g j.1.1))).sp (m.plan i A))
      (n.plan j A)) (schedule.over i).f (𝓝 0)

/-- Lag verdicts available, *and* allow these particular representatives. -/
structure Screening (L : Loupe MainIdx) : Prop where
  run : ∃ t, LagRun L p.face (screen W S p d hd) t m.plan
  takes (A : Badges) (sub : A ⊆ L.pool) :
    (screen W S p d hd).Takes (w := L.letters A) L.frame
      (fun i => m.plan i (L.letters A i))
      (fun x => n.plan x.2 (L.letters A x.1))


variable {W S p d hd m n} [RankQuotients.{0}]

theorem screening {r : Deck mainU}
    (w : Recognized W.toPallas) (q : p.Short) (hS : g.S₀ ⊆ S)
    (out : d.p ∉ S)
    (ready : rankRoll (W.G S (loose g)) (p.palette mainU) r m)
    (h : Exposed W S d hd m n) :
    ∀ᶠ a in mainU.f, Screening W S p d hd m n (design r a) := by
  filter_upwards [rank w hS ready,market_rank ready,
      r.epoch.eventually_iff.mp h] with a suc market x
  refine ⟨suc.run (q.straight _ _ out) _ (reelSweep_escapes _), ?_⟩
  intro A sub
  apply (takes_iff ..).mpr
  filter_upwards [market,x] with i mi xi
  have v := xi ((design r a).letters A i) (by
    rw [Tray.sigils,mi.badges,mi.zoom]
    exact Badges.withZoom_mono sub)
  refine v.congr' (Eventually.of_forall fun j => ?_)
  have e : (Excursion.straight g (loose g) MainIdx d).roll i ((reelSweep g).turns i j) =
      d.frobs (turns g j.1.1) := one_mul _
  simp only [exactCut,e]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
