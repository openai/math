module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Recognized.License
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Inspect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Consulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Reel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Shoot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat

/-!
# Inspect at actual sites for salary

For any approved desk in the salary itinerary, inspection at
the very positive cuts of its campaign records.
Like rank trial success, this covers simultaneously all positive
words of a design, for almost every design. Unlike rank trial success,
this works with no lag through the microscope trial: here we measure
at actual venues.

Crucially, the trial is allowed to go through a trajectory of venues:
such is the case with a measuring tempo reaching all the way from
a rank year to a padded actual visit. Also covers stills.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open ArithmeticIntersections

open LatticeModifications Supply AssayRun Rush Provenance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

variable {W : Agora g} {d : Donor W.T.K} {hd : d.p ∉ g.S₀} {x : Spark g}

lemma salary_fitting (hx : x.Short) {I : Type} {U : UFrame I} {a : I → Take} :
    Terrain.Fitting U x.face (terrain (W.Q d hd) x ∘ a) := by
  apply Config.plainLag_fitting
  · exact .of_forall fun _ _ => Int.natCast_nonneg _
  · exact fun c _ =>
      ⟨_, (hx.short c).range.mono (Lists.half_le_log d.p.property.one_lt), tendsto_const_nhds⟩

/-- Any desk on actual terrain for salary. -/
lemma inspect (w : Recognized W.toPallas) (hx : x.Short)
    {I : Type} {U : UFrame I} {a : I → Take}
    {r : Deck U} {m : ((W.Q d hd).script.theme I).Records}
    (hr : r.Under x.face)
    (ok : ((W.Q d hd).film.patch (terrain (W.Q d hd) x ∘ a)).OK r m) :
    ∀ᶠ i in U.f, Inspected (W.o d hd) (design r i) x.face (terrain (W.Q d hd) x ∘ a)
      m.plan := by
  apply unary (w.income d hd) (by rw [x.slots, Finset.card_singleton]) hr ok.toOK
  apply Terrain.Fitting.seasonIn
  exact salary_fitting hx

lemma inspect_shoot (w : Recognized W.toPallas) (hx : x.Short)
    {t : Tempo batch} {r : Deck batch} {m : ((W.Q d hd).script.theme Provenance.Run).Records}
    (h : shootRoll (W.Q d hd).film takes t x.face (terrain (W.Q d hd) x) r m) :
    ∀ᶠ i in batch.f, Inspected (W.o d hd) (design r i) x.face
      (terrain (W.Q d hd) x ∘ Sigma.fst) m.plan :=
  inspect w hx h.1 h.2.2

lemma inspect_still (w : Recognized W.toPallas) (hx : x.Short)
    {a : Take}
    (h : Provenance.Still (W.Q d hd).film x.face (terrain (W.Q d hd) x a)) :
    let u := (W.Q d hd).film.pad x.face (terrain (W.Q d hd) x a)
    ∀ᶠ i in Rush.frame.f, Inspected (W.o d hd) (design {u.card} i)
      x.face (fun _ => terrain (W.Q d hd) x a) u.data.plan := by
  intro u
  refine inspect (a := fun _ => a) w hx ?_ h
  exact ⟨Deck.valid_singleton _ (tempo_valid standardLaw.main_valid), Finset.singleton_nonempty _,
    by simpa only [Finset.mem_singleton, forall_eq] using! x.nonempty,
    by simpa only [Finset.mem_singleton, forall_eq] using! (show x.face ⊆ x.face from le_rfl)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
