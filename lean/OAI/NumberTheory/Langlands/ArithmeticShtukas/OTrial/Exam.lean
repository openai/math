module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Success
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial.Recognized.License
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Mend
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wind
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Tender.Ripe.ReadyLot
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CascadeMore

/-!
# Sweep lanes
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open LatticeModifications Supply
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

variable {S : Finset Nat.Primes}
    (W : Pallas g)
    (τ : Hall.Fold W.T s.Axis)
    {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
    {e : Excursion g W.T.K s I} (hd : e.d.p ∉ g.S₀) {k : Sweep I s.Packet}
    {u : UFrame I}

lemma fitting (he : e.Eligible S u x) (hk : k.Escapes u) :
    Terrain.Fitting ((direct W S τ x e hd k).during u) x.shape (direct W S τ x e hd k).site := by
  let r := direct W S τ x e hd k
  apply Config.plainLag_fitting (W.scope e.d hd)
    (k := fun j : r.Log => k.turns j.1 j.2 ∘ s.pack)
    (X := fun j => (e.hues x).colors j.1)
  · exact hk.mono fun _ hi => hi.eventually_nonneg.mono fun _ hj _ => hj _
  · intro a ha
    obtain ⟨t,ht,hr⟩ := he.all a ha
    exact ⟨t,hr,ht.comp (r.down u).tendsto⟩

theorem lane [W.T.SecantLaws] [RankQuotients.{0}]
    (he : e.Eligible S u x) (hk : k.Escapes u) :
    Hall.Lane W u e hd he.ok.prime (.id _) x (direct W S τ x e hd k) := by
  exact W.lane_race τ hd he.ok.prime he
    (hk.mono fun _ h => ⟨h,.of_forall fun _ => ⟨rfl,rfl⟩⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

/-!
## Exam implies success
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

variable [VelocityKit.{0}] [RankQuotients.{0}] {W : Pallas g} {S : Finset Nat.Primes}
    {τ : Hall.Fold W.T s.Axis}
    {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}
    {p : I → (W.bg.script g.setup (W.gsys S s)).Plan}

lemma success_of_exam (w : Recognized W) (hS : g.S₀ ⊆ S)
    {L : Loupe I} (cal : L.Calibrated x.shape)
    (ex : L.Exam (Tender.agendas ((W.grove S s τ).purse x)) p) :
    Success W S hS τ x p L where
  calibrated := cal
  run {e} he k hk := by
    have := w.secant
    have hd : e.d.p ∉ g.S₀ := fun h => he.ok.prime (hS h)
    have fit := fitting W τ hd he hk
    obtain ⟨t,tf,cl⟩ := fit.limit
    refine ⟨t, lagRun (w.income _ _) cal cl tf fit.fits ex ?_ ?_⟩
    · exact (lane W τ hd he hk).good.mono (fun _ h => h.1)
    · exact fun _ _ rate _ => (w.promenade.gpass hS τ (lane W τ hd he hk) rate).mp


lemma success_deck (w : Recognized W) (hS : g.S₀ ⊆ S)
    {u : UFrame I} {d : Deck u} (hd : d.Under x.shape)
    (ok : Agenda.OK (Tender.agendas ((W.grove S s τ).purse x)) d p) :
    ∀ᶠ i in u.f, Success W S hS τ x p (design d i) := by
  filter_upwards [calibrated hd, exam hd.valid hd.nonempty ok]
    with i cal ex using success_of_exam w hS cal ex

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

/-!
## Trial on arbitrary additional pools
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open LatticeModifications Supply AssayRun
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    {s : Stage g.d.N} {I : Type}

open Tender
variable [VelocityKit.{0}] [RankQuotients.{0}] {W : Pallas g}
    {S : Finset Nat.Primes} {τ : Hall.Fold W.T s.Axis}
    {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock MainIdx}
    {d : Deck mainU}
    {p : MainIdx → (W.bg.script g.setup (W.gsys S s)).Plan}

/-- The **same** mended plan
(giving `p` on the old tray, `mend_agree`) works on any additional pool,
for single-zoom trials. No need for a different plan at each pool! -/
lemma extra (w : Recognized W) (hS : g.S₀ ⊆ S)
    (hx : g.Variegated s mainU x)
    (cal : BaseCalendar d)
    (ok : Agenda.OK (agendas ((W.grove S s τ).purse x)) d p) :
    ∀ᶠ t in Draft.frame.f, ∀ A, Spaced x.shape A →
      Success W S hS τ x
        (mend (agendas ((W.grove S s τ).purse x)) d p)
        (bench t A) := by
  let p' := mend (agendas ((W.grove S s τ).purse x)) d p
  suffices h : ∀ᶠ i in mainU.f, ∀ A, Spaced x.shape A →
      Success W S hS τ x p' (bench i.1 A) by
    change (∀ᶠ t in Draft.frame.f, ∀ᶠ _ in UFrame.omega.f, ∀ A,
      Spaced x.shape A → Success W S hS τ x p' (bench t A)) at h
    simpa only [eventually_const] using h
  have c := ok.checks _ (by rfl) cal.nonempty
  rw [cal.epoch] at c

  filter_upwards [c, Variegated.cascade_packet hx mainMid.cascade] with i hi hxi A hA
  have h := hA.calibrated i.1
  apply success_of_exam w hS h
  refine mend_exam _ hi (fun _ _ => bench_snd i.1 A) ?_
  exact (w.promenade.gripe hS τ hxi).works_on (h.on (by exact fun _ a => a))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
