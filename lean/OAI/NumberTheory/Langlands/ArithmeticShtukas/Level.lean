module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Coincidence.Meeting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street.Sunny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booking
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Passive
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Filigree.Seller
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Entrance
import OAI.NumberTheory.Langlands.ArcRYScale
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booked.Confirm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Verse

/-!
# Joining the stationary appointment

At a bilateral meeting, each guest admits a stationary level appointment
at the same rank seat, with the main pad from the meeting.
The color range clears the shutter at this prime; the star gives
basis vectors; thus both the sash and Pantry are usable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter
open Supply Emission

variable {F : Type} [Field F] [NumberField F] {g : Config F}

private lemma clear_band {S : FieldSetup F} {p : Nat.Primes} (hp : S.Strong p) :
    (1 : ℝ) / 2 ≤ Real.log p - 1 := by
  have lo : 8 ≤ S.spanCost := by unfold FieldSetup.spanCost; omega
  have big : 8 ≤ (p : ℕ) :=
    le_trans (le_trans lo (Nat.le_self_pow (by decide) _)) hp.le
  have h : Real.log ((2 : ℝ) ^ 3) ≤ Real.log p :=
    Real.log_le_log (by norm_num) (by exact_mod_cast big)
  have h₂ : 1 / 2 ≤ Real.log 2 := by
    exact_mod_cast Lists.half_le_log (p := 2) (by decide)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

variable {W : Hanger g}

namespace Coincidence.Meeting.Guest

variable {m : Meeting W.street} (j : m.Guest)

variable [g.ValidBig]

abbrev booking :=
  W.levelVisit j.d j.hd (g.strong _ j.hd) m.p m.b.face m.b.colors

lemma volume :
    j.booking.vol = g.clock.vol m.p.vista.r :=
  W.levelVisit_vol ..

lemma viable (sun : W.street.Sunny) : j.booking.Viable := by
  have pal := m.salary.eligible
  have fits : ∀ a ∈ m.b.face, m.p.Fits (m.b.colors a) := by
    intro a ha
    obtain ⟨c, hc, h⟩ := pal.all a ha
    have e : m.b.colors a = c := h.exists.choose_spec
    rwa [e]
  have θ := sun.theta j.d j.hd
  have h := Hanger.Booked.level W j.d j.hd m.p m.b.face m.b.colors θ j.shows.mem
    m.salary.ok pal.nonempty fits
  exact h.viable _ θ sun.rUp (sun.rOvation _ _).promo

lemma admitted : (j.booking.patch _).Fits ⊤ m.b.face m.b.face m.i :=
  m.salary.apt

lemma fits (sun : W.street.Sunny) : j.terrain.Fits m.b.face :=
  (j.viable sun).fits

/-! ## Compound geometry at the invitation -/

omit [g.ValidBig] in
lemma basis : ∃ B : ℝ, ∀ i, ∃ x,
    g.clock.span (g.clock.bleed (j.terrain.sched.paint m.b.face x)) = Pi.single i 1 ∧
    ∀ a, |x a| ≤ B := by
  have h : StarPower.Has j.terrain.sched.color m.b.star m.b.slot m.b.center :=
    ⟨m.b.colors_name⟩
  refine Clearance.painted_basis j.terrain.sched m.b.face ?_
  intro t
  exact ⟨_, h.spokes t⟩

lemma axes (sun : W.street.Sunny) :
    let d := g.arcDial j.l m.b.face (j.terrain.sched.paint m.b.face)
    d.Valid ∧ ∃ M, d.Basis M := by
  obtain ⟨M, h⟩ := j.basis
  simp only [Schedule.paint, ClockData.bleed_tint] at h
  have t := g.arc_axes j.l (s := j.terrain.sched) m.b.nonempty
    (j.fits sun).legal.chamber h
  exact ⟨t.1, M, t.2⟩

lemma prom (sun : W.street.Sunny) {floor} (r : Sash g j.l floor) :
    r.Prom j.terrain m.b.slot m.b.face := by
  refine ⟨⟨rfl, m.b.slots, ?_⟩, (j.axes sun).1⟩
  have mem : m.b.slot ∈ m.b.face.slots := by simp [m.b.slots]
  apply r.fits ((j.fits sun).legal.standard _ mem)
  intro i
  change ArcRY.Pale (g.tags _ (g.d.highFold 0).turn i)
  rw [Filigree.tags_zero]
  exact ArcRY.pale_beta _

lemma tint :
    Filigree.Tint rfl m.b.colors m.b.face j.terrain := by
  refine .plainLag rfl fun a _ =>
    Clearance.incoming ((m.short.short a).mono ?_) (m.short.rat a)
  exact clear_band (g.strong _ j.hd)

lemma cove (sun : W.street.Sunny) :
    ∃ K, Moray.Cove (g.arcRise j.l) K j.terrain m.b.face m.b.slot :=
  Moray.Cove.exists_cove (g.arcRise_ordinary _) m.b.slots
    (j.tint.pinned _) (j.fits sun)

end Coincidence.Meeting.Guest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
