module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Wind

/-! # Booking a beacon aperture with a charter and a posting -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver Cache Emission
open Probe ArithmeticGeometry.Langlands.Slot
open Mountain

set_option autoImplicit false

/-- In the wide regime, the movement quote already pays a lower displacement
promise *at every height*: its source for the phase lower bound is shifted
strictly to the left of the output center. We only ask for an upper promise
at a suitably large height; use the small-drift estimate there. -/
private lemma wind_of_quotes {D : Dial} {K : Peak.Key} {m : Meter} {a b k : ℝ}
    {f : D.C.Obj → D.C.Obj}
    (quotes : ∀ v, ∃ s fee, Peak.Answer K (fares D v) s .X a b k (fares D (f v)) fee)
    (rate : 0 < k⁻¹) (wide : K.C * a < b)
    (cl : m.Clutches D D f a b k⁻¹) :
    Pomarium.Wind D.price f := by
  constructor
  · refine ⟨b - K.C * a, sub_pos.mpr wide, ?_⟩
    intro z w hi hr p v hv
    have eq : K.source a b z = w := by
      apply Complex.ext
      · rw [Peak.Key.source, Complex.add_re, Complex.sub_re,
          Complex.ofReal_re, Complex.ofReal_re]
        change z.re - b + K.C * a = w.re
        rw [hr]
        ring
      · exact (K.im_source a b z).trans hi.symm
    obtain ⟨_, _, h⟩ := quotes v
    have h' := (h.rates z z.im_pos).ge p
    rw [eq, fares_coe, fares_coe, Price.fare_ge, Fare.smul_ge _ _ rate, Price.fare_ge] at h'
    exact h' hv
  · let d : ℝ := (1/8 : ℝ) ^ m.g
    have pos : 0 < d := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨max 1 (m.R * (a + |b|) / d), by positivity, ?_⟩
    intro z hz
    have scale : m.Small z a b (1/8) :=
      ⟨by norm_num, by norm_num, by rw [hz]; exact (div_le_iff₀ pos).mp (le_max_right ..)⟩
    exact ⟨z, fun _ v => (cl z _ scale v).upper⟩

variable {K : Ac.{0}} [Tensor K] {ι : Type} {s : Theme ι}
variable {yrs : Years K s} {U : UFrame ι} {m : s.Records}
variable {r : Roster} {S : Wall.Shape r}
variable {x y : Pod S (yrs.machine m)}
variable [Serre.Available.{0}]
variable {h : Perch yrs U x.F y.F m} {M : Type}
variable {i j : ℕ}
variable {o : Thermo ⟨i, j, x.F, y.F⟩}
variable {τ : Mountain.Task M}
variable {g : Grant M yrs U m}
variable {γ : Meter} {O : Office x y h M}

namespace Office

variable {dx : x.F → ℕ} {dy : y.F → ℕ}

abbrev seat {F : Face} {h : Perch yrs U F y.F m}
    (py : Glass y h.billY.studio dy) (z : ℚ) :=
  py.paid.f.obj (mark py z)

omit [Serre.Available.{0}] in
lemma high_gap {t : Stereo.Twin} {o : Thermo t} {s' : ℕ → ℕ} (ready : o.Ready s') (pos : 0 < τ.a) {z} (hi : o.High τ z) :
    (o.card.C + 1) * τ.a < -τ.label + z :=
  calc
    _ < o.card.bar * τ.a := by
      unfold Clearance.TariffCard.bar
      exact mul_lt_mul_of_pos_right (by linarith [ready.C]) pos
    _ ≤ _ := by unfold Thermo.High at hi; linarith

/-- Cost clears the paid seat. This lemma doesn't need an office. -/
lemma admitted {F : Face} {o : Thermo ⟨i, j, F, y.F⟩}
    {h : Perch yrs U F y.F m} {py : Glass y h.billY.studio dy}
    {s' : ℕ → ℕ} (ready : o.Ready s') (pos : 0 < τ.a) (e : o.Y.ray = y.H)
    {l : Aglet ι} (sat : o.Satellite h τ l) (health : y.P.Healthy)
    (good : py.Good) {z} (hi : o.High τ z) :
    Rees.Margin y ((o.card.C + 1) * τ.a) ((h.kiosk l).wy y (seat py z)).tag := by
  apply Beacon.margin health _ ⟨_, o.Y.hub.property⟩ good _ (high_gap ready pos hi)
  · intro a
    rw [← e]
    exact ready.y _
  · rw [← e]
    exact sat.2

variable [GeneralizedBooleanAlgebra M] [MintLaw] [RoofLaw] [PricingAPI]

/-- Statement at one aperture and Perch with a specified posting and glass.
The score itself is independent of aperture given the same office.
The receipt cost is `O.call.cost τ.a`, and authoritative only
in conjunction with credentials of the chosen office pointers. -/
structure Settled
    (O : Office x y h M) (o : Thermo ⟨i, j, x.F, y.F⟩)
    (g : Grant M yrs U m) (τ : Mountain.Task M) (γ : Meter)
    (py : Glass y h.billY.studio dy) : Prop where
  unlocked : o.Unlocked h g τ
  flies : (o.kite h g τ O.ag).Flies o.d γ τ.label τ.a g.rate
  key : O.q.K.OK
  ok (v : h.X.Obj) : (O.call.score v).OK O.q.K (fares (o.dialX h) v) O.q.η
  prize (v : h.X.Obj) : Prize τ (o.High τ) (o.gift h g τ) O.feeX O.feeY v (O.call.score v)
  pays {z} : o.High τ z →
    let t := (o.trolley h g τ O.ag).rack.T (bar py z)
    (o.kite h g τ O.ag).y.Tuned (bar py z) z ∧
    O.call.Receipt (O.call.cost τ.a) τ.a (seat py z) t ∧
    γ.Clutches (o.dialX h) (o.dialX h) t.tgt.ob τ.a ((z : ℝ) - τ.label) g.rate ∧
    (O.q.K.C = 2 * (o.card.C : ℝ) → Pomarium.Wind (o.dialX h).price t.tgt.ob)

variable [CanvasLaw] [Shuttle.TicketLaw] [DayLaw] [CastLaw] [Price.Brody]
  [Forge.DialLaw]
variable [StoveLaw] [FundingAPI] [KiteAPI] [CharterLaw]

theorem settle
    {p : yrs.Buttons} {s' : ℕ → ℕ}
    (charter : o.Charter p s' g τ)
    (valid : h.Valid U)
    (sat : o.Satellite h τ O.ag)
    (e : O.Aligned o g τ γ)
    {v : Arena S (yrs.machine m)} {d : Duo x y v}
    (posted : O.Posted d)
    {px : Glass x h.billX.studio dx}
    {py : Glass y h.billY.studio dy}
    (wire : O.Wire (o.trolley h g τ O.ag) τ.a τ.a (o.High τ) px py) :
    O.Settled o g τ γ py := by
  have permit : o.Permit p s' h g τ := ⟨charter.license, valid⟩
  let slots : Slots y h :=
    fun z q w => o.High τ z ∧ q = bar py z ∧ w = seat py z
  have filled {z} (hz : o.High τ z) : slots z (bar py z) (seat py z) := ⟨hz, rfl, rfl⟩
  have b := wire.bulletin (slots := slots) (e.light permit posted) (fun _ _ _ => id)
  have hostel := CharterLaw.hostel charter valid
  have u := hostel.unlock sat b.safe
  have r := ((hostel.showing u).drum sat).2
  have ready := permit.kite O.ag
  refine ⟨u, e.flies b r ready, b.warm.key, ?_, e.prize sat b r ready
    (fun _ hz => ⟨_, _, filled hz⟩), ?_⟩
  · intro v
    let d : Dial := {O.X with price := (o.dialX h).price}
    have eq : fares d v = fares O.X v := by
      unfold d
      rw [← e.priceX]
    change (O.call.score v).OK O.q.K (fares d v) O.q.η
    rw [eq]
    exact b.warm.ok v
  · intro z hz
    obtain ⟨record, receipt⟩ := b.X r (filled hz)
    have a := b.clutches r (filled hz)
    refine ⟨e.tunedY.mpr (b.valid (filled hz)).1, receipt, ?_, ?_⟩
    · unfold Meter.Clutches at a
      rw [e.priceX, e.sat, neg_neg, e.engine, e.rate] at a
      exact a
    · intro c
      rw [← e.priceX]
      refine wind_of_quotes (m := O.engine) (Call.Record.hint record) b.rate_pos ?_ ?_
      · change O.q.K.C * τ.a < (z : ℝ) + O.sat
        rw [c, e.sat]
        unfold Thermo.High Clearance.TariffCard.bar at hz
        norm_cast
        linarith only [hz, b.pos]
      · rw [Rat.cast_neg, sub_neg_eq_add] at a
        exact a

end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
