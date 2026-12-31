module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.StageModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Estimates for the leading model and the adjustment chart

Use the near-reference unweighted estimates of `Lattice.Ledger` to
control and differentiate the leading fixed-increment model. Then
set up the clock-adjustment chart for the full problem, including
how it looks in terms of that model.

Finally, we state estimates for the actual residual that will suffice
for the nonlinear inverse (`Stable`), and prove the inverse result
`Stable.solve`. We handle the different scales available with and without
curvature controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

noncomputable section
section

open ZoomCalc Engine Filter

variable [Request] [Design] [Block] [Loom] [Loft]
variable {e e' : Bool} {r r' p : ℝ}

/-! ## Wallets -/

namespace Ticket

variable {x y : Ticket} {z : Sh}

public theorem Fits.put (hx : Fits e r x) (hz : Sh.Fits e r z) :
    Sh.Fits e r (x.put z) :=
  { hz with X := hx.X, mobile := hx.mobile, lam := hx.lam, ph := hx.ph }

public theorem fits_pick (hz : Sh.Fits e r z) : Fits e r (pick z) :=
  ⟨hz.X, hz.mobile, hz.lam, hz.ph, .const _⟩

private theorem from_put (hx : Sh.Fits e r (x.put z)) (hc : Lifts x.ctrl) : Fits e r x :=
  ⟨hx.X, hx.mobile, hx.lam, hx.ph, hc⟩

variable [HullLaw]

public theorem Fits.add (hx : Fits e r x) (hy : Fits e r y) (hr : r ∈ acres) :
    Fits e r (x + y) :=
  from_put (z := 0 + 0) ((hx.put (.zero hr)).add (hy.put (.zero hr)) hr)
    (hx.ctrl.add hy.ctrl)

public theorem Fits.sub (hx : Fits e r x) (hy : Fits e r y) (hr : r ∈ acres) :
    Fits e r (x - y) :=
  from_put (z := 0 - 0) ((hx.put (.zero hr)).sub (hy.put (.zero hr)) hr)
    (hx.ctrl.sub hy.ctrl)

public theorem wallet_put [GradeLaw] (hr : r ∈ acres) (hx : wallet e r p x) :
    Sh.fitsWallet e r p (x.put 0) :=
  (Sh.fitsWallet_iff hr).mpr ⟨(fits_of_has hr hx.has).put (.zero hr), price_put hx.price .zero⟩

public theorem Fits.mono (hx : Fits e r x) (hr : r ∈ acres) (hr' : r' ∈ acres)
    (he : e ≤ e') (hl : r ≤ r') : Fits e' r' x :=
  from_put ((hx.put (.zero hr)).weaken hr hr' hl he) hx.ctrl

private theorem wallet_law (hr : r ∈ acres) :
    IsWallet (fun p x => Fits e r x ∧ Price p x) where
  zero := ⟨fits_pick (.zero hr), .zero⟩
  add hx hy := ⟨hx.1.add hy.1 hr, hx.2.add hy.2⟩
  smul {_ _ _ a} ha hx :=
    ⟨from_put (z := a • 0) ((hx.1.put (.zero hr)).smul hr a)
      (LiftsOn.smul (.const a) hx.1.ctrl), ha.smul hx.2⟩
  mono hx hl := ⟨hx.1, hx.2.mono hl⟩
  close h := ⟨(h _ (sub_one_lt _)).1, .close fun q hq => (h q hq).2⟩
  bound := And.right
  limit {p s x} hs h := by
    have h' : Convs (fun n => (s n).put 0) (x.put 0) :=
      fun q => (hs q).mono fun _ hy =>
        price_put (z := 0 - 0) hy (by rw [sub_self]; exact .zero)
    have hf := ((HullLaw.fits hr).limit h' (h.mono fun _ hy =>
      ⟨hy.1.put (.zero hr), price_put hy.2 .zero⟩)).1
    refine ⟨from_put hf (.limit fun q => ?_), hs.price (h.mono fun _ => And.right)⟩
    obtain ⟨n, hn, hy⟩ := ((hs q).and h).exists
    exact ⟨_, hy.1.ctrl, fun i _ => eye_ctrl.price hn i⟩

end Ticket

private theorem ticket_cone (room : Room) : Engine.Cone (Ticket.Cone room) where
  zero _ := ⟨le_rfl, fun _ => rfl⟩
  add hx hy i := ⟨add_nonneg (hx i).1 (hy i).1, fun h =>
    add_eq_zero_iff_eq_neg.mpr (by rw [(hx i).2 h, (hy i).2 h, neg_zero])⟩
  smul ha hx i := ⟨mul_nonneg ha (hx i).1, fun h => mul_eq_zero_of_right _ ((hx i).2 h)⟩
  limit {s x} hs h i := by
    have ht (p) : ∃ n, Price p ((s n).lam i - x.lam i) :=
      let ⟨n, hp⟩ := (hs p).exists
      ⟨_, Ticket.eye_lam.price hp i⟩
    constructor
    · by_contra! hn
      refine hn.ne' (eq_of_price fun p => ?_)
      obtain ⟨n, hp⟩ := ht p
      exact hp.of_le (sub_nonneg.mpr hn.le) (sub_le_sub_right (h n i).1 _)
    · intro he
      refine eq_of_price fun p => ?_
      obtain ⟨n, hp⟩ := ht p
      rw [← (h n i).2 he]
      exact hp.sub_symm

private theorem tray_buffer [LoftLaws] (hr : r ∈ acres) : Loft.tray.Buffered e r :=
  fun i =>
    let hv := LoftLaws.valid i
    ⟨acres_tier hr, ⟨_, hv.basic, by cases e <;> simp⟩,
      hv.fits.mono (acres_tier top_mem_acres).2, (LoftLaws.drop i).mono hr.1⟩

namespace Loss
variable [FitTheory]

public theorem Fits.mono {y} (hy : Fits e r y) (he : e ≤ e') (hl : r ≤ r') : Fits e' r' y :=
  ⟨(hy.pack.extend he).mono hl, hy.moment.mono hl, hy.noCot⟩

private theorem wallet_law [GenericTheory] [kProb2.Finite] [LoftLaws] (hr : r ∈ acres) :
    IsWallet (fun p x => Fits e r x ∧ Price p x) where
  zero := ⟨⟨.zero, .zero, .zero⟩, .zero⟩
  add hx hy := ⟨⟨hx.1.pack.add hy.1.pack, hx.1.moment.add hy.1.moment,
    hx.1.noCot.add hy.1.noCot⟩, hx.2.add hy.2⟩
  smul ha hx :=
    ⟨⟨hx.1.pack.smul _, hx.1.moment.smul _, hx.1.noCot.smul _⟩, ha.smul hx.2⟩
  mono hx hl := ⟨hx.1, hx.2.mono hl⟩
  close h := ⟨(h _ (sub_one_lt _)).1, .close fun q hq => (h q hq).2⟩
  bound := And.right
  limit hs h :=
    let ht := eye_moment.convs hs
    ⟨⟨(Bank.solid_fits (tray_buffer hr)).limit (eye_pack.convs hs) (h.mono fun _ g => g.1.pack),
      .limit ht (h.mono fun _ g => g.1.moment), .limit ht (h.mono fun _ g => g.1.noCot)⟩,
      hs.price (h.mono fun _ => And.right)⟩

end Loss

public theorem makeGradeLaw [HullLaw] [LoftLaws] [FitTheory] [GenericTheory] [KBridgeTheory] :
    GradeLaw where
  ticket := Ticket.wallet_law
  ticket_mono hr hs hx := hx.mono hr hs
  loss := Loss.wallet_law
  loss_mono _ _ hx := hx.mono
  cone := ticket_cone

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.makeGradeLaw

/-! ## Raw (uncontrolled) part -/

variable {x : Sh}

section
omit [Loft]

/-- Mean (normalize by number of sites). -/
@[expose] public def average (σ : Site → K) : K := Vapor.mass σ / (Loom.N + 1)

public theorem average_sub (σ τ) : average (σ - τ) = average σ - average τ := by
  rw [average, average, average, ← sub_div]
  exact congrArg (· / _) (integralZ_sub ..)

private theorem average_smul (a : K) (σ) : average (a • σ) = a • average σ := by
  rw [average, average, ← smul_div_assoc]
  exact congrArg (· / _) (integralZ_smul ..)

public theorem count_price [SiteTheory] : ExactPrice (-Jj) (Loom.N + 1) :=
  siteZ_mass ▸ siteZ_mass_price

public theorem price_average [SiteTheory] {σ} (hl : Lifts σ) (hp : Price p σ) :
    Price p (average σ) :=
  ((price_siteZ hl hp).div count_price.low).mono (by price [])

end

section
variable [Vapor] [Through]

/-- Raw leading residual. -/
@[expose] public def raw (z : Sh) : Loss where
  pack := z.packet
  scalar := average z.σ
  moment := MomentVec.trig z.calm.moment
  axis := 0

omit [Loft] [Vapor] [Through] in
private theorem arc_calm {z : K → Sh} (hz : Arc z) :
    Arc (fun t => (z t).calm) :=
  let ⟨a,b,c,d,_,h⟩ := Sh.arc_iff.mp hz
  Sh.arc_iff.mpr ⟨a,b,c,d,.const _,h⟩

variable [RawAD]

private theorem lifts_σ (hx : Sh.Near e r x) : Lifts x.σ :=
  hx.ledger.input.weights.lifts

private theorem hol_calm :
    Hol (fun z : Sh => z.calm.moment) (Sh.yard e r) :=
  fun _ hz hg => (RawAD.travel (arc_calm hz) (fun _ ht => RawAD.calm (hg ht))).moment

variable [SiteTheory]

private theorem hol_raw [IntegrationTheory] : Hol raw (Sh.yard e r) := by
  intro g hg hm
  have h := RawAD.travel hg hm
  have hs : Arc (fun t => Vapor.mass (g t).σ) :=
    arc_integralZ_finite (fun i _ => h.σ i) fun _ ht => lifts_σ (hm ht)
  have hk : Arc (fun t => average (g t).σ) := by
    simp only [average, div_eq_mul_inv]
    exact hs.mul (.const _)
  exact Loss.arc_iff.mpr ⟨h.packet, hk, MomentVec.arc_trig (hol_calm hg hm), .const _⟩

private theorem wallet_raw [GradeLaw] (hx : Sh.Near e r x) :
    Loss.wallet e r (-(c 43 : ℝ)) (raw x) :=
  have h := hx.ledger
  have g := (RawAD.calm hx).ledger
  have hp : Price 0 x.σ := fun i => (h.mass i).2.price
  (Loss.wallet_iff hx.tier).mpr ⟨⟨h.packet, g.moments.trig, MomentVec.trig_noCot _⟩,
    Loss.price_iff.mpr ⟨h.packet_price, (price_average (lifts_σ hx) hp).mono (by price []),
      MomentVec.price_trig g.moment_price, .zero⟩⟩

public theorem raw_regular [IntegrationTheory] [GradeLaw] [HullLaw] [LoftLaws]
    (hr : r ∈ acres) :
    OnBall (Sh.fitsWallet e r) (Loss.wallet e r) apron (-(c 43 : ℝ)) raw Loft.o := by
  apply OnBall.of_bound <;> rw [← Sh.yard_eq hr]
  · exact hol_raw
  · exact fun _ hz => wallet_raw hz

/-! ### Linearization of raw -/

variable [HullLaw] [LoftLaws]

private theorem has_average {v} (hr : r ∈ acres) (hv : Sh.fitsWallet e r p v)
    (ht : v.Ticketed r p) :
    HasDifZ (fun z : Sh => average z.σ) Loft.o v (average v.dotMass) := by
  intro q
  obtain ⟨s, hs⟩ := ht.mass q
  refine ⟨max s (apron - p), fun t h h0 => ?_⟩
  have hm : Sh.Near e r (Loft.o + t • v) := by
    change _ ∈ Sh.yard e r
    rw [Sh.yard_eq hr, Wallet.mem_ball, add_sub_cancel_left]
    have hz := hv.smul (h.mono (le_max_right _ _))
    rwa [sub_add_cancel] at hz
  have ho : Sh.Near e r Loft.o := Loft.near hr
  rw [← average_sub, ← average_smul, ← average_sub]
  exact price_average
    ((LiftsOn.smul (.const t⁻¹) ((lifts_σ hm).sub (lifts_σ ho))).sub ht.tangent.lifts)
    (hs t (h.mono (le_max_left _ _)) h0)

variable [ArcTheory]

omit [SiteTheory] in
private theorem has_trig {v} (hr : r ∈ acres) (hv : (Sh.fitsWallet e r).Has v) :
    HasDifZ (fun z : Sh => MomentVec.trig z.calm.moment) Loft.o v
      (MomentVec.trig (difZ (fun z : Sh => z.calm.moment) Loft.o v)) := by
  have h : OnBall (Sh.fitsWallet e r) (.cash MomentVec)
      apron (-(c 43 : ℝ)) (fun z : Sh => z.calm.moment) Loft.o := by
    apply OnBall.of_bound <;> rw [← Sh.yard_eq hr]
    · exact hol_calm
    · exact fun _ hz => Wallet.cash_iff.mpr (RawAD.calm hz).ledger.moment_price
  intro p
  obtain ⟨s, hs⟩ := h.hasDifZ Wallet.ball_self hv p
  refine ⟨s, fun t ht h0 => ?_⟩
  rw [← MomentVec.trig_sub, ← MomentVec.trig_smul, ← MomentVec.trig_sub]
  exact MomentVec.price_trig (hs t ht h0)

private def drawRaw (v : Sh) : Loss where
  pack i := difZ Bud.G (Loft.o.bulb i) (v.yoke i) + v.cols i
  scalar := average v.dotMass
  moment := MomentVec.trig (difZ (fun z : Sh => z.calm.moment) Loft.o v)
  axis := 0

private theorem has_raw [IntegrationTheory] [GradeLaw] {v}
    (hr : r ∈ acres) (hv : Sh.fitsWallet e r p v) :
    HasDifZ raw Loft.o v (drawRaw v) := by
  have h := (raw_regular hr).hasDifZ Wallet.ball_self hv.has
  have ht := RawAD.ticket hr ((Sh.fitsWallet_iff hr).mp hv).1 hv.price
  exact h.congr_value (Loss.ext
    ((Loss.eye_pack.hasDifZ h).uniq ht.packet)
    ((Loss.eye_scalar.hasDifZ h).uniq (has_average hr hv ht))
    ((Loss.eye_moment.hasDifZ h).uniq (has_trig hr hv.has))
    ((Loss.eye_axis.hasDifZ h).uniq (.const 0)))

end

/-! ## Control block

A linear contribution depending only on the controls.
-/

variable [Keys] [Tide]

@[expose] public def toll (v : Ticket) : Loss where
  pack i := press (v.ctrl i) (chord i)
  scalar := 0
  moment := 0
  axis := axis v

public theorem toll_zero {v : Ticket} (h : v.ctrl = 0) : toll v = 0 := by
  refine Loss.ext (funext fun i => ?_) rfl rfl ?_
  · simp only [toll, h, Pi.zero_apply, press_zero]
    rfl
  · simp only [toll, axis, h, Pi.zero_apply, press_zero, integralZ_zero, smul_zero, Loss.zero_axis]

public theorem toll_add (v w) : toll (v + w) = toll v + toll w := by
  refine Loss.ext (funext fun i => press_add ..) (zero_add _).symm (zero_add _).symm ?_
  simp only [Loss.add_axis, toll, axis, Ticket.add_ctrl, Pi.add_apply, press_add,
    integralZ_add, smul_add]

public theorem toll_smul (a : K) (v) : toll (a • v) = a • toll v := by
  refine Loss.ext (funext fun i => press_smul ..) (smul_zero _).symm (smul_zero _).symm ?_
  simp only [Loss.smul_axis, toll, axis, Ticket.smul_ctrl, Pi.smul_apply, press_smul, integralZ_smul]
  exact smul_comm ..

private theorem toll_has (v) : HasDifZ toll origin v (toll v) := by
  intro p
  refine ⟨0, fun t _ h0 => ?_⟩
  rw [toll_add, toll_smul, add_sub_cancel_left, inv_smul_smul₀ h0, sub_self]
  exact .zero

section
variable [Tuned]

private theorem toll_pack [FitTheory] {v : Ticket} (hr : r ∈ acres) (hv : Lifts v.ctrl) :
    Bank.Fits Loft.tray e r (toll v).pack := by
  have h : (toll v).pack = ∑ k, fun i => v.ctrl i k • chord i k := by
    funext i
    rw [Finset.sum_apply]
    rfl
  rw [h]
  apply Finset.sum_induction _ _ (fun _ _ => Bank.Fits.add) .zero
  intro k _
  exact Bank.fitsAlgebra.scale (((Tuned.fits k).mono hr.1).extend bot_le)
    ((hv.apply k).comp (.fst .id) (fun _ _ => Set.mem_univ _))

private theorem toll_lifts {v : Ticket} (hv : Lifts v.ctrl) :
    Lifts (fun i => press (v.ctrl i) (bell i)) :=
  LiftsOn.sum fun k _ => (hv.apply k).smul (Tuned.lifts k)

variable [SiteTheory]

public theorem price_toll {v : Ticket} (hv : Lifts v.ctrl) (hp : Price p v.ctrl) :
    Price (p - c 49) (toll v) := by
  refine Loss.price_iff.mpr
    ⟨fun i => price_press (hp i) (Tuned.chord_price i), Price.zero, Price.zero, ?_⟩
  have hs := price_siteZ (toll_lifts hv) (fun i => price_press (hp i) (Tuned.bell_price i))
  exact (Loom.N_price.inv.price.smul hs).mono (by price [])

private theorem arc_toll [IntegrationTheory] {v : K → Ticket} (hv : Arc v)
    (hl : ∀ t ∈ delta, Lifts (v t).ctrl) :
    Arc (fun t => toll (v t)) := by
  have hc := Ticket.eye_ctrl.arc hv
  refine Loss.arc_iff.mpr ⟨fun i => .gsum fun k _ => (hc i k).gsmul (.const _),
    .const _, .const _, ?_⟩
  exact (Arc.const Loom.N⁻¹).smul
    (arc_integralZ_finite (fun i _ => .gsum fun k _ => (hc i k).gsmul (.const _))
      (fun _ ht => toll_lifts (hl _ ht)))

end

/-! ## Combination -/

variable [Vapor] [Through]

public theorem model_eq (v) : model v = raw (v.put Loft.o) + toll v :=
  Loss.ext rfl (add_zero _).symm (add_zero _).symm (zero_add _).symm

private theorem L_eq (v) : L v = drawRaw (v.put 0) + toll v := by
  refine Loss.ext (funext fun i => ?_) (add_zero _).symm (add_zero _).symm (zero_add _).symm
  have h : (v.put 0).cols i = ∑ j, v.ph i j • Loft.phCol i j := by
    simp only [Sh.cols, Ticket.put_t, Ticket.put_k, Ticket.put_ph, Sh.zero_t,
      Sh.zero_k, Pi.zero_apply, zero_smul, zero_add]
  rw [Loss.add_pack, Pi.add_apply, drawRaw]
  dsimp only
  rw [h]
  rfl

section
variable [HullLaw] [LoftLaws] [GradeLaw]

omit [Keys] [Tide] [Vapor] [Through] in
private theorem ball_ok {v : Ticket} (hr : r ∈ acres)
    (hv : v ∈ (Ticket.wallet e r).ball (c 46) origin) :
    v.put Loft.o ∈ Sh.yard e r ∧ Lifts v.ctrl ∧ Price 0 v.ctrl := by
  have hd : (v - origin).ctrl = v.ctrl := sub_zero _
  rw [Sh.yard_eq hr, Wallet.mem_ball, Ticket.put_sub_ref]
  rw [Wallet.mem_ball] at hv
  rw [← hd]
  exact ⟨(Ticket.wallet_put hr hv).mono (by price []),
    (Ticket.fits_of_has hr hv.has).ctrl, (Ticket.eye_ctrl.price hv.price).mono (by price [])⟩

variable [SiteTheory] [IntegrationTheory] [RawAD]

private theorem regular [Tuned] [FitTheory] (hr : r ∈ acres) :
    OnBall (Ticket.wallet e r) (Loss.wallet e r)
      (c 46) (-(c 49 : ℝ)) model origin := by
  rw [funext model_eq]
  apply OnBall.of_bound
  · intro v hv hm
    have hg : Arc (fun t => raw ((v t).put Loft.o)) :=
      hol_raw (Ticket.arc_put hv (.const _)) fun _ ht => (ball_ok hr (hm ht)).1
    exact hg.gadd (arc_toll hv fun _ ht => (ball_ok hr (hm ht)).2.1)
  · intro x hx
    obtain ⟨hy, hl, hp⟩ := ball_ok hr hx
    exact ((wallet_raw (show Sh.Near e r _ from hy)).mono (by price [])).add
      ((Loss.wallet_iff hr).mpr ⟨⟨toll_pack hr hl, .zero, .zero⟩,
        (price_toll hl hp).mono (by price [])⟩)

variable [ArcTheory]

private theorem derivative (hr : r ∈ acres) {v} (hv : (Ticket.wallet e r).Has v) :
    difZ model origin v = L v := by
  rw [funext model_eq, L_eq]
  obtain ⟨p, hp⟩ := hv
  apply HasDifZ.difZ
  refine HasDifZ.add ?_ (toll_has v)
  intro q
  obtain ⟨s, hs⟩ := has_raw hr (Ticket.wallet_put hr hp) q
  refine ⟨s, fun t ht h0 => ?_⟩
  have h : (t • v).put 0 = t • v.put 0 := by rw [← Ticket.smul_put, smul_zero]
  dsimp only
  rw [Ticket.add_put_const, h]
  exact hs t ht h0

public theorem makeModelLaw [VaporAD] [Tuned] [FitTheory] : ModelLaw where
  regular _ := regular
  derivative := derivative
  level_ok {ds} hl hp := by
    obtain ⟨hg, h⟩ := (VaporAD.variation LoftLaws.margins ⟨hl, hp⟩).pot_bound
    refine ⟨((LiftsOn.const (0 : K)).sub hg).sub (hl.mul LoftLaws.H_lifts), fun i => ?_⟩
    have he := (hp i).mul (LoftLaws.H_price i)
    rw [zero_add] at he
    exact ((Price.zero.sub (h i)).sub he).mono (by price [])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.makeModelLaw

end

end

@[expose] public section

namespace Staging

open ZoomCalc Engine

/-! ## The clock adjustment chart

When prescribing a rounded frequency vector the packet frequencies
can't stay free variables. We use variables adapted to fixed phase
increments as in ADS `iprice`, but here *also include a scalar
detuning row*. The following chart is exactly adapted provided the
scalar row can also be made to vanish; off-shell it differs from the
chart used in the leading model, but only very slightly (in particular
it respects larger-scale estimates for applying analyticity).
-/

variable [Request] [Design]

/-- Apertures after lighting the pilot. -/
def TierOK (r : ℝ) : Prop :=
  Room.second.hi ≤ r ∧ r ≤ 1 + a₁

def useRoom (room : Room) : Prop := room = .round ∨ room = .pay

omit [Request] [Design] in
theorem useRoom.round : useRoom .round := .inl rfl
omit [Request] [Design] in
theorem useRoom.pay : useRoom .pay := .inr rfl

variable {e e' : Bool} {r r' p p' : ℝ} {room : Room}

theorem TierOK.acre (hr : TierOK r) : r ∈ acres :=
  ⟨Room.second.hi_mem.1.trans hr.1, hr.2⟩

theorem TierOK.second : TierOK Room.second.hi :=
  ⟨le_rfl, Room.second.hi_mem.2⟩

theorem TierOK.top : TierOK (1 + a₁) :=
  ⟨Room.second.hi_mem.2, le_rfl⟩

theorem useRoom.lo (h : useRoom room) : TierOK room.lo := by
  refine ⟨?_, room.lo_mem.2⟩
  rcases h with rfl | rfl <;> simp only [Room.lo, Room.hi] <;> price []

theorem useRoom.hi (h : useRoom room) : TierOK room.hi :=
  ⟨h.lo.1.trans room.space.2.1.le, room.hi_mem.2⟩

/-- Macro radius for comparing to the leading model. -/
abbrev span : ℝ := 0.00008 * Jj

variable [Block] [Loom]

/-- Schedule changes (rotation, phases). -/
abbrev Adjust := K × (Site → Word)

def schedule : Wallet Adjust where
  val p d := Price p d ∧ Lifts d.2
  law := {
    zero := ⟨.zero, .const _⟩
    add hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
    smul {_ _ _ a} ha hx := ⟨ha.smul hx.1, LiftsOn.smul (.const a) hx.2⟩
    mono hx hl := ⟨hx.1.mono hl, hx.2⟩
    close h := ⟨.close fun _ hl => (h _ hl).1, (h _ (sub_one_lt _)).2⟩
    bound := And.left
    limit hs h := ⟨hs.price (h.mono fun _ => And.left), .limit fun q =>
      let ⟨_,hy,hx⟩ := ((hs q).and h).exists
      ⟨_, hx.2, fun _ _ => hy.2 _⟩⟩
  }

variable [Lit]

def base : Ticket := Ticket.pick Lit.x

variable [Loft]

/-- The input region at a given scale. -/
structure Patch (p : ℝ) (e : Bool) (r : ℝ) (d : Adjust) (x : Ticket) : Prop where
  tier : TierOK r
  schedule : Staging.schedule p d
  ticket : Ticket.wallet e r p (x - base)

abbrev Macro := Patch span

variable {d d' : Adjust} {x x' : Ticket}

theorem Patch.mono (hx : Patch p e r d x) (hl : p' ≤ p) : Patch p' e r d x :=
  ⟨hx.tier, hx.schedule.mono hl, hx.ticket.mono hl⟩

theorem Patch.extend [GradeLaw] (hx : Patch p e r d x)
    (hr : TierOK r') (he : e ≤ e') (hl : r ≤ r') : Patch p e' r' d x :=
  ⟨hr, hx.schedule, hx.ticket.incl (Ticket.wallet_le hx.tier.acre hr.acre he hl)⟩

theorem patch_base (hr : TierOK r) (hd : schedule p d) : Patch p e r d base :=
  ⟨hr, hd, by rw [sub_self]; exact .zero⟩

theorem Patch.center (hr : TierOK r) : Patch p e r 0 base :=
  patch_base hr .zero

/-- Patch regularity (bound and joint arc condition). -/
structure Coated {Y : Type} [Prices Y] [Arcs Y] (p q : ℝ) (f : Adjust → Ticket → Y) : Prop where
  bound {e : Bool} {r : ℝ} {d : _} {x : _} : Patch p e r d x → Price q (f d x)
  arc {e : Bool} {r : ℝ} {d : _} {x : _} : (∀ t ∈ delta, Patch p e r (d t) (x t)) → Arc d → Arc x →
    Arc (fun t => f (d t) (x t))

section
variable [ArcTheory] [GradeLaw]
variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Gauze Y]

omit [ArcTheory] [GradeLaw] in
private theorem patch_iff (hr : TierOK r) :
    Patch p e r d x ↔ (d, x) ∈ (schedule.prod (Ticket.wallet e r)).ball p (0,base) := by
  rw [Wallet.mem_ball, Wallet.prod_iff, Prod.fst_sub]
  change _ ↔ schedule p (d - 0) ∧ _
  rw [sub_zero]
  exact ⟨fun h => ⟨h.schedule, h.ticket⟩, fun h => ⟨hr, h.1, h.2⟩⟩

theorem Coated.lip {q} {f : Adjust → Ticket → Y} (hf : Coated p q f)
    (hx : Patch p e r d x) (hx' : Patch p e r d' x')
    (hp : Price p' (d - d')) (ht : Price p' (x - x')) :
    Price (q + (p' - p)) (f d x - f d' x') := by
  have hr := hx.tier
  have h : OnBall (schedule.prod (Ticket.wallet e r)) (.cash Y) p q
      (fun z => f z.1 z.2) (0,base) := by
    apply OnBall.of_bound
    · intro g hg hm
      exact hf.arc (fun _ h => (patch_iff hr).mpr (hm h)) hg.1 hg.2
    · exact fun _ hg => Wallet.cash_iff.mpr (hf.bound ((patch_iff hr).mpr hg))
  have hd : schedule p' (d - d') := ⟨hp, (hx.schedule.sub hx'.schedule).2⟩
  have hu := hx.ticket.sub_trans hx'.ticket.sub_symm
  exact (h.lip ((patch_iff hr).mp hx) ((patch_iff hr).mp hx')
    ⟨hd, (Ticket.wallet_iff hr.acre).mpr ⟨Ticket.fits_of_has hr.acre hu.has, ht⟩⟩).price

end

/-! ### Change of schedule -/

/-- Comparison of detuning-dependent scales. -/
def factor (x : Ticket) : K :=
  let z := x.put Lit.x
  z.d0 * z.Δ / (Lit.x.d0 * Lit.x.Δ)

/-- Relative rotation rate. -/
def spin (d : Adjust) (x : Ticket) : K :=
  factor x * (1 + d.1)

/-- Insert chart coordinates, adjusting cell frequencies. -/
def chart (d : Adjust) (x : Ticket) : Sh :=
  { x.put Lit.x with nu := factor x • (Lit.x.nu + d.2) }

/-- The state map. -/
def hold [Vapor] (d : Adjust) (x : Ticket) : Boat :=
  (chart d x).sloop (spin d x)

/-- The associated prescribed frequency data. -/
def goal [Vapor] (d : Adjust) : Speed := (hold d base).speed

/-- Scalar detuning row. -/
def drift (x : Ticket) : K :=
  ((x.put Lit.x).d0 - Lit.x.d0) / (const0 * (Loom.N + 1))

/-! ### Nearness -/

class ClockNear : Prop where
  fits : Sh.Fits false Room.second.hi Lit.x
  price : Price (0.001 * Jj) (Lit.x - Loft.o)

variable [HullLaw] [ClockNear]

theorem lit_safe (hr : TierOK r) : Sh.Safe e r Lit.x :=
  ⟨hr.acre, ClockNear.fits.weaken Room.second.hi_mem hr.acre hr.1 bot_le,
    ClockNear.price.mono (by price [])⟩

theorem base_fits (hr : TierOK r) : Ticket.Fits e r base :=
  Ticket.fits_pick (lit_safe hr).fits

section
variable [GradeLaw]

theorem Patch.fits (hx : Patch p e r d x) : Ticket.Fits e r x :=
  sub_add_cancel x base ▸
    (Ticket.fits_of_has hx.tier.acre hx.ticket.has).add (base_fits hx.tier) hx.tier.acre

omit [HullLaw] [ClockNear] [GradeLaw] in
theorem Patch.ctrl (hx : Patch p e r d x) : Price p x.ctrl := by
  have h : (x - base).ctrl = x.ctrl := sub_zero _
  exact h ▸ Ticket.eye_ctrl.price hx.ticket.price

theorem Macro.frame (hx : Macro e r d x) : Sh.Safe e r (x.put Lit.x) := by
  have hz : Sh.Safe e r Lit.x := lit_safe hx.tier
  have hp : Price span (x.put Lit.x - Lit.x) := by
    rw [Ticket.put_sub_ref]
    exact Ticket.price_put hx.ticket.price .zero
  exact ⟨hz.tier, hx.fits.put hz.fits, (hp.mono (by price [])).sub_trans hz.small⟩

end

variable [Vapor] [Through] [RawAD]

theorem lit_ledger : Sh.Ledger false Room.second.hi Lit.x :=
  (lit_safe .second).near.ledger

theorem denominator : ExactPrice 0 (Lit.x.d0 * Lit.x.Δ) := by
  simpa only [neg_add_cancel] using lit_ledger.d0.mul lit_ledger.Δ

theorem factor_base : factor base = 1 := div_self denominator.ne_zero

theorem chart_zero : chart 0 base = Lit.x := by
  unfold chart
  rw [factor_base, one_smul, Prod.snd_zero, add_zero]
  rfl

theorem spin_base (d) : spin d base = 1 + d.1 := by
  rw [spin, factor_base, one_mul]

theorem hold_zero : hold 0 base = Lit.x.day := by
  rw [hold, chart_zero, spin_base, Prod.fst_zero, add_zero, Sh.sloop_one]

-- Key cancellation: arranged uniformly even on the macro patch.

omit [Lit] [HullLaw] [ClockNear] in
private theorem factor_aux {z} (hz : Sh.Near e r z) :
    Price Jj (z.d0 * z.Δ - const0 * K.pi) := by
  have h := hz.ledger
  have hn : Vapor.mass z.σ ≠ 0 := by
    intro h0
    apply h.Δ.ne_zero
    rw [Sh.Δ, Vapor.spacing, h0, div_zero]
  have eq : Vapor.mass z.σ * z.Δ = K.pi := mul_div_cancel₀ _ hn
  simpa only [zero_add, sub_mul, mul_assoc, eq] using h.offset.mul h.Δ.price

variable [GradeLaw]

namespace Macro

variable (hx : Macro e r d x)
include hx

theorem factor_shift : Price Jj (factor x - 1) := by
  have hp := factor_aux hx.frame.near
  have h : Sh.Safe e r Lit.x := lit_safe hx.tier
  rw [factor, div_sub_one denominator.ne_zero]
  exact ((hp.sub_trans (factor_aux h.near).sub_symm).div denominator.low).mono (by price [])

theorem factor_price : Price 0 (factor x) :=
  sub_add_cancel (factor x) 1 ▸ (hx.factor_shift.mono (by price [])).add Price.one

theorem spin_shift : Price span (spin d x - 1) := by
  rw [spin, mul_add, mul_one, add_sub_right_comm]
  exact (hx.factor_shift.mono (by price [])).add
    ((hx.factor_price.mul hx.schedule.price.1).mono (by price []))

theorem spin_price : Price 0 (spin d x) :=
  sub_add_cancel (spin d x) 1 ▸ (hx.spin_shift.mono (by price [])).add Price.one

-- The chart changes only nu from the frame.

omit hx [Lit] [HullLaw] [ClockNear] [GradeLaw] [Vapor] [Through] [RawAD] [Loft] in
private theorem price_nu_change (z : Sh) {nu} (hp : Price p (nu - z.nu)) :
    Price p ({ z with nu := nu } - z) := by
  rw [Sh.price_iff]
  simp only [Sh.sub_X, sub_self, Sh.sub_lam, Sh.sub_nu, Sh.sub_W, Sh.sub_f, Sh.sub_D, Sh.sub_t,
    Sh.sub_k, Sh.sub_ph, Price.zero]
  simp [hp]

private theorem nu_change (hp : p ≤ 0.9 * Jj) (hd : Price p d.2) :
    Price p (chart d x - x.put Lit.x) := by
  apply price_nu_change
  rw [Ticket.put_nu, smul_add, add_sub_right_comm, show factor x • Lit.x.nu - Lit.x.nu =
    (factor x - 1) • Lit.x.nu by rw [sub_smul, one_smul]]
  exact ((hx.factor_shift.smul (Sh.eye_nu.price lit_ledger.price)).mono (by price [hp])).add
    ((hx.factor_price.smul hd).mono (by price []))

theorem safe : Sh.Safe e r (chart d x) :=
  have hz := hx.frame
  have hp := hx.nu_change (p := span) (by price []) hx.schedule.price.2
  ⟨hz.tier, { hz.fits with
      nu := LiftsOn.smul (.const (factor x)) (ClockNear.fits.nu.add hx.schedule.2) },
    (hp.mono (by price [])).sub_trans hz.small⟩

omit hx in
theorem nu_change_zero (hx : Macro e r 0 x) :
    Price (0.9 * Jj) (chart 0 x - x.put Lit.x) :=
  hx.nu_change le_rfl .zero

end Macro

/-! ### Regularity -/

section
variable {d : K → Adjust} {x : K → Ticket}

private theorem travel_frame (hx : ∀ t ∈ delta, Macro e r (d t) (x t)) (ha : Arc x) :
    Sh.Travel (fun t => (x t).put Lit.x) :=
  RawAD.travel (Ticket.arc_put ha (.const _)) fun _ ht => (hx _ ht).frame.near

private theorem arc_factor (hx : ∀ t ∈ delta, Macro e r (d t) (x t)) (ha : Arc x) :
    Arc (fun t => factor (x t)) := by
  have h := travel_frame hx ha
  simp only [factor, div_eq_mul_inv]
  exact (h.speed.1.mul h.Δ).mul (.const _)

end

theorem spin_coated : Coated span 0 spin where
  bound := Macro.spin_price
  arc hx hd ha := (arc_factor hx ha).mul ((Arc.const 1).add hd.1)

theorem chart_coated : Coated span (-(c 40 : ℝ)) chart where
  bound hx := (Macro.safe hx).near.ledger.price
  arc {_ _ d x} hx hd ha := by
    obtain ⟨h₁,h₂,_,h⟩ := Sh.arc_iff.mp (Ticket.arc_put ha (.const Lit.x))
    have hn := (arc_factor hx ha).gsmul ((Arc.const Lit.x.nu).gadd hd.2)
    exact Sh.arc_iff.mpr ⟨h₁,h₂,hn,h⟩

theorem drift_coated [SiteTheory] : Coated span 0 (fun _ x => drift x) where
  bound hx :=
    ((((Macro.frame hx).near.ledger.d0.price.sub lit_ledger.d0.price).div
      (exactPrice_const0.mul count_price).low)).mono (by price [])
  arc hx _ ha := by
    simp only [drift, div_eq_mul_inv]
    exact ((travel_frame hx ha).speed.1.sub (.const _)).mul (.const _)

/-! ### Frequency match -/

omit [Through] [GradeLaw] [HullLaw] [ClockNear] [RawAD] in
theorem goal_d0 (d) : (goal d).d0 = Lit.x.d0 := rfl

omit [GradeLaw] in
theorem goal_Ω (d) : (goal d).Ω = ((1 + d.1) * Lit.x.rate) • axisZ := by
  change (spin d base * Lit.x.rate) • axisZ = _
  rw [spin_base]

theorem goal_ν (hd : schedule span d) (i) :
    (goal d).ν i = (Lit.x.u i)⁻¹ • (Lit.x.nu i + d.2 i) := by
  have hm : Macro false Room.second.hi d base := patch_base .second hd
  change (chart d base).phases i = _
  rw [(chart d base).phases_of_lifts hm.safe.near.ledger.frequencies]
  change (Lit.x.u i)⁻¹ • (factor base • (Lit.x.nu i + d.2 i)) = _
  rw [factor_base, one_smul]

omit [HullLaw] [ClockNear] [GradeLaw] [RawAD] [Loft] [Vapor] [Through] in
theorem drift_base : drift base = 0 :=
  show (Lit.x.d0 - Lit.x.d0) / _ = 0 by rw [sub_self, zero_div]

theorem Macro.speed_eq (hx : Macro e r d x) (ho : drift x = 0) :
    (hold d x).speed = goal d := by
  have he : (x.put Lit.x).d0 = Lit.x.d0 := by
    rw [drift, div_eq_zero_iff] at ho
    exact sub_eq_zero.mp <| ho.resolve_right (mul_ne_zero exactPrice_const0.ne_zero
      (add_pos Loom.N_pos one_pos).ne')
  let z := chart d x
  have h := hx.safe.near.ledger
  have hf : factor x * z.Δ⁻¹ = Lit.x.Δ⁻¹ := by
    have h₂ := lit_ledger
    calc
      _ = ((x.put Lit.x).d0 * z.Δ / (Lit.x.d0 * Lit.x.Δ)) * z.Δ⁻¹ := rfl
      _ = _ := by
        rw [he]
        rw [mul_div_mul_left _ _ h₂.d0.ne_zero, div_mul_eq_mul_div, mul_inv_cancel₀ h.Δ.ne_zero,
          one_div]
  have gr (a : K) : factor x * (z.Δ * a)⁻¹ = (Lit.x.Δ * a)⁻¹ := by
    rw [mul_inv, mul_inv, ← mul_assoc, hf]
  refine Speed.ext he ?_ (Phase.ext fun i => ?_)
  · change (spin d x * z.rate) • axisZ = _
    rw [goal_Ω, spin, mul_comm (factor x), mul_assoc, Sh.rate, gr]
    rfl
  · change z.phases i = _
    rw [z.phases_of_lifts h.frequencies, goal_ν hx.schedule]
    have m : factor x * (z.u i)⁻¹ = (Lit.x.u i)⁻¹ := by
      rw [Sh.u, Sh.u, mul_assoc z.Δ, mul_assoc Lit.x.Δ, gr]
    change (z.u i)⁻¹ • (factor x • (Lit.x.nu i + d.2 i)) = _
    rw [smul_smul, mul_comm, m]

/-! ### Comparison with the raw equations -/

/-- Scalar row compared to difference of averages, at the actual chart and the base. -/
theorem Macro.drift_close [SiteTheory] (hx : Macro e r d x) :
    Price Jj (drift x - (average (chart d x).σ - average Lit.x.σ)) := by
  let z := chart d x
  let D (y : Sh) := y.d0 - const0 * Vapor.mass y.σ
  have hp : Price 0 (D z - D Lit.x) :=
    hx.safe.near.ledger.offset.sub lit_ledger.offset
  have he : drift x - (average z.σ - average Lit.x.σ) =
      (D z - D Lit.x) / (const0 * (Loom.N + 1)) := by
    unfold D
    rw [sub_sub_sub_comm z.d0, ← mul_sub]
    rw [sub_div (z.d0 - _), mul_div_mul_left _ _ exactPrice_const0.ne_zero]
    rw [average, average, ← sub_div (Vapor.mass _)]
    rfl
  change Price _ (drift x - (average z.σ - _))
  rw [he]
  exact (hp.div (exactPrice_const0.mul count_price).low).mono (by price [])

/-- Raw comparison for a ticket entered relative to the lit station
versus the corresponding displacement around the model origin. -/
theorem raw_shift [LoftLaws] [ArcTheory] [IntegrationTheory] [SiteTheory]
    {u : Ticket} (hr : TierOK r) (hu : Ticket.wallet e r span u) :
    Price (0.0009 * Jj)
      (raw (chart 0 (base + u)) - raw ((origin + u).put Loft.o)) := by
  let y := (origin + u).put Loft.o
  let z := chart 0 (base + u)
  have hm : Macro e r 0 (base + u) :=
    ⟨hr, .zero, by rwa [add_sub_cancel_left]⟩
  have hz : z ∈ (Sh.fitsWallet e r).ball apron Loft.o := by
    rw [← Sh.yard_eq hr.acre]
    exact hm.safe.near
  have hy : y ∈ (Sh.fitsWallet e r).ball apron Loft.o := by
    dsimp only [y]
    rw [Wallet.mem_ball, Ticket.put_sub_ref]
    rw [show Ticket.pick Loft.o = origin from rfl, add_sub_cancel_left]
    exact (Ticket.wallet_put hr.acre hu).mono (by price [])
  have hw : Sh.fitsWallet e r (0.001 * Jj) (z - y) := by
    rw [Wallet.mem_ball] at hy hz
    have hf := ((Sh.fitsWallet_iff hr.acre).mp (hz.sub_trans hy.sub_symm)).1
    rw [Sh.fitsWallet_iff hr.acre]
    refine ⟨hf, (hm.nu_change_zero.mono (by price [])).sub_trans ?_⟩
    dsimp only [y]
    rw [Ticket.add_put_const, Ticket.add_put_const, add_sub_add_right_eq_sub]
    exact ClockNear.price
  exact ((raw_regular hr.acre).lip hz hy hw).price.mono (by price [])

end Staging

end

public section
namespace Staging

open ZoomCalc Engine

variable [Request] [Design] [Block] [Loom]

@[expose] section

-- Scales for the local nonlinear inverse.

abbrev charge : ℝ := (s 211 : ℝ) * s 800
abbrev tightPrice : ℝ := (s 214 : ℝ) * s 800
abbrev startPrice : ℝ := (s 216 : ℝ) * s 800
abbrev schedulePrice : ℝ := (s 218 : ℝ) * s 800

variable [Loft] [Lit]

abbrev Micro := Patch charge
abbrev TightPatch := Patch tightPrice

def onlyToll (w : Site → Knobs) : Ticket :=
  ⟨0,0,0,w⟩

end

variable [Loft] [Lit]

variable {e : Bool} {r : ℝ} {d : Adjust} {x : Ticket}

theorem Micro.macro_patch (hx : Micro e r d x) : Macro e r d x :=
  hx.mono (by price [])

theorem TightPatch.micro (hx : TightPatch e r d x) : Micro e r d x :=
  hx.mono (by price [])

variable [Vapor] [Through] [Tide] [Keys]

/-- Estimates for the nonlinear residual. `f` usable on micro patch;
`g` bare residual (controls off), needed only at zero schedule change. -/
structure Stable (f : Adjust → Ticket → Loss) (g : Ticket → Loss) : Prop where
  coated : Coated charge (-(c 140 : ℝ)) f
  fits {e : Bool} {r : ℝ} {d : Adjust} {x : Ticket} :
    Micro e r d x → Loss.Fits e r (f d x)
  zero : f 0 base = 0

  off {e : Bool} {r : ℝ} {x : Ticket} :
    Micro e r 0 x → x.ctrl = 0 → f 0 x = g x
  hol {e : Bool} {r : ℝ} {x : K → Ticket} :
    (∀ t ∈ delta, Macro e r 0 (x t)) → Arc x → Arc (fun t => g (x t))

  /-- Compare on macro patch, ignoring constant offset. -/
  compare : ∃ k : Loss, ∀ {e r x}, Macro e r 0 x →
    Price (0.0003 * Jj) (g x + k - raw (chart 0 x))
  /-- Special pure-control estimate right at the base. -/
  insertion {w : Site → Knobs} {y : Loss} :
    Lifts w → Price charge w → HasDifZ (f 0) base (onlyToll w) y →
    Price (charge + 0.0001 * Jj) (y - toll (onlyToll w))

namespace Stable

variable [GradeLaw]
variable {f : Adjust → Ticket → Loss} {g : Ticket → Loss}
variable (hf : Stable f g)
include hf

private theorem regular (hr : TierOK r) (hd : schedule charge d) :
    OnBall (Ticket.wallet e r) (Loss.wallet e r)
      charge (-(c 140 : ℝ)) (f d) base :=
  OnBall.of_bound
    (fun _ hx hm => hf.coated.arc (fun _ ht => ⟨hr, hd, hm ht⟩) (.const _) hx)
    (fun _ hx =>
      have h : Micro e r d _ := ⟨hr,hd,hx⟩
      (Loss.wallet_iff hr.acre).mpr ⟨hf.fits h, hf.coated.bound h⟩)

variable [ModelLaw] [ArcTheory]

/-! ### Differential comparison

First treat directions without controls. We don't have estimates
on `f` outside a microscopic patch, but in these directions it's
equal to `g`. The approximation `compare` on the macro patch gives
a good comparison of differentials. See `off_line`.
-/

section
variable [HullLaw] [LoftLaws] [ClockNear] [RawAD] [SiteTheory] [IntegrationTheory]
variable (hr : TierOK r) {v : Ticket} (hv : Ticket.wallet e r span v) (ho : v.ctrl = 0)
include hr hv ho

private theorem off_line :
    Price (0.0003 * Jj) (difZ (f 0) base v - difZ model origin v) := by
  obtain ⟨k, hk⟩ := hf.compare
  let F (t : K) := g (base + t • v)
  let G (t : K) := model (origin + t • v)
  have hmodel := ModelLaw.regular e hr.acre
  have hu {t : K} (ht : t ∈ delta) : Ticket.wallet e r span (t • v) :=
    hv.smul0 (mem_delta.mp ht).price
  have hx {t : K} (ht : t ∈ delta) : Macro e r 0 (base + t • v) :=
    ⟨hr, .zero, by rw [add_sub_cancel_left]; exact hu ht⟩
  have hm : ArcBall (.cash Loss) (0.0003 * Jj) (fun t => F t + k - G t) := by
    have hstep := Arc.id.gsmul (.const v)
    have aF : Arc F := hf.hol (fun _ ht => hx ht) ((Arc.const _).gadd hstep)
    have aG : Arc G := by
      refine hmodel.hol ((Arc.const _).gadd hstep) fun t ht => ?_
      rw [Wallet.mem_ball, add_sub_cancel_left]
      exact (hu ht).mono (by price [])
    refine ⟨(aF.gadd (.const _)).gsub aG, fun t ht => ?_⟩
    have he : G t = raw ((origin + t • v).put Loft.o) := by
      dsimp only [G]
      rw [model_eq, toll_zero, add_zero]
      rw [Ticket.add_ctrl, Ticket.smul_ctrl, ho, smul_zero, add_zero]
      rfl
    rw [he, Wallet.cash_iff]
    exact (hk (hx ht)).sub_trans ((raw_shift hr (hu ht)).mono (by price []))
  have dF : HasDifZ F 0 1 (difZ (f 0) base v) := by
    apply ((hf.regular hr .zero).hasDifZ Wallet.ball_self hv.has).congr_line
    refine (eventually_high_nhdsZ charge).mono fun t ht => ?_
    rw [sub_zero] at ht
    rw [zero_add, smul_eq_mul, mul_one]
    apply hf.off (e := e) (r := r)
    · refine ⟨hr, .zero, ?_⟩
      rw [add_sub_cancel_left]
      exact (hv.smul ht.price).mono (by price [])
    · rw [Ticket.add_ctrl, Ticket.smul_ctrl, ho, smul_zero, add_zero]
      rfl
  have dG : HasDifZ G 0 1 (difZ model origin v) := by
    apply (hmodel.hasDifZ Wallet.ball_self hv.has).congr_line
    exact Filter.Eventually.of_forall fun t => by rw [zero_add, smul_eq_mul, mul_one]
  have hp := (hm.deriv.bound 0 zero_mem_delta).price
  rwa [((dF.add (.const k)).sub dG).difZ, add_zero] at hp

end

-- On the complementary directions the model varies just by the toll.

omit hf [Lit] [ModelLaw] [GradeLaw] [ArcTheory] in
private theorem pure_model (w) :
    difZ model origin (onlyToll w) = toll (onlyToll w) := by
  apply HasDifZ.difZ
  intro p
  refine ⟨0, fun t _ ht => ?_⟩
  have h : (onlyToll w).put 0 = 0 := rfl
  have ht' : (t • onlyToll w).put 0 = 0 := by
    simpa only [h, smul_zero] using Ticket.smul_put (onlyToll w) t 0
  rw [model_eq, model_eq origin, Ticket.add_put_const, ht', add_zero, toll_add, toll_smul,
    ← add_assoc, add_sub_cancel_left, inv_smul_smul₀ ht, sub_self]
  exact .zero

section
variable [HullLaw] [LoftLaws] [ClockNear] [RawAD] [SiteTheory] [IntegrationTheory]

private theorem compare_derivative (hr : TierOK r) {v : Ticket} (hv : Ticket.wallet e r 0 v) :
    Loss.wallet e r ((c 70 : ℝ) + 1) (difZ (f 0) base v - difZ model origin v) := by
  have hF := hf.regular (e := e) hr (d := 0) .zero
  have hG := ModelLaw.regular e hr.acre
  let q := (c 70 : ℝ) + 1

  -- Reduce to price comparison for input of specified norm.
  have step {p : ℝ} {v : Ticket} (hv : Ticket.wallet e r 0 v)
      (hp : ∀ u, u = mon p • v → Ticket.wallet e r p u →
        Price (p + q) (difZ (f 0) base u - difZ model origin u)) :
      Loss.wallet e r q (difZ (f 0) base v - difZ model origin v) := by
    apply (Wallet.smul_iff (.mon p)).mp
    rw [smul_sub, ← hF.difZ_smul Wallet.ball_self hv.has,
      ← hG.difZ_smul Wallet.ball_self hv.has]
    have hu := hv.smul (.mon p)
    rw [add_zero] at hu
    have hm := (hF.derivative Wallet.ball_self hu).has.sub
      (hG.derivative Wallet.ball_self hu).has
    exact (Loss.wallet_iff hr.acre).mpr ⟨Loss.fits_of_has hr.acre hm, hp _ rfl hu⟩

  -- Split pure control and control-free parts.
  let z := onlyToll v.ctrl
  have hc := (Ticket.fits_of_has hr.acre hv.has).ctrl
  have hz : Ticket.wallet e r 0 z := by
    have hz₀ := Ticket.fits_of_has hr.acre (ext := e) (x := 0) .zero
    exact (Ticket.wallet_iff hr.acre).mpr ⟨{ hz₀ with ctrl := hc },
      Ticket.price_iff.mpr ⟨Price.zero, Price.zero, Price.zero, Ticket.eye_ctrl.price hv.price⟩⟩
  have hy := hv.sub hz
  rw [← sub_add_cancel v z, hF.difZ_add Wallet.ball_self hy.has hz.has,
    hG.difZ_add Wallet.ball_self hy.has hz.has, add_sub_add_comm]
  refine (step (p := span) hy ?_).add (step (p := charge) hz ?_)
  · rintro _ rfl hu
    refine (hf.off_line hr hu ?_).mono (by unfold q; price [])
    rw [Ticket.smul_ctrl, Ticket.sub_ctrl, show z.ctrl = v.ctrl from rfl, sub_self, smul_zero]
  · intro u he hu
    have eh : u = onlyToll u.ctrl := by
      rw [he]
      refine Ticket.ext ?_ ?_ ?_ rfl
      · exact smul_zero _
      · exact smul_zero _
      · exact smul_zero _
    have dh := hF.hasDifZ Wallet.ball_self hu.has
    have dg := pure_model u.ctrl
    rw [eh] at dh
    rw [eh, dg]
    exact (hf.insertion (Ticket.fits_of_has hr.acre hu.has).ctrl
      (Ticket.eye_ctrl.price hu.price) dh).mono (by unfold q; price [])

end

/-! ### Solution with prescribed schedule -/

section
omit [ModelLaw]

private theorem schedule_error (hr : TierOK r) (hd : schedule schedulePrice d)
    (hx : x ∈ (Ticket.wallet e r).ball charge base) :
    Loss.wallet e r startPrice (f d x - f 0 x) := by
  have hq : Micro e r d x := ⟨hr,hd.mono (by price []),hx⟩
  have hz : Micro e r 0 x := ⟨hr,.zero,hx⟩
  let a := hr.acre
  have hu := hf.coated
  have hp := hu.lip hq hz (p' := schedulePrice) (by rw [sub_zero]; exact hd.price)
    (by rw [sub_self]; exact .zero)
  have hy := (Loss.wallet_iff a).mpr ⟨hf.fits hq, hu.bound hq⟩
  have hy₀ := (Loss.wallet_iff a).mpr ⟨hf.fits hz, hu.bound hz⟩
  exact (Loss.wallet_iff a).mpr ⟨Loss.fits_of_has a (hy.sub hy₀).has, hp.mono (by price [])⟩

theorem initial (hr : TierOK r) (hd : schedule schedulePrice d) :
    Loss.wallet e r startPrice (f d base) := by
  simpa only [hf.zero, sub_zero] using hf.schedule_error (e := e) hr hd Wallet.ball_self

end

variable [HullLaw] [LoftLaws] [ClockNear] [RawAD] [SiteTheory] [IntegrationTheory]
variable [LocalRank] [MomentSolve]

/-- Nonlinear inverse at prescribed increments. Allow a packet
right-hand side (to be used in high-order corrections). The
correction stays in the satellite cone. -/
theorem solve {room} (useRoom : useRoom room) (hd : schedule schedulePrice d)
    (hx : TightPatch e room.lo d x)
    {y : Loss} {p} (hp : startPrice ≤ p)
    (he : Loss.wallet e room.lo p (f d x - y)) :
    ∃ x', TightPatch e room.hi d x' ∧ f d x' = y ∧ x' - x ∈ Ticket.Cone room ∧
      Price (p - c 70) (x' - x) := by
  let U := Set.Icc room.lo room.hi
  have tier {r} (hr : r ∈ U) : TierOK r :=
    ⟨useRoom.lo.1.trans hr.1, hr.2.trans useRoom.hi.2⟩
  have hd' : schedule charge d := hd.mono (by price [])
  have ha := (advance_model useRoom e).transfer_difZ
    (fun _ hr => ModelLaw.regular e (tier hr).acre)
    (fun _ hr => hf.regular (tier hr) .zero)
    (fun _ hr _ hv => hf.compare_derivative (tier hr) hv)
  have hb := ha.perturb (f' := f d)
    (fun _ hr => hf.regular (tier hr) .zero)
    (fun _ hr => OnBall.of_bound
      ((hf.regular (tier hr) hd').hol.gsub (hf.regular (tier hr) .zero).hol)
      (fun _ hv => hf.schedule_error (tier hr) hd hv))
    (by price [])
  have sub : U ⊆ acres := fun _ hr => (tier hr).acre
  have hpay : tightPrice ≤ p - c 70 := by price [hp]
  obtain ⟨x', hfx, hc, hu⟩ := hb.solve (GradeLaw.cone room) one_pos
    ((Ticket.wallet_mono e).mono sub) ((Loss.wallet_mono e).mono sub)
    (fun _ hr => hf.regular (tier hr) hd')
    (by price []) (by price []) hpay le_rfl room.space.2.1 le_rfl hx.ticket he
  have hx₁ := hx.extend useRoom.hi le_rfl room.space.2.1.le
  exact ⟨x', ⟨useRoom.hi,hx.schedule,(hu.mono hpay).sub_trans hx₁.ticket⟩, hfx, hc, hu.price⟩

end Stable
end Staging

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
