module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Balance
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.TailBound
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterTemperatures
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecenteringSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakageProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.TransportLeakageProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CardProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsResults

/-!
Explicit calibration rate for the HodgeBounds gate estimate of *Arithmetic estimates* (used in Zilber–Pink §§L,T).

Adapting release PeriodBounds HodgeBounds modules:
* RecenteringSystem (balance assembly; drying);
* InitialDecayBound (quenching and leak);
* PeriodBounds.HodgeBounds.Lift.CostReduction (refund calculation, copied below).
Inherits their credits including outside-TR methods; modifications including power rates.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Calibration
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence
open HodgeBounds ShearCalibration OAI.NumberTheory.Transcendence.Schanuel Circuit Filter SurfaceEnergy.JetCost SurfaceMetric

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Portage.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TabIsometry.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.H6Bound.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Rebate.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Broker.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Piermaster.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Purser.holds

@[expose] public def Rate (p : ℝ) : Prop :=
  ∀ (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    (t : Therm) (L : ℕ) (D R ε δ η : ℝ),
    1 < F.k → t.width ≤ p → (L : ℝ) ≤ p → 1 ≤ D → D ≤ p → 1 ≤ R → R ≤ p →
    0 < ε → ε ≤ 1 → 0 < η → η ≤ δ → δ * p^20 ≤ ε^3 → 1 ≤ (δ*η) * Real.log F.k →
    Balance F t L D R ε δ η

open Lift in
lemma refund {C D : ℝ} :
    Refund C D (tariff C D) := by
  constructor
  intro _ s _ he _ _ hd _ _ _ _ _ cof _ _ _ edge tw t ht small _ _ _ h
  have b := Broker.book C D s he hd ⟨t,ht⟩ small
  obtain ⟨T,log⟩ := b.writes cof edge tw h
  have split := Purser.split (Piermaster.waybill log)
  exact ⟨split.easy, fun host _ _ ha hb _ _ hf hg => (b.convert_bill (split.bound host ha hb hf hg)).1,
    fun host _ _ ha hb _ _ hf hg => (b.convert_bill (split.aid host ha hb hf hg)).1⟩

lemma quench {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {t : Therm} {R e q : ℝ} (hk : 1 < F.k) (hq : 100 ≤ q)
    (r : R ≤ q) (u : t.width ≤ q) (he : 0 < e) :
    InitialDecayBound F t R (q^3) e := by
  let D := q^2
  let H := q^2 / 40
  have d : 0 < D := by unfold D; positivity
  have h : 0 < H := by unfold H; positivity
  rw [show q^3 = 40 * H * √D by unfold D H; rw [Real.sqrt_sq (by linarith)]; ring]
  intro X _ _ w J j jr x hx p
  have wd := w.trans (mul_le_mul_of_nonneg_right (show 2*R ≤ D by unfold D; nlinarith)
    (Real.log_pos hk).le)
  have shifted := (debut_caps j hx).mono le_rfl (show _ ≤ H by unfold H; nlinarith)
  have basic : p.G.ShearControl (debut p.G t J x) 0 H :=
    ⟨p.G.record_lower le_rfl shifted, p.G.record_upper shifted⟩
  filter_upwards [Visor.compactTail hk p d.le h.le wd
    (s := {debut p.G t J x}) isCompact_singleton (by simpa using basic) he] with c hc
  specialize hc _ rfl
  rw [Visor.floorState, ThermalInput.sheet, F.flask_zero] at hc
  exact hc

lemma leak {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    {D D' e δ η} (hk : 1 < F.k) (slot : H6 D D' F.k)
    (he : 0 < η) (sm : η ≤ δ) (hx : δ * (2 * Lift.tariff D D') ≤ e) :
    EdgeTransfer F D D' η δ e := by
  obtain ⟨_,_,_,amp⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification.holds
  intro X Y
    _ _ U p finite _ _ R τ a b edge n t ht hi A ready x y cost
  have tw : Twins U (R.b a) (R.b b) (-D'*F.k) :=
    slot.twins ⟨edge.ball_left,edge.ball_right,edge.sep⟩
  have s : Lift.Scale F := ⟨hk, ThermalInput.MatchedTemperature.charge⟩
  have tally := refund.pay s he (Lift.Rebate.beats_tuned s he n) finite edge tw ht hi ready
  have slip := tally.bound AuxiliaryCompletion.hosted x.ample_cell y.ample_cell
    (f := fun γ => run (penNib F n (τ γ)) x)
    (g := fun γ => run (penNib F n (τ γ)) y)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨ample_shell (amp _) x.ample_cell _,ample_shell (amp _) y.ample_cell _,tally.easy,?_⟩
  refine (slip.use (δ := 2*δ) (by linarith) (cost.trans ?_)).trans ?_
  · apply le_of_eq; ring
  · gcongr
    · exact (uMac_pos hk _).le
    linarith

lemma rescale {D c k : ℝ} (hd : 1 ≤ D) (hk : 0 < k) (h : H6 1 c (D*k)) :
    H6 D (c*D) k where
  twins := by
    intro U a b straits
    rw [show -(c*D)*k = -c*(D*k) by ring]
    apply h.twins
    rcases straits with ⟨l,r,w⟩
    constructor <;> rw [show -(1:ℝ)*(D*k) = -D*k by ring] <;> assumption
  billed := by
    intro _ U p A _ X _ _ ρ f hp eqv lip r τ agr x y straits
    have adj : Straits U (p x) (p y) 1 (D*k) := by
      rcases straits with ⟨l,r,w⟩
      constructor <;> rw [show -(1:ℝ)*(D*k) = -D*k by ring] <;> assumption
    have le : Real.exp (-(D*k)) ≤ Real.exp (-k) := by
      rw [Real.exp_le_exp]
      nlinarith
    obtain ⟨a,b,cost⟩ := h.billed hp eqv (by simpa using lip) r τ agr adj
    rw [show -(c*D)*k = -c*(D*k) by ring]
    exact ⟨a.trans (by gcongr), fun J => (b J).trans (by gcongr), fun G hg ht J T ha hb =>
      (cost G hg ht J T ha hb).trans (by gcongr)⟩

lemma dry {k d : ℝ} (hk : 1 < k) (big : 1 ≤ d * Real.log k) :
    ExponentialSlack k d := by
  intro x y hy hx
  have pos : 0 < k := by linarith
  rw [← mul_div_assoc, le_div_iff₀ pos] at hy
  have exp : Real.exp (-k) * k ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp k]
  have h : k*x < 4*d*Real.log k := by
    linarith [mul_le_mul_of_nonneg_left hx pos.le]
  linear_combination (k/2)*h

lemma buffer {p δ ε : ℝ} {L : ℕ} (hp : 100 ≤ p) (ld : (L:ℝ) ≤ p)
    (h : 0 < δ) (he : 0 < ε) (le : ε ≤ 1) (small : δ*p^20 ≤ ε^3) :
    Buffer L (p^3) (ε/3) (δ*p^6) := by
  have pone : 1 ≤ p := by linarith
  have bound : 100 * (δ*p^6) ≤ ε := calc
    _ ≤ p^14 * (δ*p^6) := by
      gcongr
      exact hp.trans (le_self_pow₀ pone (by decide))
    _ ≤ ε^3 := by linear_combination small
    _ ≤ ε := pow_le_of_le_one he.le le (by decide)
  refine ⟨by positivity, by linarith, ε/p^4, by positivity, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ p*p * (δ*p^6) * (p^4)^3 := by gcongr; linarith
      _ ≤ ε^3 := by linear_combination small
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith [one_le_pow₀ pone (n := 3)])
  · rw [show 2*(ε/p^4)*(2*p^3) = 4*ε/p by field_simp;ring]
    have : 4*ε/p ≤ ε/8 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith

lemma tariff {p c D : ℝ} (hp : 100000 ≤ p)
    (cl : 1 ≤ c) (ch : c ≤ p) (dl : 1 ≤ D) (dh : D ≤ p) :
    2 * Lift.tariff D (c*D) ≤ p^6 := by
  unfold Lift.tariff Lift.draft
  rw [abs_of_nonneg (show 0 ≤ D by linarith), abs_of_nonneg (by positivity)]
  have sq : 1+D ≤ p^2 := by nlinarith
  have cub : 2+D+c*D ≤ p^3 := by nlinarith [mul_nonneg (sq_nonneg p) (show 0 ≤ p-2 by linarith)]
  calc
    _ = 32768 * (2+D+c*D)*(1+D) := by ring
    _ ≤ p * p^3 * p^2 := by gcongr; linarith
    _ = p^6 := by ring

public theorem balanced :
    ∃ C : ℕ, ∀ p : ℝ, C ≤ p → Rate p := by
  obtain ⟨c,cl,event⟩ := ((eventually_ge_atTop 1).and (H6Bound.estimate 1)).exists
  obtain ⟨b,hb⟩ := eventually_atTop.mp event
  obtain ⟨C,hC⟩ := exists_nat_gt (max 100000 (max c b))
  refine ⟨C, ?_⟩
  intro p cp F _ _ _ t L D R ε δ η hk width ll dl dh _ rh he le pos lt small big
  obtain ⟨pp,ch,bh⟩ : 100000 ≤ p ∧ c ≤ p ∧ b ≤ p := by
    simpa using hC.le.trans cp
  have pone : 1 ≤ p := by linarith
  let e := δ * p^6
  have hd : 0 < δ := pos.trans_le lt
  have d : δ ≤ e := le_mul_of_one_le_right hd.le (one_le_pow₀ pone)
  have safe := buffer (by linarith) ll hd he le small
  have lg := (Real.log_pos hk).le
  have lower : 1 ≤ δ * √(Real.log F.k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow, mul_pow, Real.sq_sqrt lg, pow_two]
    exact big.trans (by gcongr)
  have col : p < e * √(Real.log F.k) := calc
    _ < p^6 := by exact lt_self_pow₀ (by linarith) (by decide)
    _ ≤ p^6 * (δ * √(Real.log F.k)) := le_mul_of_one_le_right (by positivity) lower
    _ = _ := by unfold e; ring
  have large : b ≤ D*F.k := calc
    b ≤ p := bh
    _ ≤ _ := col.le
    _ ≤ D * √(Real.log F.k) := by
      gcongr
      exact safe.le.trans (by linarith)
    _ ≤ _ := by
      gcongr
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by
        nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < F.k)]⟩
  have slot := rescale dl (by linarith) (hb _ large)
  obtain ⟨_,_,_,amp⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.Amplification.holds
  obtain ⟨_,_,_,leakageLaw⟩ := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.DoubleLeakage.holds
  have hot : GateConditions F D η δ e :=
    ⟨amp _, leakageLaw _, hk, dh.trans_lt col, ⟨_,slot,leak hk slot pos lt
      (mul_le_mul_of_nonneg_left (tariff pp cl ch dl dh) hd.le)⟩, dry hk big⟩
  intro X Y _ _ _ _ wX wY
  exact hot.balance (t := t) (R := R) (quench hk (by linarith) rh width (hd.trans_le d)) safe d wX wY

end OAI.AlgebraicGeometry.ZilberPink.Grid.Calibration
