module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk.FifthCloseOrder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQSense
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlannerSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCodeSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCloseFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewWorkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels

/-!
# Controller implementation

Given the interior engine estimates, wave contracts, and equipment
executing our bus program, build the loop and prove its contraction
criterion. See `Close.Order`.

* Memory filter: a short sum with one deferral exactly inverts
  epoch differences modified by the write. Need both directions.
* Stream operations, template codec, and ball accounting.
* Rewinding (finding loop coordinates) regular at rough inputs.
  Rolling (the nominal engine response with ideal mail) regular
  and priced at unit-loop inputs.
* The two inverse identities. The key invariant is `Turn.read`:
  what we read from issued memory agrees with `trueRead`, reflecting
  both frame transport **and** the jumps.
* Hence accuracy of the forecast depends just on gap report accuracy.
  The issued cuts carry commands as required, and all parts of the
  loop step have gain.

The controller in `feedback` uses only delayed inputs; the proof
uses non-delayed operations on histories with tight bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped EvRW StableAttractors.Price
open ER Fifth

variable [Epoch]

/-- Ingredients for controller analysis. -/
public class ControlKit : Prop extends SenseQ, SamplePlan, ResetKit, BusCode where
  geometry : Rims
  inverse : EngineInverse respond
  engine (x : ℝ) : eps0 ≤ x → x ≤ 0.05 → EngineKit x
  acc {x y : ℝ} {f : ℋ TenF} : accGood x f → x ≤ y → accGood y f
  gear : ∃ C, Ev (Gear C)
  lag : Cv (delay probeLag) (j / κ)
  var_congr {h g : ℋ TenF} {m n : ℋ (ℤ → ℝ)} :
    (workV 20).Cap 2 h → (workV 20).Null (h-g) → (View.all K ℤ).Tiny (m-n) →
    (workV 20).Null (varF h m - varF g n)
  slot {f : ℋ TenF} :
    Slot 0 (-uBudget - 0.04) f → Slot 0 (-uBudget) (K.val ^ (0.01 : ℝ) • f)

/-! ## Memory filter: inversion -/

open Finset

section
variable [Cur]

lemma base_dvd (i : ℤ) : B ∣ base i := by
  simp only [base, Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self,
    Int.zero_emod]

lemma base_le (i : ℤ) : base i ≤ i :=
  sub_le_self _ (Int.emod_nonneg _ B_pos.ne')

lemma base_gt (i : ℤ) : i - B < base i :=
  sub_lt_sub_left (Int.emod_lt_of_pos i B_pos) i

lemma base_add (i : ℤ) {k : ℤ} (hk : B ∣ k) : base (i+k) = base i + k := by
  simp only [base, Int.add_emod, Int.emod_eq_zero_of_dvd hk, add_zero, Int.emod_emod]
  abel

variable {i j k : ℤ}

lemma base_unique (hi : j ≤ i) (hi' : i < j+B) (hj : B ∣ j) : base i = j := by
  have he : base (i-j) = 0 := by
    rw [base, Int.emod_eq_of_lt (by omega) (by omega), sub_self]
  simpa only [sub_add_cancel, he, zero_add] using base_add (i-j) hj

lemma window_mem (i : ℤ) : base i ∈ window i :=
  mem_Ioc.mpr ⟨sub_lt_self _ B_pos, base_le i⟩

lemma window_dvd (hw : j ∈ window i) (h : B ∣ j) : base i = j := by
  obtain ⟨hw, hj⟩ := mem_Ioc.mp hw
  have hd := dvd_sub (base_dvd i) h
  rcases le_or_gt (base i) j with hle | hlt
  · exact base_unique hj (by have := base_gt i; omega) h
  · have := Int.le_of_dvd (sub_pos.mpr hlt) hd
    omega

lemma window_bounds (hw : j ∈ window i) : i - 2*B < j ∧ j ≤ i := by
  have := base_gt i
  obtain ⟨hw, hj⟩ := mem_Ioc.mp hw
  omega

lemma window_add (hk : B ∣ k) : j+k ∈ window (i+k) ↔ j ∈ window i := by
  simp only [window, mem_Ioc, base_add _ hk]
  omega

omit [Cur] in
lemma sum_top (h : j < i) (f : Feed) :
    ∑ l ∈ Ioc j i, f l = f i + ∑ l ∈ Ioc j (i-1), f l := by
  have : Ioc j i = insert i (Ioc j (i-1)) := by ext; simp; omega
  rw [this, sum_insert (by simp)]

omit [Cur] in
lemma telescope (h : j ≤ i) (f : Feed) :
    ∑ l ∈ Ioc j i, (f l - f (l-1)) = f i - f j := by
  induction i, h using Int.leInduction with
  | base => simp
  | succ i h ih =>
    rw [sum_top (by omega), add_sub_cancel_right, ih]
    abel

variable {C : ℝ} (hg : Gear C) (f : Feed)
include hg

lemma carry_mix (u : FVec) : carry (i-j) (carry (j-k) u) = carry (i-k) u := by
  rw [← hg.carry_add, sub_add_sub_cancel]

/-- Only one deferred term is read in a window. It cancels the left
boundary term in the ordinary telescoping sum. -/
lemma predict_charge : predict (charge f) = f := by
  funext i
  simp only [predict, charge, map_add, map_sub, sum_add_distrib]
  have hh (j : ℤ) :
      carry (i-j) (carry 1 (f (j-1))) = carry (i-(j-1)) (f (j-1)) := by
    simpa using carry_mix (i := i) (j := j) (k := j-1) hg (f (j-1))
  simp_rw [hh]
  erw [telescope (le_trans (sub_le_self _ B_pos.le) (base_le i)) (fun j => carry (i-j) (f j)),
      sum_eq_single_of_mem _ (window_mem i)]
  · rw [defer, token, ite_eq_left (base_dvd _), sub_self, hg.carry_zero, ← hg.carry_add,
        show i - (base i - B) = i - base i + B by abel, sub_add_cancel]
  · intro j hj hne
    rw [defer, token, ite_eq_right (fun h => hne (window_dvd hj h).symm),
        zero_apply, map_zero]

lemma carry_predict (i j : ℤ) :
    carry j (predict f (i-j)) = ∑ k ∈ window (i-j), carry (i-k) (f k) := by
  rw [predict, map_sum]
  refine sum_congr rfl fun k _ => ?_
  simpa using carry_mix (i := i) (j := i-j) (k := k) hg (f k)

/-- In advancing from the previous epoch, we drop one subwindow
if at a batch boundary; this is exactly the deferred term. -/
lemma charge_predict : charge (predict f) = f := by
  funext i
  rw [charge, defer, token, DFunLike.ite_apply, zero_apply,
      carry_predict hg, carry_predict hg]
  unfold predict window
  have ha := base_le i
  have hb := base_gt i
  have hp := B_pos
  rw [sum_top (by omega), sub_self, hg.carry_zero]
  by_cases hd : B ∣ i
  · have hd' := dvd_sub hd (dvd_refl B)
    rw [ite_eq_left hd, base_unique le_rfl (by omega) hd, base_unique le_rfl (by omega) hd',
      base_unique (by omega) (by omega) hd',
      ← Ioc_union_Ioc_eq_Ioc (a := i-B-B) (b := i-B) (c := i-1) (by omega) (by omega),
      sum_union]
    · abel
    · simp only [disjoint_left, mem_Ioc]; omega
  · have : base i ≠ i := fun h => hd (h ▸ base_dvd i)
    rw [ite_eq_right hd, base_unique (i := i-1) (by omega) (by omega) (base_dvd i)]
    abel

omit hg

lemma predict_translate (hk : B ∣ k) :
    predict f (i+k) = predict (fun j => f (j+k)) i := by
  unfold predict
  symm
  refine sum_nbij' (· + k) (· - k) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => (window_add hk).mpr h
  · intro j h
    simpa using (window_add (j := j-k) hk).mp (by simpa using h)
  · simp
  · simp
  · simp

lemma defer_translate (hk : B ∣ k) :
    defer f (i+k) = defer (fun j => f (j+k)) i := by
  simp [defer, token, dvd_add_left hk, add_sub_right_comm]

lemma predict_lin : IsLinearMap ℝ predict where
  map_add f g := by ext1; simp [predict, sum_add_distrib]
  map_smul r f := by ext1; simp [predict, smul_sum]

lemma defer_lin : IsLinearMap ℝ defer where
  map_add f g := by funext i; simp [defer]
  map_smul r f := by funext i; simp [defer]

end

/-! ## Stream bounds, synchronization and plots -/

local notation:50 f:51 " ≈ₖ " g:51 => (Scale.Negl K (f - g))

variable {p r : ℝ} {τ : RefTime}

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Epoch] in
lemma map_negl {L : ℋ (E →L[ℝ] F)} (hL : K.Bd p L) {u v : ℋ E} (h : u ≈ₖ v) :
    L u ≈ₖ L v := by
  intro c
  simpa using hL.clm_apply (h (c-p))

/-- Components of stream regularity. -/
def StreamBd (p : ℝ) (f : ℋ (ℤ → E)) : Prop :=
  ∀ i : ℋ ℤ, K.Bd p (f i)

def StreamPlot (f : ℋ (ℝ → ℤ → E)) : Prop :=
  ∀ i : ℋ ℤ, K.Plot .arc (fun t => f t i)

end

section
omit [Epoch]
variable {E : Type} [NormedAddCommGroup E]
variable {f g : ℋ (ℤ → E)}

lemma StreamBd.grow (hf : StreamBd p f) (h : p ≤ r) : StreamBd r f :=
  fun i => (hf i).mono h

lemma StreamBd.add (hf : StreamBd p f) (hg : StreamBd p g) : StreamBd p (f+g) :=
  fun i => (hf i).add (hg i)

lemma StreamBd.sub (hf : StreamBd p f) (hg : StreamBd p g) : StreamBd p (f-g) :=
  fun i => (hf i).sub (hg i)

end

section
variable {E : Type} [NormedAddCommGroup E]
variable {f g f' g' : ℋ (ℤ → E)}

lemma sync_add (hf : τ.Sync f f') (hg : τ.Sync g g') :
    τ.Sync (f+g) (f'+g') :=
  fun i hi => ((hf i hi).add (hg i hi)).congr (.all (sub_add_sub_comm ..))

lemma sync_zero : τ.Sync (0 : ℋ (ℤ → E)) 0 := by
  intro i _
  simp only [Pi.zero_apply, sub_self]
  exact .zero

lemma sync_sub (hf : τ.Sync f f') (hg : τ.Sync g g') :
    τ.Sync (f-g) (f'-g') :=
  fun i hi => ((hf i hi).sub (hg i hi)).congr (.all (sub_sub_sub_comm ..))

lemma here_sync : RefTime.here.Sync f g ↔ ∀ i : ℋ ℤ, f i ≈ₖ g i := by
  simp [RefTime.Sync, RefTime.here, RefTime.has]

end

/-! ## Regularity of the filter -/

section

variable {i j : ℋ ℤ} {f g : ℋ Feed} {F : ℋ (ℝ → Feed)}

lemma window_card (i : ℋ ℤ) : K.Bd 0 ((window i).card : ℋ ℝ) := by
  apply (B_mag.bd.add B_mag.bd).mono_left
  evt []
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_trans _ (le_abs_self _)
  norm_cast
  rw [window, Int.card_Ioc]
  have := base_gt i
  have := B_pos
  omega

variable [ControlKit]

lemma carry_bd (hi : Ev (|i| ≤ 100*B)) : K.Bd 0.001 (carry i) := by
  obtain ⟨C, hg⟩ := ControlKit.gear
  refine (K.pow_mag _).bd.mono_left ?_
  evt [hi, hg]
  exact (hg.carry_batch i hi).trans (le_abs_self _)

lemma carry_window (h : Ev (j ∈ window i)) : K.Bd 0.001 (carry (i-j)) := by
  apply carry_bd
  evt [h]
  have := window_bounds h
  rw [abs_le]
  omega

lemma predict_bd (hf : StreamBd p f) : StreamBd (0.001+p) (predict f) :=
  fun i => .hsum_zero (window_card i) (fun j h => (carry_window h).clm_apply (hf j))

lemma predict_sync_at (ht : τ.Batch)
    (hf : ∀ j : ℋ ℤ, Ev (j ∈ window i) → f j ≈ₖ g (j + τ.epochs)) :
    predict f i ≈ₖ predict g (i + τ.epochs) := by
  have h : K.Negl (∑ j ∈ window i, (carry (i-j) (f j) - carry (i-j) (g (j + τ.epochs)))) :=
    .hsum (window_card i).modt fun j hj => map_negl (carry_window hj) (hf j hj)
  apply h.congr
  change Ev (B ∣ τ.epochs) at ht
  evt [ht]
  rw [sum_sub_distrib, predict_translate _ ht]
  rfl

lemma predict_sync (ht : τ.Batch) (hf : τ.Sync f g) : τ.Sync (predict f) (predict g) :=
  fun _ hi => predict_sync_at ht fun j h => hf j (hi.epoch (h.mono fun e => (window_bounds e).2))

lemma predict_plot (hf : StreamPlot F) :
    StreamPlot (fun t => predict (F t)) :=
  fun i => .hsum (f := fun j t => carry (i-j) (F t j)) (window_card i)
    (fun j h => (hf j).clm (carry_window h).modt)

lemma token_bd (i : ℋ ℤ) : K.Bd 0.001 (token i) := by
  have hB : Ev (|B| ≤ 100*B) := .all (abs_le.mpr (by have := B_pos; omega))
  apply (carry_bd hB).mono_left
  evt []
  by_cases h : B ∣ i <;> simp [token, h]

lemma defer_bd (hf : StreamBd p f) : StreamBd (0.001+p) (defer f) :=
  fun i => (token_bd i).clm_apply (hf _)

lemma defer_sync (ht : τ.Batch) (hf : τ.Sync f g) : τ.Sync (defer f) (defer g) := by
  intro i hi
  apply (map_negl (token_bd i) (hf (i-B) (hi.epoch (.all (sub_le_self _ B_pos.le))))).congr
  change Ev (B ∣ τ.epochs) at ht
  evt [ht]
  rw [defer_translate _ ht]
  rfl

lemma defer_plot (hf : StreamPlot F) : StreamPlot (fun t => defer (F t)) :=
  fun i => (hf _).clm (token_bd i).modt

lemma carry_one_bd : K.Bd 0.001 (carry 1) :=
  carry_bd (.all (abs_le.mpr (by have := B_pos; omega)))

lemma charge_bd (hf : StreamBd p f) : StreamBd (0.001+p) (charge f) :=
  fun i => (((hf i).mono (by linarith only)).sub (carry_one_bd.clm_apply (hf _))).add (defer_bd hf i)

lemma charge_sync (ht : τ.Batch) (hf : τ.Sync f g) : τ.Sync (charge f) (charge g) := by
  intro i hi
  have hh := hf (i-1) (hi.epoch (.all (by omega)))
  refine (((hf i hi).sub (map_negl carry_one_bd hh)).add (defer_sync ht hf i hi)).congr ?_
  evt []
  rw [charge, charge, add_sub_right_comm i]
  abel

lemma charge_plot (hf : StreamPlot F) : StreamPlot (fun t => charge (F t)) :=
  fun i => ((hf i).sub ((hf _).clm carry_one_bd.modt)).add (defer_plot hf i)

end

/-! ## Forecasts and commands -/

section
variable [Cur]

lemma pair_lin : IsLinearMap ℝ samplePair where
  map_add _ _ := by funext _ b; cases b <;> rfl
  map_smul _ _ := by funext _ b; cases b <;> rfl

lemma forecast_lin : IsLinearMap ℝ forecast := by
  have reports_lin : IsLinearMap ℝ reports :=
    ((LinearMap.pi fun i => gHat.toLinearMap.comp (LinearMap.proj i)).comp
      (pair_lin.mk' _)).isLinear
  exact ((predict_lin.mk' _).comp ((reports_lin.mk' _).coprod LinearMap.id)).isLinear

variable (P : PModule)

lemma commands_lin : IsLinearMap ℝ (commands P) where
  map_add _ _ := by
    funext i o
    cases o <;> simp [commands, defer_lin.map_add, pair_lin.map_add, forecast_lin.map_add,
      ← Prod.mk_add_mk]
  map_smul _ _ := by
    funext i o
    cases o <;> simp [commands, defer_lin.map_smul, pair_lin.map_smul, forecast_lin.map_smul,
      ← Prod.smul_mk, Complex.real_smul]

lemma fb_lin : IsLinearMap ℝ (feedback P) := by
  have c : IsLinearMap ℝ collect := ⟨fun _ _ => rfl, fun r f => by ext <;> simp [collect]⟩
  exact ((commands_lin P).mk' _ ∘ₗ LinearMap.id.prod (forecast_lin.mk' _) ∘ₗ c.mk' _).isLinear

lemma pair_shift (Y : Samples) (i k : ℤ) :
    samplePair (fun j => Y (j+k)) i = samplePair Y (i+k) := by
  funext b
  cases b
  · simp [samplePair, add_right_comm]
  · simp [samplePair, sub_eq_add_neg, add_right_comm]

/-- Exact bus timing: simultaneous shift (periodicity) and lag. -/
lemma fb_shift (hl : 0 ≤ probeLag ∧ 4 * probeLag ≤ B)
    (f g : Raw) (i l : ℤ) (hd : B ∣ l)
    (he : ∀ k, Bus.Lag (i-k) → f k = g (k+l)) :
    feedback P f i = feedback P g (i+l) := by
  have hb := B_pos
  have hp (k : ℤ) (h : i-5*B ≤ k ∧ k ≤ i-B) :
      samplePair (collect f).1 k = samplePair (collect g).1 (k+l) := by
    rw [← pair_shift]
    funext b j m
    cases b <;> simp only [samplePair, collect] <;> rw [he _ (by constructor <;> omega)]
  have hf (k : ℤ) (h : i-3*B ≤ k ∧ k ≤ i-B) :
      forecast (collect f) k = forecast (collect g) (k+l) := by
    simp only [forecast, predict_translate _ hd]
    refine sum_congr rfl fun n hn => ?_
    have := window_bounds hn
    have hm : (collect f).2 n = (collect g).2 (n+l) := by
      simp only [collect, he n (by constructor <;> omega)]
    simp only [Pi.add_apply, reports, hp n (by omega), hm]
  unfold feedback commands
  rw [defer_translate _ hd]
  simp only [defer, add_sub_right_comm, hp (i-3*B) (by omega),
    hf (i-3*B) (by omega), hf (i-B) (by omega)]

end

section

lemma lag [ControlKit] [Ladder] : Ev (0 ≤ probeLag ∧ 4 * probeLag ≤ B) := by
  have h1 : 0 < j / κ := by price
  have h2 : 4 * (j / κ) < DB := by price
  have hp : Ev (0 < delay probeLag) := ControlKit.lag.ev (lt_mem_nhds h1)
  have hq : Ev (4 * delay probeLag < delay B) :=
    Filter.Tendsto.eventually_lt (ControlKit.lag.const_mul 4) cv_delay_B h2
  evt [hp, hq]
  constructor <;> apply delay.strictMono.le_iff_le.mp
  · rw [delay.zero]
    exact hp.le
  · rw [delay.mul, Int.cast_ofNat]
    exact hq.le

omit [Epoch] in
lemma re_bd {z : ℋ ℂ} (hz : K.Bd p z) : K.Bd p z.re :=
  hz.mono_left (.all (Complex.abs_re_le_norm _))

omit [Epoch] in
lemma cx_bd {x : ℋ ℝ} (hx : K.Bd p x) : K.Bd p (x : ℋ ℂ) :=
  hx.mono_left (by evt []; simp)

lemma sockets (o : ℋ Bus.Out) :
    (∃ j : ℋ FIndex, Ev (o = .inl j)) ∨ (∃ j : ℋ Spout, Ev (o = .inr j)) := by
  rw [← Ev.exists_iff (r := fun j => o = .inl j),
      ← Ev.exists_iff (r := fun j => o = .inr j), ← Ev.or_iff]
  evt []
  cases o <;> simp

variable {Y Z : ℋ Samples} {u v : ℋ Feed}
variable {A : ℋ (ℝ → Samples)} {F : ℋ (ℝ → Feed)} {i n : ℋ ℤ}

lemma pair_bd (h : StreamBd p Y) (i : ℋ ℤ) : K.Bd p (samplePair Y i) :=
  .pi (by rintro (_|_) <;> exact h _)

lemma pair_plot (h : StreamPlot A) (i : ℋ ℤ) :
    K.Plot .arc (fun t => samplePair (A t) i) :=
  .pi (by rintro (_|_) <;> exact h _)

variable [ControlKit]

lemma forecast_bd (hy : StreamBd p Y) (hu : StreamBd p u) :
    StreamBd (0.001 + (100+p)) (forecast (Y, u)) :=
  predict_bd fun i => (SamplePlan.hat_bd.clm_apply (pair_bd hy i)).add
    ((hu i).mono (by price))

lemma forecast_plot (hy : StreamPlot A) (hu : StreamPlot F) :
    StreamPlot (fun t => forecast (A t, F t)) :=
  predict_plot fun i => ((pair_plot hy i).clm SamplePlan.hat_bd.modt).add (hu i)

variable {P : ℋ PModule}

lemma act_bd (hp : PMoves P) (hy : StreamBd p Y) (hu : StreamBd p u)
    (f : ℋ Feed) (i : ℋ ℤ) (j : ℋ Spout) :
    K.Bd (p+2e5) (commands P ((Y, u), f) i (.inr j)) :=
  ((hp.bound j).clm_apply ((pair_bd hy _).prodMk_max (forecast_bd hy hu _))).mono (by price)

lemma cmd_bd (hp : PMoves P) (hy : StreamBd p Y) (hu : StreamBd p u)
    (hv : StreamBd r v) (i : ℋ ℤ) (o : ℋ Bus.Out) :
    K.Bd (max (p+2e5) (0.001+r)) (commands P ((Y, u), v) i o) := by
  rcases sockets o with ⟨j, h⟩ | ⟨j, h⟩ <;> evrw [h]
  · exact (cx_bd ((defer_bd hv i).coord j)).mono (le_max_right ..)
  · exact (act_bd hp hy hu v i j).mono (le_max_left ..)

variable [Ladder]

lemma pair_sync (hy : τ.Sync Y Z) (hi : τ.has (mark i)) (hn : Ev (n ≤ i-B)) :
    samplePair Y n ≈ₖ samplePair Z (n + τ.epochs) := by
  simp only [← pair_shift]
  have t : τ.has (mark (n+probeLag)) := hi.epoch (by evt [hn, lag] with hn hl; omega)
  intro c
  apply Scale.Bd.pi
  rintro (_|_)
  · exact hy _ t c
  · exact hy _ (t.epoch (.all (by omega))) c

lemma forecast_sync (ht : τ.Batch) (hy : τ.Sync Y Z) (hu : τ.Sync u v)
    (hi : τ.has (mark i)) (hn : Ev (n ≤ i-B)) :
    forecast (Y, u) n ≈ₖ forecast (Z, v) (n+τ.epochs) := by
  apply predict_sync_at ht
  intro j hw
  have hj : Ev (j ≤ i-B) := by evt [hw, hn]; exact (window_bounds hw).2.trans hn
  refine ((map_negl SamplePlan.hat_bd (pair_sync hy hi hj)).add
    (hu j (hi.epoch (by evt [hj]; have := B_pos; omega)))).congr ?_
  exact .all (sub_add_sub_comm ..)

end

variable [ControlKit] {P : ℋ PModule} {M : ℋ Machine}

public theorem feedback_ok [Ladder] (hp : PMoves P) :
    Bus.Valid (feedback P) ∧ Reserved (feedback P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · evt [lag] with hl
    refine ⟨fb_lin P, fun f i => (fb_shift P hl _ _ i B (dvd_refl _) (fun _ _ => rfl)).symm, ?_⟩
    intro f g i he
    simpa using fb_shift P hl f g i 0 (dvd_zero _) (fun k h => by simpa using he k h)
  · intro f hf i o
    have hy : StreamBd 0 (collect f).1 := fun i => .pi fun _ => .pi fun _ => hf i _
    have hu : StreamBd 0 (collect f).2 := fun i => .pi fun _ => re_bd (hf i _)
    exact (cmd_bd hp hy hu (forecast_bd hy hu) i o).mono (by price)
  · evt [hp.valid] with h
    intro f i j hj
    simp [feedback, commands, h j hj]

/-! ## Encoding and reading -/

variable {c d : ℋ Cuts} {x : ℝ}

lemma reading_bd (hc : Cuts.OK 0.051 p c) :
    StreamBd (1000-p) (reading c) :=
  fun _ => .pi fun j => re_bd (BusCode.read j (hc (.inl j) _))

-- In the reading estimates, ascribe `(re_bd ... :)` to infer the complex stream
-- before matching on real parts.

lemma reading_add (hc : Cuts.OK 0.051 p c) (hd : Cuts.OK 0.051 r d) (i : ℋ ℤ) :
    reading (c+d) i ≈ₖ (reading c i + reading d i) :=
  fun b => .pi fun j => (re_bd (BusCode.read_add j (hc (.inl j) i) (hd (.inl j) i) b) :)

lemma reading_smul (hc : Cuts.OK 0.051 p c) {s : ℋ ℝ} (hs : K.Modt s) (i : ℋ ℤ) :
    reading (s • c) i ≈ₖ (s • reading c i) := by
  intro g
  refine .pi fun j => (re_bd (BusCode.read_smul j (hc (.inl j) i) hs g)).congr ?_
  evt []
  simp [reading]

lemma read_eq {u v : ℋ HTrace} (j : ℋ FIndex)
    (hu : TraceOK 0.051 p u) (hv : TraceOK 0.051 p v)
    (h : K.TrSimilar u v) :
    busRead j u ≈ₖ busRead j v := by
  intro g
  have hd := (BusCode.read j ((hu.sub hv).renew (h.vanish.pays (1000-g)))).mono
    (show _ ≤ g by price)
  apply ((BusCode.read_add j (hu.sub hv) hv g).add hd).congr
  evt []
  rw [sub_add_cancel]
  abel

lemma read_plot {u : ℋ (ℝ → HTrace)} (j : ℋ FIndex)
    (hb : ∀ t : ℋ ℝ, K.PlotDom .arc t → TraceOK 0.051 p (u t)) (hp : K.TrPlots .arc u) :
    K.Plot .arc (fun t => busRead j (u t)) := by
  refine PowerBall.Plot.normed ((TraceOK.plot hb hp).map_on (L := busRead j) (b := 1000-p)
    (fun t h => (hb t h).bd) ⟨?_, ?_, ?_⟩)
  · exact fun h => BusCode.read j (TraceOK.of_bd h)
  · exact fun h h' => BusCode.read_add j h h'
  · exact fun ht h => BusCode.read_smul j h ht.modt

lemma reading_reg (hx : x ≤ 0.051) :
    Regular (Cuts.range x p) (.stream (1000-p)) reading where
  good h := reading_bd (Cuts.OK.mono h hx le_rfl)
  agrees _ hc hd h i hi b :=
    .pi fun j => (re_bd (read_eq j ((hc (.inl j) i).mono hx le_rfl)
      ((hd (.inl j) _).mono hx le_rfl) (h (.inl j) i hi) b) :)
  plot hb hp i :=
    .pi fun j =>
      (read_plot j (fun t ht => (hb t ht (.inl j) i).mono hx le_rfl) (hp (.inl j) i)).re

omit [ControlKit] in
lemma pack_lin [Cur] (o : Bus.Out) : IsLinearMap ℝ (busPack o) :=
  ⟨busPack_add o, busPack_smul o⟩

lemma pack_sim (o : ℋ Bus.Out) {z w : ℋ ℂ} (h : z ≈ₖ w) :
    K.TrSimilar (busPack o z) (busPack o w) := by
  apply Scale.TrVanish.of_pays
  intro g
  have hs [Cur] := (pack_lin o).map_sub z w
  simp only [← hs]
  simpa using! (BusCode.pack o (h (-(g+1)))).trPays

lemma plot_pack (o : ℋ Bus.Out) {f : ℋ (ℝ → ℂ)} (h : K.Plot .arc f) :
    K.TrPlots .arc (fun t => busPack o (f t)) := by
  refine TraceOK.plots (x := a) (h.ball.map (b := 1) (pack_lin o).mk' ?_)
  intro z hz
  have hb : K.Bd (-0) z := by simpa using! hz
  simpa using! (BusCode.pack o hb).ok

section
omit [ControlKit]

lemma ok (hc : Cuts.Paid x p c) : Cuts.OK x p c :=
  fun o i => (hc o i).ok

lemma pay_down (hc : Cuts.Paid x p c) (hle : r ≤ p) : Cuts.Paid x r c :=
  fun o i => (hc o i).mono hle

lemma mail_sub [Cur] (P : PModule) (x y : Panel × Feed) :
    mail P x - mail P y = mail P (x-y) := by
  funext o i
  simp only [mail, Pi.sub_apply, (commands_lin P).map_sub, (pack_lin o).map_sub]

lemma tpl_eq [Cur] (P : PModule) (c : Cuts) (Y : Samples) :
    returnTpl (feedback P) c Y = mail P ((Y, reading c), forecast (Y, reading c)) := rfl

end

section
variable {Y : ℋ Samples} {f u : ℋ Feed}

lemma pay_mail (hp : PMoves P) (hx : a ≤ x) (hy : StreamBd p Y) (hf : StreamBd p f)
    (hu : StreamBd r u) {g : ℝ} (hd : g ≤ -p - 3e5) (hm : g ≤ -r - 2) :
    Cuts.Paid x g (mail P ((Y, f), u)) := by
  intro o i
  exact ((BusCode.pack o ((cmd_bd hp hy hf hu i o).mono
    (show _ ≤ -(g+1) by price))).widen hx).mono (by price)

lemma reading_mail (P : ℋ PModule) (Y : ℋ Samples) (f : ℋ Feed)
    (hu : StreamBd r u) (i : ℋ ℤ) :
    reading (mail P ((Y, f), u)) i ≈ₖ defer u i :=
  fun b => .pi fun j =>
    (re_bd (BusCode.read_pack j (cx_bd ((defer_bd hu i).coord j)).modt b) :)

lemma mail_plot (hp : PMoves P) {A : ℋ (ℝ → Samples)} {F U : ℋ (ℝ → Feed)}
    (hy : StreamPlot A) (hf : StreamPlot F) (hu : StreamPlot U) :
    Cuts.Plots (fun t => mail P ((A t, F t), U t)) := by
  intro o i
  apply plot_pack
  rcases sockets o with ⟨j, h⟩ | ⟨j, h⟩ <;> evrw [h]
  · exact ((defer_plot hu i).eval j).ofReal
  · exact ((pair_plot hy _).prodMk (forecast_plot hy hf _)).clm (hp.bound j).modt

lemma mail_sync [Ladder] (hp : PMoves P) {Z : ℋ Samples} {f' u' : ℋ Feed}
    (ht : τ.Batch) (hy : τ.Sync Y Z) (hf : τ.Sync f f') (hu : τ.Sync u u') :
    Cuts.Sync τ (mail P ((Y, f), u)) (mail P ((Z, f'), u')) := by
  intro o i hi
  apply pack_sim
  rcases sockets o with ⟨j, h⟩ | ⟨j, h⟩ <;> evrw [h]
  · simp only [commands, Sum.elim_inl]
    intro g
    simpa using! cx_bd ((defer_sync ht hu i hi g).coord j)
  · have h : Ev (i-3*B ≤ i-B) := by evt []; have := B_pos; omega
    simp only [commands, Sum.elim_inr, add_sub_right_comm]
    exact map_negl (hp.bound j) ((pair_sync hy hi h).prodMk (forecast_sync ht hy hf hi h))

end

/-! ## Loop ball -/

local notation "Ω" => (workV 20)

section
omit [ControlKit]

lemma wide (hx : Closing x) (hc : Cuts.Paid x p c) : Cuts.OK 0.051 p c :=
  (ok hc).mono (by price [hx.2]) le_rfl

lemma pay_add (hc : Cuts.Paid x p c) (hd : Cuts.Paid x p d) :
    Cuts.Paid x p (c+d) :=
  fun o i => (hc o i).add (hd o i)

omit [Epoch] in
lemma transfer_bd {E : Type} [NormedAddCommGroup E] {u v : ℋ E}
    (h : K.Bd p u) (he : v ≈ₖ u) : K.Bd p v := by
  simpa using (he p).add h

lemma Bank.congr (hc : Bank x p c) (he : Ev (c = d)) : Bank x p d := by
  refine ⟨fun o i => (hc.cuts o i).congr ?_, fun i => (hc.jumps i).congr ?_,
    fun j i => (hc.drive j i).congr ?_⟩ <;> evt [he] <;> rw [he]

end

lemma Bank.add (hc : Bank x p c) (hd : Bank x p d) (hx : Closing x) :
    Bank x p (c+d) :=
  ⟨pay_add hc.cuts hd.cuts,
    fun i => transfer_bd ((hc.jumps i).add (hd.jumps i))
      (reading_add (wide hx hc.cuts) (wide hx hd.cuts) i),
    fun j i => (hc.drive j i).add (hd.drive j i)⟩

lemma Bank.smul (hc : Bank x p c) (hx : Closing x) {s : ℋ ℝ}
    (hs : K.Bd (p-r) s) : Bank x r (s • c) :=
  ⟨fun o i => ((hc.cuts o i).smul hs).mono (by price),
    fun i => transfer_bd ((hs.smul (hc.jumps i)).mono (by price))
      (reading_smul (wide hx hc.cuts) hs.modt i),
    fun j i => ((hc.drive j i).smul hs).mono (by price)⟩

lemma bank_large (hx : Closing x) (hc : Cuts.Paid x (p+2e4) c) : Bank x p c :=
  ⟨pay_down hc (by price),
    fun _ => (reading_bd (wide hx hc) _).mono (by price),
    fun _ _ => (hc _ _).trPays⟩

lemma engine (hx : Closing x) : EngineKit x :=
  ControlKit.engine _ hx.1 hx.2

section
variable [Ladder]

lemma cost_widen {z : ℋ Desk} (hz : UnitLoop eps0 z) : UnitLoop 0.05 z := by
  have h : eps0 ≤ 0.05 := by price
  exact ⟨ControlKit.acc hz.accel h, fun o i => (hz.inventory.cuts o i).widen h,
    hz.inventory.jumps, hz.inventory.drive⟩

omit [ControlKit] in
lemma trade (hx : Closing x) {f : ℋ TenF} (hf : (Ω).Band 0 x p f) :
    (Ω).Band root x (p + s/2) f := by
  refine (hf.trade root).grow ?_
  rw [Nat.sub_zero]
  have h : max x 0 ≤ 0.05 := max_le hx.2 (by norm_num)
  have h := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) root)
  price only [h]

lemma price_loop (hx : Closing x) : Price x (UnitLoop x) where
  add hc hd := ⟨(engine hx).add hc.accel hd.accel, hc.inventory.add hd.inventory hx⟩
  smul hc hs := ⟨(engine hx).smul hs hc.accel, hc.inventory.smul hx (hs.mono (by price))⟩
  small :=
    ⟨0, fun _ hc => ⟨((engine hx).small hc.accel).mono (Nat.zero_le _) le_rfl (by price),
      (ok hc.inventory.cuts).mono le_rfl (by price)⟩⟩
  big := by
    refine ⟨-s, fun d hd => ⟨(engine hx).big ?_, bank_large hx ?_⟩⟩
    · exact (trade hx hd.1).grow (by price)
    · exact fun o i => (Score.of_ok (hd.2 o i) (by price [hx.2])).mono (by price)

/-- Error in memory record can be afforded; only a much finer
error is allowed for command inputs. -/
lemma bank_mail (hp : PMoves P) (hx : Closing x)
    {Y : ℋ Samples} {f u : ℋ Feed}
    (hy : StreamBd (-uBudget - 0.09*b) Y)
    (hf : StreamBd (-uBudget - 0.09*b) f)
    (hu : StreamBd (-uBudget - 0.2) u) :
    Bank x (uBudget + 0.01) (mail P ((Y, f), u)) := by
  have ha : a ≤ x := by price [hx.1]
  refine ⟨pay_mail hp ha hy hf hu (by price) (by price),
    fun i => transfer_bd ((defer_bd hu i).mono (by price)) (reading_mail _ _ _ hu i),
    ?_⟩
  intro j i
  exact (BusCode.pack (.inr j) ((act_bd hp hy hf u i j).mono
    (show _ ≤ -(uBudget+3e4) by price))).trPays.mono (by price)

end

/-! ## Acting on engine states

Passing plots through nominal operations. On all cap-1 states the
operations are linear in powers; apply power-ball plot calculus. -/

section
omit [Epoch] [ControlKit]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def streamBall (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PowerBall K (ℤ → E) where
  Bd := (View.all K ℤ).Bd
  zero := View.Bd.zero
  add := View.Bd.add
  smul hc hx := hx.const_smul hc
  mono := View.Bd.mono
  congr := View.Bd.congr

variable {f : ℋ (ℝ → ℤ → E)}

lemma StreamPlot.ball (hp : StreamPlot f)
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → (streamBall E).Modt (f t)) :
    (streamBall E).Plot .arc f :=
  PowerBall.plot_of_observer (Sat.const True) (fun i => LinearMap.proj i)
    (fun b => ⟨b, fun _ _ h => View.bd_all.mpr fun i => h i trivial⟩) hf
    (fun i _ => hp i)

lemma stream_ball (h : (streamBall E).Plot .arc f) : StreamPlot f :=
  fun i => PowerBall.Plot.normed
    (h.map (b := 0) (LinearMap.proj i) fun _ hu => View.bd_all.mp hu i)

end

variable {u v : ℋ XState}

def stateBall : PowerBall K XState :=
  ((Ω).ball _ 0 1).prod ((streamBall FVec).prod (streamBall ℝ))

structure StatePlot (f : ℋ (ℝ → XState)) : Prop where
  h : (Ω).Plot .arc (fun t => (f t).h)
  F : StreamPlot (fun t => (f t).F)
  M : StreamPlot (fun t => (f t).M)

section
omit [ControlKit]

lemma state_bd : stateBall.Bd p u ↔ engineV.Band 0 1 p u :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.h, h.F, h.M⟩⟩

lemma state_modt : stateBall.Modt u ↔ engineV.Cap 1 u :=
  exists_congr fun _ => state_bd

lemma state_negl (h : engineV.Null u) : stateBall.Negl u :=
  fun _ => state_bd.mpr h.band

variable {f : ℋ (ℝ → XState)}

lemma state_ball (h : stateBall.Plot .arc f) : StatePlot f :=
  ⟨View.of_ball_plot h.fst rfl, stream_ball h.snd.fst, stream_ball h.snd.snd⟩

end

lemma work_reg : (Ω).Reg x :=
  ControlKit.geometry.work_reg (levEv 20)

lemma StatePlot.ball {f : ℋ (ℝ → XState)} (hp : StatePlot f)
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → engineV.Cap 1 (f t)) : stateBall.Plot .arc f :=
  (hp.h.ball_n 0 rfl (Sat.ev _) work_reg fun t h => (hf t h).h).prodMk
    ((hp.F.ball fun t h => (hf t h).elim fun _ hg => ⟨_, hg.F⟩).prodMk
      (hp.M.ball fun t h => (hf t h).elim fun _ hg => ⟨_, hg.M⟩))

variable [Ladder]

lemma engine_plot {L : ℋ (XState → XState)} (h : EngineMap p L)
    {f : ℋ (ℝ → XState)} (hp : StatePlot f)
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → engineV.Cap 1 (f t)) :
    StatePlot (fun t => L (f t)) :=
  state_ball ((hp.ball hf).map_linear L
    (fun _ _ hu hv => state_negl (h.add (state_modt.mp hu) (state_modt.mp hv)))
    (fun _ _ ht hu => state_negl (h.smul (state_modt.mp hu) ht))
    (fun _ hu => state_bd.mpr ((h.band (by price) le_rfl
      ((state_bd.mp hu).trade root)).lower (Nat.zero_le _))))

/-! ## Regularity of ideal templates -/

abbrev Rough (x : ℝ) : (ℋ TenF) → Prop :=
  (Ω).Band 0 x (-b)

section
omit [ControlKit]
variable {h : ℋ TenF}

omit [Ladder] in
lemma cap₁ (hx : Closing x) : x ≤ 1 := by price [hx.2]

omit [Ladder] in
lemma cap₀ (hx : Closing x) : x ≤ 0.051 := by price [hx.2]

lemma ready (hx : Closing x) (hh : Rough x h) : PrintReady h :=
  (hh.trade 2).mono le_rfl hx.2 (by price [hx.2])

lemma test (hx : Closing x) (hh : Rough x h) : (Ω).Band 0 1 (-10) h :=
  hh.mono le_rfl (cap₁ hx) (by price)

end

lemma ideal_sync (hp : PMoves P) (hx : Closing x) (hu : Rough x u.h)
    (hv : Rough x v.h) (ht : τ.Batch)
    (he : τ.SyncState Ω u v) : Cuts.Sync τ (ideal P u) (ideal P v) := by
  have hf : τ.Sync (post u) (post v) :=
    sync_sub he.F (ResetKit.rFrame_ok.sync (ready hx hu) (ready hx hv) he.h)
  exact mail_sync hp ht (SenseQ.sync (test hx hu) (test hx hv) he.h)
    (sync_sub (charge_sync ht hf)
      (ResetKit.frameGap_ok.sync (ready hx hu) (ready hx hv) he.h)) hf

lemma ideal_plot (hp : PMoves P) (hx : Closing x) {f : ℋ (ℝ → XState)}
    (hf : ∀ t : ℋ ℝ, K.Bd 0 t → Rough x (f t).h) (h : StatePlot f) :
    Cuts.Plots (fun t => ideal P (f t)) := by
  have hb := fun t ht => ready hx (hf t ht)
  have hg : StreamPlot (fun t => post (f t)) :=
    fun i => (h.F i).sub (ResetKit.rFrame_ok.plot hb h.h i)
  exact mail_plot hp (SenseQ.plot (fun t ht => test hx (hf t ht)) h.h)
    (fun i => (charge_plot hg i).sub (ResetKit.frameGap_ok.plot hb h.h i)) hg

/-! ## Rewinding

On rough inputs can reconstruct a state with plots, Sync and some
price bounds; also get estimates for its ideal mail. Uniform prices
here just for chart regularity (no delicate pricing needed). -/

variable {y z₀ : ℋ Desk}

omit [ControlKit] [Ladder] in
lemma post_rewind [Cur] (d : Desk) :
    post (rewind d) = predict (frameGap d.1 + reading d.2) :=
  add_sub_cancel_right ..

omit [ControlKit] [Ladder] in
lemma rewind_scale [Cur] (d : Desk) :
    (rewind d).M = 0 - (nominal (State.field d.1)).M :=
  (sub_sub_cancel ..).symm

lemma rewind_post (hx : Closing x) (hy : (rough x).good y) :
    StreamBd 11 (post (rewind y)) := by
  simp only [post_rewind]
  exact (predict_bd (StreamBd.add (ResetKit.frameGap_ok.bd (ready hx hy.1))
    ((reading_bd (Cuts.OK.mono hy.2 (cap₀ hx) le_rfl)).grow (by price)))).grow (by price)

lemma rewind_band (hx : Closing x) (hy : (rough x).good y) :
    engineV.Band root x (2*s) (rewind y) := by
  have h : (Ω).Band root x s y.1 := (trade hx hy.1).grow (by price)
  refine ⟨h.grow (by price), ?_, ?_⟩
  · apply View.bd_all.mpr
    simpa only [post_rewind] using! StreamBd.add ((rewind_post hx hy).grow
      (show _ ≤ 2*s by price))
      (StreamBd.grow (ResetKit.rFrame_ok.bd (ready hx hy.1)) (by price))
  · have he := ControlKit.inverse.forward.band hx.1 (cap₁ hx) (.field h)
    simp only [rewind_scale]
    exact View.Bd.zero.sub (he.M.mono (by price))

lemma rewind_cap (hx : Closing x) (hy : (rough x).good y) :
    engineV.Cap 1 (rewind y) :=
  (rewind_band hx hy).cap.mono (cap₁ hx)

lemma rewind_ideal (hp : PMoves P) (hx : Closing x) (hy : (rough x).good y) :
    Cuts.OK x (-1e7) (ideal P (rewind y)) := by
  have h := rewind_post hx hy
  exact ok (pay_mail hp (by price [hx.1]) (SenseQ.bd (test hx hy.1))
    (((charge_bd h).grow (by price)).sub
      (StreamBd.grow (ResetKit.frameGap_ok.bd (ready hx hy.1)) (by price))) h
    (by price) (by price))

lemma rewind_sync (hx : Closing x) (ht : τ.Batch)
    (hy : (rough x).good y) (hz : (rough x).good z₀) (he : Sync τ y z₀) :
    τ.SyncState Ω (rewind y) (rewind z₀) := by
  have r := ready hx hy.1
  have r' := ready hx hz.1
  refine ⟨he.1, sync_add (predict_sync ht (sync_add
    (ResetKit.frameGap_ok.sync r r' he.1)
    ((reading_reg (cap₀ hx)).agrees ht hy.2 hz.2 he.2)))
    (ResetKit.rFrame_ok.sync r r' he.1), ?_⟩
  have h := ControlKit.inverse.forward.sync (.field (test hx hy.1).cap)
    (.field (test hx hz.1).cap) ⟨he.1, sync_zero, sync_zero⟩
  simp only [rewind_scale]
  exact sync_sub sync_zero h.M

variable {f : ℋ (ℝ → Desk)}

lemma rewind_plot (hx : Closing x) (hb : ∀ t : ℋ ℝ, K.Bd 0 t → (rough x).good (f t))
    (hf : Plots f) : StatePlot (fun t => rewind (f t)) := by
  have hr := fun t ht => ready hx (hb t ht).1
  refine ⟨hf.1, fun i => ?_, fun i => ?_⟩
  · exact (predict_plot (fun k => (ResetKit.frameGap_ok.plot hr hf.1 k).add
      ((reading_reg (cap₀ hx)).plot (fun t ht => (hb t ht).2) hf.2 k)) i).add
      (ResetKit.rFrame_ok.plot hr hf.1 i)
  · have h := engine_plot ControlKit.inverse.forward (f := fun t => State.field (f t).1)
      ⟨hf.1, fun _ => .zero, fun _ => .zero⟩
      (fun t ht => .field (test hx (hb t ht).1).cap)
    simp only [rewind_scale]
    exact Scale.Plot.zero.sub (h.M i)

omit [ControlKit] [Ladder] in
lemma noise_cap (hm : Finalist P M) (hx : Closing x) :
    (Ω).Cap x (M.noise 0) :=
  (hm.interference hx).cap 0 .zero

omit [ControlKit] [Ladder] in
lemma noise_plot (hm : Finalist P M) (hx : Closing x) :
    (Ω).Plot .arc (fun _ => M.noise 0) :=
  View.of_ball_plot (.const (View.ball_modt (n := 0) |>.mpr (noise_cap hm hx))) rfl

lemma unroll_regular (hp : PMoves P) (hm : Finalist P M) (hx : Closing x) :
    ∃ c : ℝ, Regular (rough x) (range Ω x c) (unroll P M) := by
  obtain ⟨p, h⟩ := noise_cap hm hx
  refine ⟨-max p (3*s), ?_, ?_, ?_⟩
  · intro y hy
    have hg := (ControlKit.inverse.forward.band hx.1 (cap₁ hx) (rewind_band hx hy)).h
    exact ⟨(hg.mono (Nat.zero_le _) le_rfl (by price)).sub (h.grow (by price)),
      (Cuts.OK.mono hy.2 le_rfl (by price)).sub
        ((rewind_ideal hp hx hy).mono le_rfl (by price))⟩
  · intro τ y z ht hy hz he
    have hg := rewind_sync hx ht hy hz he
    exact ⟨(ControlKit.inverse.forward.sync (rewind_cap hx hy) (rewind_cap hx hz) hg).h.sub
      (hm.stationary τ ht), Cuts.Sync.sub he.2 (ideal_sync hp hx hy.1 hz.1 ht hg)⟩
  · intro f hb hf
    have hg := rewind_plot hx hb hf
    exact ⟨(engine_plot ControlKit.inverse.forward hg
      (fun t ht => rewind_cap hx (hb t ht))).h.sub (noise_plot hm hx),
      Cuts.Plots.sub hf.2 (ideal_plot hp hx (fun t ht => (hb t ht).1) hg)⟩

/-! ## One powered response -/

def physical [Cur] (u : XState) : XState :=
  (u.h, u.F, scaleCoeff u.h)

omit [ControlKit] [Ladder] in
lemma jump_read [Cur] (u : XState) :
    trueRead u = (nominal (physical u)).F + defer (post u) := by
  funext i
  change charge (post u) i - frameGap u.h i =
    frameJump u.h u.F (scaleCoeff u.h) i + defer (post u) i
  simp only [charge, post, Pi.sub_apply, frameGap, frameJump, map_sub]
  abel

variable {z : ℋ Desk}

omit [Ladder] in
lemma request_cap (hm : Finalist P M) (hx : Closing x) (hz : UnitLoop x z) :
    engineV.Cap 1 (request M z) := by
  obtain ⟨p, h⟩ := (noise_cap hm hx).add ((engine hx).small hz.accel).cap
  exact ⟨_, h.mono le_rfl (cap₁ hx) (le_max_left ..),
    (View.bd_all.mpr hz.inventory.jumps).mono (le_max_right ..), .zero⟩

local notation "U" => (uBudget)

/-- A run at one point in the loop ball. We isolate the nominal
state and all the engine estimates to be used. -/
structure Turn (P : ℋ PModule) (M : ℋ Machine) (x : ℝ) (z : ℋ Desk) (u : ℋ XState) :
    Prop where
  moves : PMoves P
  final : Finalist P M
  hx : Closing x
  hz : UnitLoop x z
  eqn : engineV.Null (nominal u - request M z)
  band : engineV.Band root x (-U + 0.061) u
  clean : Clean (planGain • u.h)
  slow : HasSlow (planGain • u.h)
  corr : accGood x (K.val ^ (0.01 : ℝ) • accCorrection M.noise u)

omit [Ladder] in
lemma turn (hp : PMoves P) (hm : Finalist P M) (hx : Closing x) (hz : UnitLoop x z) :
    Turn P M x z (respond (request M z)) := by
  obtain ⟨hb, hc, hs, ha⟩ := (engine hx).step (hm.interference hx) hz.accel
    (View.bd_all.mpr hz.inventory.jumps)
  exact ⟨hp, hm, hx, hz, ControlKit.inverse.right (request_cap hm hx hz),
    hb.grow (by price), hc, hs, ha⟩

omit [ControlKit] in
lemma reset_sharp (hx : Closing x) {h : ℋ TenF}
    (hh : (Ω).Band root x (-U + 0.061) h) {G : ℋ (TenF → Feed)}
    (hg : ResetMap G) : StreamBd (-U+11) (G h) := by
  have hn : PrintReady (K.val ^ (U-1) • h) :=
    (((hh.lower (Nat.zero_le _)).trade 2).const_smul (K.pow_mag (U-1)).bd).mono
      le_rfl hx.2 (by price [hx.2])
  intro i
  have ht := (K.pow_mag (-(U-1))).bd
  have he := hg.smul hn (ht.mono (by price)) i
  refine (transfer_bd ((ht.smul (hg.bd hn i)).mono (by price)) he).congr ?_
  evt []
  rw [smul_smul, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_smul]

namespace Turn
variable (T : Turn P M x z u)
include T

lemma post_bd : StreamBd (-U+11) (post u) :=
  StreamBd.sub (View.bd_all.mp (T.band.F.mono (by price)))
    (reset_sharp T.hx T.band.h ResetKit.rFrame_ok)

lemma ideal_paid : Cuts.Paid x (U - 10^7) (ideal P u) := by
  have hg := reset_sharp T.hx T.band.h ResetKit.frameGap_ok
  exact pay_mail T.moves (by price [T.hx.1]) (SenseQ.sharp T.clean)
    (((charge_bd T.post_bd).grow (by price)).sub (hg.grow (by price)))
    T.post_bd (by price) (by price)

lemma paid : Cuts.Paid x (U - 10^7) (issued P z u).2 :=
  pay_add (pay_down T.hz.inventory.cuts (by price)) T.ideal_paid

lemma good : (rough x).good (issued P z u) :=
  ⟨T.band.h.mono (Nat.zero_le _) le_rfl (by price),
    (ok T.paid).mono le_rfl (by price)⟩

section
omit [ControlKit] [Ladder]

lemma cap : engineV.Cap 1 u :=
  T.band.cap.mono (cap₁ T.hx)

lemma actual : engineV.Null (u - physical u) := by
  refine ⟨?_, ?_, ?_⟩
  · change (Ω).Null (u.h-u.h)
    simpa using! View.Null.zero
  · change engineV.frame.Tiny (u.F-u.F)
    simpa using! View.Tiny.zero
  · apply T.eqn.M.congr
    exact .all (sub_zero _)

end

omit [Ladder] in
lemma phys_eqn : engineV.Null (nominal (physical u) - request M z) := by
  simpa using T.eqn.sub (ControlKit.inverse.forward.congr T.cap T.actual)

lemma read (i : ℋ ℤ) : reading (issued P z u).2 i ≈ₖ trueRead u i := by
  have ha := reading_add (wide T.hx T.hz.inventory.cuts) (wide T.hx T.ideal_paid) i
  have hb : reading (ideal P u) i ≈ₖ defer (post u) i := reading_mail _ _ _ T.post_bd _
  have hc : (nominal (physical u)).F i ≈ₖ reading z.2 i :=
    fun _ => View.bd_all.mp (T.phys_eqn.F _) i
  apply ((ha.add hb).sub hc).congr
  evt []
  change _ = reading (z.2 + ideal P u) i - trueRead u i
  rw [jump_read, Pi.add_apply]
  abel

end Turn

lemma roll_regular (hp : PMoves P) (hm : Finalist P M) (hx : Closing x) :
    Regular ((rough x).on (UnitLoop x)) (rough x) (roll P M) := by
  have good {z : ℋ Desk} (hz : UnitLoop x z) : Rough x (respond (request M z)).h :=
    (turn hp hm hx hz).good.1
  have rr := reading_reg (p := U-1e5) (cap₀ hx)
  refine ⟨fun hz => (turn hp hm hx hz).good, ?_, ?_⟩
  · intro τ y z ht hy hz he
    change UnitLoop x y at hy
    change UnitLoop x z at hz
    have h : τ.SyncState Ω (respond (request M y)) (respond (request M z)) :=
      ControlKit.inverse.response.sync (request_cap hm hx hy) (request_cap hm hx hz)
        ⟨(hm.stationary τ ht).add he.1, rr.agrees ht
          (ok hy.inventory.cuts) (ok hz.inventory.cuts) he.2, sync_zero⟩
    exact ⟨h.h, Cuts.Sync.add he.2 (ideal_sync hp hx (good hy) (good hz) ht h)⟩
  · intro f hb hf
    change ∀ t : ℋ ℝ, K.Bd 0 t → UnitLoop x (f t) at hb
    have h : StatePlot (fun t => respond (request M (f t))) :=
      engine_plot ControlKit.inverse.response (f := fun t => request M (f t))
        ⟨(noise_plot hm hx).add hf.1, rr.plot (fun t ht => ok (hb t ht).inventory.cuts)
          hf.2, fun _ => .zero⟩ (fun t ht => request_cap hm hx (hb t ht))
    exact ⟨h.h, Cuts.Plots.add hf.2 (ideal_plot hp hx (fun t ht => good (hb t ht)) h)⟩

/-! ## The two inverse identities -/

section
omit [ControlKit] [Ladder]

lemma flat_here {f g : ℋ TenF} (h : (Ω).Null (f-g)) :
    RefTime.here.Agrees Ω f g :=
  RefTime.here_agrees.mpr fun y hy p =>
    (View.bd_bare (d := Ω)).mp (h.bd p) y hy

lemma state_here (h : engineV.Null (u-v)) :
    RefTime.here.SyncState Ω u v :=
  ⟨flat_here h.h, here_sync.mpr (fun i p => View.bd_all.mp (h.F p) i),
    here_sync.mpr (fun i p => View.bd_all.mp (h.M p) i)⟩

lemma cuts_here (c : ℋ Cuts) : Cuts.Sync .here c c := by
  intro o i _
  simp only [RefTime.here, add_zero]
  exact .refl

end

lemma Turn.rewind_issued (T : Turn P M x z u) :
    engineV.Null (rewind (issued P z u) - u) := by
  let gap : ℋ Feed := frameGap u.h
  let read : ℋ Feed := reading (issued P z u).2
  have hc := here_sync.mp (predict_sync RefTime.here_batch (sync_add
    (f := gap) (f' := gap) (g := read)
    (here_sync.mpr (by intro i; simp only [sub_self]; exact .zero)) (here_sync.mpr T.read)))
  obtain ⟨_, hg⟩ := ControlKit.gear
  have he : Ev (predict (gap + trueRead u) = post u) := by
    evt [hg]
    rw [trueRead, add_sub_cancel, predict_charge hg]
  refine ⟨?_, fun p => View.bd_all.mpr fun i => (hc i p).congr ?_, ?_⟩
  · change (Ω).Null (u.h-u.h)
    simpa using! View.Null.zero
  · evt [he]
    rw [he, post, Pi.sub_apply]
    change _ = predict (gap + read) i + rFrame u.h i - u.F i
    abel
  · simpa using! T.actual.neg.M

lemma Turn.left (T : Turn P M x z u) :
    Sync .here (unroll P M (issued P z u)) z := by
  let y : ℋ Desk := issued P z u
  have he : engineV.Null (nominal (rewind y) - nominal u) :=
    ControlKit.inverse.forward.congr (rewind_cap T.hx T.good) T.rewind_issued
  constructor
  · apply flat_here
    apply (he.add T.eqn).h.congr
    evt []
    rw [sub_add_sub_cancel]
    change (nominal (rewind y)).h - (M.noise 0 + z.1) =
      (nominal (rewind y)).h - M.noise 0 - z.1
    abel
  · have hi : Cuts.Sync .here (ideal P (rewind y)) (ideal P u) :=
      ideal_sync T.moves T.hx T.good.1 T.good.1 RefTime.here_batch
        (state_here T.rewind_issued)
    simpa using! (cuts_here (z.2 + ideal P u)).sub hi

omit [Ladder] in
lemma rewind_jump : Ev (reading y.2 =
    (nominal (rewind y)).F + defer (post (rewind y))) := by
  obtain ⟨_, hg⟩ := ControlKit.gear
  evt [hg]
  change _ = (nominal (physical (rewind y))).F + _
  rw [← jump_read, trueRead, post_rewind, charge_predict hg]
  change _ = _ - frameGap y.1
  abel

lemma request_back (hp : PMoves P) (hx : Closing x) (hy : (rough x).good y)
    (hz : UnitLoop x (unroll P M y)) :
    engineV.Null (request M (unroll P M y) - nominal (rewind y)) := by
  let u : ℋ XState := rewind y
  let z : ℋ Desk := unroll P M y
  constructor
  · change (Ω).Null (M.noise 0 + ((nominal u).h - M.noise 0) - (nominal u).h)
    simpa using! View.Null.zero
  · intro p
    apply View.bd_all.mpr
    intro i
    have h₁ := reading_add (wide hx hz.inventory.cuts)
      ((rewind_ideal hp hx hy).mono (cap₀ hx) le_rfl) i
    have h₂ : reading (ideal P u) i ≈ₖ defer (post u) i :=
      reading_mail _ _ _ (rewind_post hx hy) i
    apply ((h₁.add h₂).neg p).congr
    evt [rewind_jump (y := y)] with h
    rw [show z.2 + ideal P u = y.2 from sub_add_cancel .., h, Pi.add_apply]
    change _ = reading z.2 i - (nominal u).F i
    abel
  · change engineV.scale.Tiny (0 - (scaleCoeff y.1 - scaleCoeff y.1))
    simpa using! View.Tiny.zero

lemma chart (hp : PMoves P) (hm : Finalist P M) (hx : Closing x) :
    Chart (roll P M) (unroll P M) x (UnitLoop x) where
  regular := roll_regular hp hm hx
  inverse := unroll_regular hp hm hx
  left hz := (turn hp hm hx hz).left
  right {y} hy hz := by
    have h : RefTime.here.SyncState Ω (respond (request M (unroll P M y))) (rewind y) := by
      apply state_here
      have ha := ControlKit.inverse.response.congr (request_cap hm hx hz)
        (request_back hp hx hy hz)
      simpa using! ha.add (ControlKit.inverse.left (rewind_cap hx hy))
    refine ⟨h.h, ?_⟩
    have hi := ideal_sync (u := respond (request M (unroll P M y))) (v := rewind y) hp hx
      (turn hp hm hx hz).good.1 hy.1 RefTime.here_batch h
    simpa using! (cuts_here (y.2 - ideal P (rewind y))).add hi

/-! ## Applying the quality test

* Estimation error comes only from gap measurement.
* Thus expected drives sent in ideal mail are suitable for
  delivery (`carries`).
* And the actual feedback templates match the ideal mail up to
  an affordable error: the difference is `mail` on a panel of
  tiny errors with a write error coming primarily from estimation.
-/

def estimate [Cur] (u : XState) : Feed :=
  forecast (sampleQ u.h, trueRead u)

namespace Turn
variable (T : Turn P M x z u)
include T

omit [Ladder] in
lemma accurate : StreamBd (-U-0.2) (estimate u - post u) := by
  have hg : StreamBd (-U-0.30) (reports (sampleQ u.h) - frameGap u.h) :=
    SamplePlan.estimate T.clean
  obtain ⟨_, hc⟩ := ControlKit.gear
  intro i
  apply ((predict_bd hg i).mono (by price)).congr
  evt [hc]
  have he : reports (sampleQ u.h) + trueRead u =
      (reports (sampleQ u.h) - frameGap u.h) + charge (post u) := by
    unfold trueRead
    abel
  rw [estimate, forecast, he, predict_lin.map_add, predict_charge hc, add_sub_cancel_right]

omit [Ladder] in
lemma delivery : Delivery u.h u.F (estimate u) :=
  ⟨T.clean, View.bd_all.mp T.band.F, fun i => (T.accurate i).mono (by price)⟩

lemma carries : Carries P.act u.h (estimate u) (issued P z u).2.lowDrive where
  good j _ n := dLow_rapid (T.paid (.inr j) n).ok
  close i j _ := by
    have hc := (T.paid (.inr j) (i+3*B)).dLow_pays
    have hz := T.hz.inventory.drive j (i+3*B) 1
    apply ((hz.mono (by price)).sub (hc.mono (by price))).congr
    evt []
    simp only [Cuts.lowDrive, issued, Pi.add_apply, ideal, mail, commands, Sum.elim_inr,
      busPack_one, add_sub_cancel_right, estimate]
    abel

lemma tpl_bank {Y : ℋ Samples} (hy : StreamBd (-U-0.09*b) (Y - sampleQ u.h)) :
    Bank x (U+0.01) (returnTpl (feedback P) (issued P z u).2 Y - ideal P u) := by
  simp only [tpl_eq, ideal, mail_sub, Prod.mk_sub_mk]
  have hr : StreamBd (-U-0.09*b) (reading (issued P z u).2 - trueRead u) :=
    fun i => T.read i _
  apply bank_mail T.moves T.hx hy hr
  have hf := (forecast_bd hy hr).grow (show _ ≤ -U-0.2 by price)
  have hs [Cur] := forecast_lin.map_sub (Y, reading (issued P z u).2) (sampleQ u.h, trueRead u)
  simp only [← Prod.mk_sub_mk, hs] at hf
  simpa [estimate] using hf.add T.accurate

lemma return_bank {c : ℋ Cuts} {Y : ℋ Samples}
    (hy : StreamBd (-U-0.09*b) (Y - sampleQ u.h))
    (hc : Cuts.Paid x (U+10^5) (c - returnTpl (feedback P) (issued P z u).2 Y)) :
    Bank x U (K.val ^ (0.01 : ℝ) • (c - ideal P u)) := by
  have h : Bank x (U+0.01) (c - ideal P u) := by
    simpa using (bank_large T.hx (pay_down hc (by price))).add (T.tpl_bank hy) T.hx
  exact h.smul T.hx ((K.pow_mag _).bd.mono (by price))

end Turn

/-! ## Improvement of acceleration and loop gain -/

local notation "S" => (K.val ^ (0.01 : ℝ))

lemma gain_of_accuracy (hx : Closing x) {f g : ℋ TenF} (hf : (Ω).Cap x f)
    (hg : accGood x (S • g)) (he : DeliveryAccuracy (f-g)) :
    accGood x (S • f) := by
  obtain ⟨slot, hs, h⟩ := he
  have ha := (engine hx).add hg ((engine hx).slot (ControlKit.slot hs))
  have hb : accGood x (S • f - (S • g + S • slot)) := by
    have hp := (K.pow_mag (0.01 : ℝ)).bd
    refine (engine hx).big (work_reg.renew
      ((hf.const_smul hp.modt).sub ((engine hx).small ha).cap) ?_)
    apply ((h.const_smul hp).grow (by price)).congr
    evt []
    change S • (f-g-slot) = S • f - (S • g + S • slot)
    rw [smul_sub, smul_sub, sub_add_eq_sub_sub]
  simpa using (engine hx).add hb ha

lemma Turn.gain_accel (T : Turn P M x z u) {res : ℋ TenF}
    (hr : (Ω).Cap x res)
    (he : DeliveryAccuracy
      (law.F (gStar + u.h) - M.noise u.h - deliveryTarget u.h u.F - res)) :
    accGood x (S • (z.1 - res)) := by
  refine gain_of_accuracy T.hx (((engine T.hx).small T.hz.accel).cap.sub hr) T.corr ?_
  obtain ⟨slot, hs, h⟩ := he
  refine ⟨slot, hs, h.of_null ?_⟩
  have hd : (Ω).Null (varF u.h u.M - varF u.h (scaleCoeff u.h)) :=
    ControlKit.var_congr (T.cap.h.mono (by price)) T.actual.h T.actual.M
  have hp : (Ω).Null
      (varF u.h (scaleCoeff u.h) - inject u.h u.F (scaleCoeff u.h) - (M.noise 0 + z.1)) :=
    T.phys_eqn.h
  apply (hp.add hd).congr
  evt []
  funext y
  simp only [Pi.sub_apply, Pi.add_apply, deliveryTarget, accCorrection]
  abel

lemma Turn.gain (T : Turn P M x z u) {W : ℋ (Desk → Desk)} (hW : Quality P M W) :
    UnitLoop x (S • (z - M.miss (W (issued P z u)))) := by
  obtain ⟨he, Y, hy, hc⟩ := hW.test T.hx T.band.h T.slow T.delivery T.carries T.paid
  constructor
  · obtain ⟨_, h, _⟩ := T.final.outputs T.hx
    exact T.gain_accel (View.Band.cap (h.good ((hW.rough T.hx).regular.good T.good))) he
  · apply (T.return_bank (c := M.reply (W (issued P z u))) hy hc).congr
    evt [hW.cuts] with h
    change _ = S • (z.2 - ((W (issued P z u)).2 - M.reply (W (issued P z u))))
    rw [h]
    unfold issued
    simp only
    congr 1
    abel

public theorem loop (hp : PMoves P) (hm : Finalist P M)
    (W : ℋ (Desk → Desk)) (hW : Quality P M W) :
    Loop M W (roll P M) (unroll P M) UnitLoop where
  works := hm.toWorks
  price := price_loop
  widen := cost_widen
  wave := hW.rough
  chart := chart hp hm
  gain hx hz := (turn hp hm hx hz).gain hW

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Desk
