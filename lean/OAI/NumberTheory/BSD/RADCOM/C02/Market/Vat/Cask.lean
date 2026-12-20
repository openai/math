module
public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Frost
public import OAI.NumberTheory.RankCircuits.Aero.Raw

/-!
# Raw extended ledger

Adds show tokens to RC Aero raw. Through Frost reps, valid configs
have price in a fixed compact interval of real numbers (eventually),
uniform even for core shifts. Thus real limiting price.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery

open OAI.NumberTheory.RankCircuits Aero XCfg
open Filter Topology

variable {K L α β : Type} [Field K] [Field L] {D : Deck}
variable (d : Aero.Inner K L)

variable (i : d.State D.S)

def extras : XCfg D.S K α →+ Ledger (d.market i) α where
  toFun x := (x.tokens.map fun z =>
    (castNA d i).token z.script z.read z.center z.size).sum
  map_zero' := by simp
  map_add' := by intros; simp

/-- Extended config ledger. -/
def rawX : XCfg D.S K α →+ Ledger (d.market i) α where
  toFun x := d.raw i x.base + extras d i x
  map_zero' := by simp
  map_add' := by intros; simp; exact add_add_add_comm ..

lemma rawX_def (x : XCfg D.S K α) :
    rawX d i x = d.raw i x.base + extras d i x := rfl

@[simp] lemma extras_record (p) (f : α → β) : extras d i (record p f) = 0 := by simp [extras]

@[simp] lemma extras_sensor (z : Sensor K α) : extras d i (sensor z) = 0 := by simp [extras]

@[simp] lemma extras_play (q : Script K) (f : α → q.A) (c s) :
    extras d i (play q f c s) = (castNA d i).token q f c s := by simp [extras]

@[simp] lemma rawX_sensor (z : Sensor K α) : rawX d i (sensor z) = d.lens i z := by simp [rawX_def]

@[simp] lemma rawX_play (q : Script K) (f : α → q.A) (c s) :
    rawX d i (play q f c s) = (castNA d i).token q f c s := by simp [rawX_def]

lemma extras_pull (x : XCfg D.S K α) (f : β → α) :
    extras d i (pull f x) = pre f (extras d i x) := by
  induction x using XCfg.induction_on <;> simp [*, Casting.pre_token]

namespace Frost

variable {d} (r : Frost D d)
variable {x y : XCfg D.S K α}

lemma extras_nonneg (hx : x.Good) :
    r.Trade 0 (fun _ => 0) (fun i => extras d i x) := by
  induction x using XCfg.induction_on with
  | add x y a b =>
    obtain ⟨ha,hb⟩ := good_add.mp hx
    simpa using (a ha).add (b hb)
  | play =>
    simp only [extras_play]
    exact r.token_nonneg _ _ _ (good_play.mp hx)
  | _ => exact Trade.of_le fun i => by simp

lemma legacy_le (hx : x.Good) :
    r.Trade 0 (fun i => d.raw i x.base) (fun i => rawX d i x) := by
  simpa [rawX_def] using (r.extras_nonneg hx).context (fun i => d.raw i x.base)

end Frost

variable [Finite α] [Nonempty α]
variable {x y : XCfg D.S K α}

@[simp] lemma rawX_record (p) (f : α → β) :
    rawX d i (record p f) = stamp (d.market i) p f := by simp [rawX_def]

@[simp] lemma rawX_pull [Finite β] [Nonempty β] (x : XCfg D.S K α) (f : β → α) :
    rawX d i (pull f x) = pre f (rawX d i x) := by simp [rawX_def, extras_pull]

lemma rawX_hand {p} {f : α → β} (h : x.Holds p f) :
    Hand (rawX d i x) (stamp (d.market i) p f) :=
  (d.raw_hand i (x:=x.base) h).more

namespace Frost

variable {d} (r : Frost D d)

/-- Positivity up to o(1). -/
lemma rawX_nonneg (hx : x.Good) :
    r.Trade 0 (fun _ => 0) (fun i => rawX d i x) :=
  (r.legacy_le hx).mono (fun i => d.raw_nn i hx.base) (fun _ => le_rfl)

lemma rawX_more (hy : y.Good) :
    r.Trade 0 (fun i => rawX d i x) (fun i => rawX d i (x+y)) := by
  simpa using (r.rawX_nonneg hy).context (fun i => rawX d i x)

lemma rawX_play_free (q : Script K) {f : α → q.A} {c} (h : x.Holds (D.S.core c) f) :
    r.Trade 0 (fun i => rawX d i (x + play q f c 0)) (fun i => rawX d i x) := by
  simpa [fun i => (rawX_hand d i h).eq] using
    (r.token_upper q f c le_rfl).context (fun i => rawX d i x)

lemma cost_lower (hx : x.Valid) {a : ℝ} (ha : a < 0) :
    ∀ᶠ i in r.f, a ≤ cost (rawX d i x) := by
  filter_upwards [(r.legacy_le hx.good).event (neg_pos.mpr ha)] with i hi
  have h := (coin_move a).mpr hi
  apply le_trans _ (cost_mono h)
  rw [cost_coin]
  exact le_add_of_nonneg_left (d.raw_cost_nn i hx.base)

private lemma shifted_step (p : D.S.Site) :
    ∃ a, ∀ b, Scene.Step (D.S.core b) (Scene.shift b p) a := by
  obtain ⟨s,v,rfl⟩ := Scene.exists_site p
  refine ⟨dist 0 v, fun b => ?_⟩
  have e := Scene.Step.apt s (0 + b • Scene.up ℝ) (v + b • Scene.up ℝ)
  rw [dist_add_right, s.site_shift, s.site_shift, s.site_zero,
    ← Scene.core_zero, Scene.shift_core, zero_add] at e
  exact e

variable (d) in
private lemma move_home (p : D.S.Site) (f : α → β) :
    ∃ a, ∀ (r : Frost D d) b,
      r.Trade a (fun i => stamp (d.market i) (Scene.shift b p) f)
        (fun i => stamp (d.market i) (D.S.core b) id) := by
  obtain ⟨a,h⟩ := shifted_step p
  exact ⟨a * Real.log (Nat.card α), fun r b =>
    ⟨_, (r.metric (h b)).mul tendsto_const_nhds, .of_forall fun i => move_full ..⟩⟩

variable (d) in
/-- Upper bound by an origin stamp plus constant (also for shifts). -/
lemma rawX_upper (hx : x.Good) :
    ∃ a, ∀ (r : Frost D d) b,
      r.Trade a (fun i => rawX d i (shift b x))
        (fun i => stamp (d.market i) (D.S.core b) id) := by
  induction x using XCfg.induction_on with
  | zero =>
    exact ⟨0, fun r b => Trade.of_le fun i => by
      rw [map_zero, map_zero]; exact (stock_stamp ..).pos⟩
  | add x y a b =>
    obtain ⟨c,h⟩ := a (good_add.mp hx).1
    obtain ⟨c',g⟩ := b (good_add.mp hx).2
    refine ⟨c+c', fun r t => ?_⟩
    simp only [map_add]
    exact ((h r t).add (g r t)).mono (fun _ => le_rfl) (fun _ => (stock_stamp ..).clone)
  | record p f => simpa using move_home d p f
  | mask B f c s =>
    let pt a := (⟨B,f,a,s⟩ : Sensor K α).plus
    obtain ⟨a,h⟩ := move_home d (D.S.core (pt c)) f
    refine ⟨a, fun r b => (h r b).mono (fun i => ?_) (fun _ => le_rfl)⟩
    have he : pt c + b = pt (c+b) := by dsimp [pt, Sensor.plus]; ring
    rw [shift_mask, rawX_sensor, Scene.shift_core, he]
    exact d.lens_le i (good_mask.mp hx)
  | play q f c s =>
    obtain ⟨a,h⟩ := move_home d (D.S.core c) f
    refine ⟨s * tab q + a, fun r b => ?_⟩
    simp only [shift_play, rawX_play]
    exact (r.token_upper q f (c+b) (good_play.mp hx)).chain (h r b)

variable (d) in
lemma cost_upper (hx : x.Good) :
    ∃ m : ℝ, ∀ (r : Frost D d) b, ∀ᶠ i in r.f, cost (rawX d i (shift b x)) ≤ m := by
  obtain ⟨a,h⟩ := rawX_upper d hx
  refine ⟨1 + (a+1), fun r b => ?_⟩
  have g := (r.width_one (D.S.core b)).mul_const (Real.log (Nat.card α))
  rw [zero_mul] at g
  filter_upwards [(h r b).event (lt_add_one a), g.eventually_le_const zero_lt_one] with i hi gi
  apply (cost_mono hi).trans
  rw [cost_coin, cost_stamp, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact add_le_add gi le_rfl

/-- Limiting NA value. -/
def price (x : XCfg D.S K α) : ℝ :=
  (r.u.map fun i => cost (rawX d i x)).lim.toReal

lemma tendsto (hx : x.Valid) :
    Tendsto (fun i => cost (rawX d i x)) r.f (𝓝 (r.price x : EReal)) := by
  have h : Tendsto (fun i => cost (rawX d i x)) r.f
      (𝓝 (r.u.map fun i => cost (rawX d i x)).lim) := Ultrafilter.le_nhds_lim ..
  obtain ⟨m,hm⟩ := cost_upper d hx.good
  specialize hm r 0
  simp only [shift_zero] at hm
  rw [price, EReal.coe_toReal]
  · exact h
  · exact ne_top_of_le_ne_top (by simp) (le_of_tendsto h hm)
  · exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (ge_of_tendsto h (r.cost_lower hx (show (-1:ℝ)<0 by simp)))

lemma nonneg (hx : x.Valid) : 0 ≤ r.price x :=
  le_of_forall_lt_imp_le_of_dense fun _ ha =>
    EReal.coe_le_coe_iff.mp (ge_of_tendsto (r.tendsto hx) (r.cost_lower hx ha))

variable (d) in
lemma bounded_shift (hx : x.Valid) :
    ∃ m : ℝ, ∀ (r : Frost D d) b, r.price (shift b x) ≤ m := by
  obtain ⟨m,h⟩ := cost_upper d hx.good
  exact ⟨m, fun r b => EReal.coe_le_coe_iff.mp
    (le_of_tendsto (r.tendsto ((valid_shift _).mpr hx)) (h r b))⟩

variable (d) in
lemma bounded (hx : x.Valid) : Mean.Bounded (fun r : Frost D d => r.price x) := by
  obtain ⟨m,h⟩ := bounded_shift d hx
  exact ⟨m, fun r => by simpa [abs_of_nonneg (r.nonneg hx)] using h r 0⟩

end Frost

end OAI.NumberTheory.BSD.RADCOM.Rostrum.Winery
