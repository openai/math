module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Shot

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Roll -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- A clock-driven configuration together with a visible symbol
(the port alphabet). -/
@[ext]
structure XReel (C : Costs S K) (Ω α : Type) where
  shot : Clock → XShot C Ω
  port : Ω → α

namespace XReel

variable {x y : XReel C Ω α} {T : XCfg S K α} {s : Clock}

/-- Extend by a test with the same charge. -/
def trial (x : XReel C Ω α) (T : XCfg S K α) (s : Clock) : XShot C Ω :=
  ⟨(x.shot s).cfg + pull x.port T, (x.shot s).q⟩

@[simp] lemma trial_cfg : (x.trial T s).cfg = (x.shot s).cfg + pull x.port T := rfl
@[simp] lemma trial_q : (x.trial T s).q = (x.shot s).q := rfl
@[simp] lemma trial_zero : x.trial 0 s = x.shot s := by ext1 <;> simp

/-- Port readable at zero. -/
def Ported (x : XReel C Ω α) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → (x.shot s).cfg.Holds 0 x.port

/-- Compatibility of components in adding times. -/
structure Joined (x y z : XReel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  adv {s t : Clock} : 0 ≤ s → 0 ≤ t → (x.shot s).Adv (y.shot t) (z.shot (s+t))

def Hom (x : XReel C Ω α) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃s⦄, 0 ≤ s → x.shot (r • s) = XShot.scale r (x.shot s)

lemma Joined.trial {z : XReel C Ω α} (h : Joined x y z)
    {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {U V : XCfg S K α} (p : XPush T U V) :
    (x.trial T s).Adv (y.trial U t) (z.trial V (s+t)) := by
  refine ⟨?_,(h.adv hs ht).q⟩
  rw [trial_cfg, trial_cfg, trial_cfg, h.left, h.right]
  exact (h.adv hs ht).push.add (p.pull _)

/-- Like `trial`, but testing a particular shot (e.g., quote). -/
def test (x : XReel C Ω α) (T : XCfg S K α) (u : XShot C Ω) : XShot C Ω :=
  ⟨u.cfg + pull x.port T,u.q⟩

@[simp] lemma test_zero (x : XReel C Ω α) (u : XShot C Ω) : x.test 0 u = u := by simp [test]

variable [Finite Ω] [Nonempty Ω]

/-- A reel capturing cold costs. -/
structure Pulse (x : XReel C Ω α) : Prop where
  light : Light x.shot
  valid {s : Clock} : 0 ≤ s → (x.shot s).cfg.Valid
  capture (a : Clock) :
    Tendsto (fun s => (x.shot (s-a)).bill .cold) horizon (𝓝 0)

/-- The second reel is accessible from the first by a capturing push. -/
def Reaches (x z : XReel C Ω α) : Prop :=
  ∃ y : XReel C Ω α, y.Pulse ∧ y.Ported ∧ Joined x y z

structure Roll (x : XReel C Ω α) : Prop extends Pulse x where
  reaches : x.Reaches x

/-- A stock is a conic ported roll. -/
structure Stock (x : XReel C Ω α) : Prop extends Pulse x where
  onto : Function.Surjective x.port
  ported : x.Ported
  joined : Joined x x x
  hom : Hom x

lemma Stock.roll (hx : x.Stock) : x.Roll :=
  ⟨hx.toPulse,x,hx.toPulse,hx.ported,hx.joined⟩

lemma Pulse.capture_zero (hx : x.Pulse) :
    Tendsto (fun s => (x.shot s).bill .cold) horizon (𝓝 0) := by
  simpa using hx.capture 0

lemma Pulse.trial_valid (hx : x.Pulse) (hT : T.Good) (hs : 0 ≤ s) :
    (x.trial T s).cfg.Valid :=
  (hx.valid hs).add ((good_pull _).mpr hT)

/-- A trial quote (possibly off the reel), e.g., out-of-sync components.
Later we'll see arbitrary independent evaluations on factor reels yield
such quotes for the product reel. -/
structure Quote (x : XReel C Ω α) (u : XShot C Ω) : Prop where
  valid : u.cfg.Valid
  complete_to (a : Clock) :
    ∃ d : Clock → XShot C Ω,
      Tendsto (fun t => (d t).bill .cold) horizon (𝓝 0) ∧
      ∀ᶠ t in horizon, (d t).cfg.Valid ∧ (d t).cfg.Holds 0 x.port ∧
        u.Adv (d t) (x.shot (t-a))

lemma Reaches.port (h : x.Reaches y) : x.port = y.port := h.choose_spec.2.2.left

lemma Reaches.quote (h : x.Reaches y) (hx : x.Pulse) (hs : 0 ≤ s) :
    y.Quote (x.shot s) := by
  obtain ⟨z,hz,hp,g⟩ := h
  refine ⟨hx.valid hs, fun a => ⟨fun t => z.shot (t-(a+s)), hz.capture _, ?_⟩⟩
  filter_upwards [eventually_ge (a+s)] with t ht
  rw [show t-a = s+(t-(a+s)) by abel, ← g.right]
  have k := sub_nonneg.mpr ht
  exact ⟨hz.valid k,hp k,g.adv hs k⟩

lemma Roll.quote (hx : x.Roll) (hs : 0 ≤ s) : x.Quote (x.shot s) :=
  hx.reaches.quote hx.toPulse hs

variable {u : XShot C Ω}

lemma Quote.eventually_lt (h : x.Quote u) (hT : T.Good) {v : Flavor K} {b : ℝ}
    (hb : (x.test T u).bill v < b) (a : Clock) :
    ∀ᶠ t in horizon, (x.trial T (t-a)).bill v < b := by
  obtain ⟨d,lim,ev⟩ := h.complete_to a
  filter_upwards [ev,lim.eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with t ⟨hd,hh,g⟩ ht
  have j : (x.test T u).Adv (x.test (scale 0 T) (d t)) (x.trial T (t-a)) :=
    ⟨g.push.add ((XPush.stationary T).pull _),g.q⟩
  refine (j.bill v
    (h.valid.add ((good_pull _).mpr hT))
    (hd.add ((good_pull _).mpr (good_collapseX T)))).trans_lt ?_
  rw [show (x.test (scale 0 T) (d t)).bill .cold = (d t).bill .cold by
    exact congrArg (· - (d t).q) (cost_collapseX C hd hh T)]
  exact lt_sub_iff_add_lt'.mp ht

lemma Quote.nonneg (h : x.Quote u) (hx : x.Pulse) : 0 ≤ u.bill .cold := by
  by_contra! hu
  obtain ⟨b,hb,b0⟩ := exists_between hu
  have e := h.eventually_lt good_zero (v := .cold) (b := b) (by simpa using hb) 0
  simp only [trial_zero, sub_zero] at e
  exact b0.not_ge (le_of_tendsto hx.capture_zero (e.mono fun _ g => g.le))

lemma Quote.fees (h : x.Quote u) {w : XShot C Ω} (k : x.Quote w) (f : Fees K) :
    f.total u.cfg = f.total w.cfg := by
  obtain ⟨_,_,a⟩ := h.complete_to 0
  obtain ⟨_,_,b⟩ := k.complete_to 0
  obtain ⟨_,⟨_,_,i⟩,_,_,j⟩ := (a.and b).exists
  exact (i.push.fees f).2.trans (j.push.fees f).2.symm

/-- Price after a test (already stripped of the charge).
This equals both a synchronized reel limit and an infimum searched
over a more generous class of quotes. -/
def price (x : XReel C Ω α) (v : Flavor K) (T : XCfg S K α) : ℝ :=
  ⨅ w : {w // x.Quote w}, (x.test T w.1).bill v

namespace Roll

variable (hx : x.Roll)
include hx

lemma price_quote (h : x.Quote u) (v : Flavor K) (hT : T.Good) :
    x.price v T ≤ (x.test T u).bill v := by
  refine ciInf_le (f := fun w : {w // x.Quote w} => (x.test T w.1).bill v) ?_ ⟨u,h⟩
  refine ⟨-(Fintype.card (Arch K) * C.fees.total u.cfg), ?_⟩
  rintro _ ⟨⟨w,k⟩,rfl⟩
  rw [h.fees k]
  refine le_trans (b := w.bill v)
    (neg_le_iff_add_nonneg.mpr ((k.nonneg hx.toPulse).trans (XShot.lower v k.valid))) ?_
  exact sub_le_sub_right (C.mono _ k.valid ((good_pull _).mpr hT)) _

lemma price_le (v : Flavor K) (hT : T.Good) (hs : 0 ≤ s) :
    x.price v T ≤ (x.trial T s).bill v :=
  hx.price_quote (hx.quote hs) v hT

lemma tendsto_sub (v : Flavor K) (hT : T.Good) (a : Clock) :
    Tendsto (fun t => (x.trial T (t-a)).bill v) horizon (𝓝 (x.price v T)) := by
  refine tendsto_order.2 ⟨fun _ hb => ?_, fun b hb => ?_⟩
  · exact (eventually_ge a).mono fun _ ht => hb.trans_le (hx.price_le v hT (sub_nonneg.mpr ht))
  · have : Nonempty {w // x.Quote w} := ⟨⟨_,hx.quote le_rfl⟩⟩
    obtain ⟨⟨_,h⟩,k⟩ := exists_lt_of_ciInf_lt hb
    exact h.eventually_lt hT k a

lemma tendsto (v : Flavor K) (hT : T.Good) :
    Tendsto (fun t => (x.trial T t).bill v) horizon (𝓝 (x.price v T)) := by
  simpa using hx.tendsto_sub v hT 0

lemma tendsto_base (v : Flavor K) :
    Tendsto (fun t => (x.shot t).bill v) horizon (𝓝 (x.price v 0)) := by
  simpa using hx.tendsto v good_zero

lemma cold_zero : x.price .cold 0 = 0 :=
  tendsto_nhds_unique (hx.tendsto_base _) hx.capture_zero

lemma reaches_le (hy : y.Roll) (h : x.Reaches y) (v : Flavor K) (hT : T.Good) :
    y.price v T ≤ x.price v T := by
  apply ge_of_tendsto (hx.tendsto v hT)
  filter_upwards [eventually_ge 0] with t ht
  rw [trial,h.port]
  exact hy.price_quote (h.quote hx.toPulse ht) v hT

lemma compare_raw {U : XCfg S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good)
    (h : ∀ᶠ s in horizon, C.cost v (x.trial T s).cfg ≤ C.cost v (x.trial U s).cfg) :
    x.price v T ≤ x.price v U :=
  le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hU)
    (h.mono fun _ g => sub_le_sub_right g _)

lemma eq_raw {U : XCfg S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good)
    (h : ∀ᶠ s in horizon, C.cost v (x.trial T s).cfg = C.cost v (x.trial U s).cfg) :
    x.price v T = x.price v U :=
  le_antisymm
    (hx.compare_raw v hT hU (h.mono fun _ g => g.le))
    (hx.compare_raw v hU hT (h.mono fun _ g => g.ge))

lemma mono {U : XCfg S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    x.price v T ≤ x.price v (T+U) := by
  apply hx.compare_raw v hT (hT.add hU)
  filter_upwards [eventually_ge 0] with s hs
  rw [trial_cfg (T := T+U),map_add,← add_assoc]
  exact C.mono _ (hx.trial_valid hT hs) ((good_pull _).mpr hU)

lemma base_le (v : Flavor K) (hT : T.Good) : x.price v 0 ≤ x.price v T := by
  simpa using hx.mono v good_zero hT

lemma nonneg (hT : T.Good) : 0 ≤ x.price .cold T :=
  hx.cold_zero ▸ hx.base_le .cold hT

lemma fin_le (v : FinPlace K) (hT : T.Good) :
    x.price (.fin v) T ≤ x.price .cold T := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hT)
  exact (eventually_ge 0).mono fun _ hs =>
    sub_le_sub_right (C.fin_le (hx.trial_valid hT hs) _) _

lemma fees_trial (T : XCfg S K α) (hs : 0 ≤ s) (f : Fees K) :
    f.total (x.trial T s).cfg = f.total (x.trial T 0).cfg := by
  rw [trial_cfg,trial_cfg, fees_addX,fees_addX, (hx.quote hs).fees (hx.quote le_rfl)]

lemma upper (v : Flavor K) (hT : T.Good) :
    x.price v T ≤ x.price .cold T + C.fees.total (x.trial T 0).cfg := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← hx.fees_trial T hs]
  exact XShot.upper v (hx.trial_valid hT hs)

lemma lower (v : Flavor K) (hT : T.Good) :
    x.price .cold T ≤ x.price v T +
      Fintype.card (Arch K) * C.fees.total (x.trial T 0).cfg := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← hx.fees_trial T hs]
  exact XShot.lower v (hx.trial_valid hT hs)

lemma pf (hT : T.Good) (p : Finset (FinPlace K)) :
    ∑ v ∈ p, (x.price .cold T - x.price (.fin v) T) ≤
    ∑ σ, (x.price (.arch σ) T - x.price .cold T) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun _ _ => (hx.tendsto _ hT).sub (hx.tendsto _ hT))
    (tendsto_finsetSum _ fun _ _ => (hx.tendsto _ hT).sub (hx.tendsto _ hT))
  filter_upwards [eventually_ge 0] with s hs
  simp only [XShot.bill, sub_sub_sub_cancel_right]
  exact C.pf (hx.trial_valid hT hs) p

lemma collapse (hp : x.Ported) (hT : T.Good) (U : XCfg S K α) :
    x.price .cold (T + scale 0 U) = x.price .cold T := by
  apply hx.eq_raw _ (hT.add (good_collapseX U)) hT
  filter_upwards [eventually_ge 0] with s hs
  rw [trial_cfg,map_add,← add_assoc]
  exact cost_collapseX C (hx.trial_valid hT hs) (hp hs).add U

end Roll

omit [NumberField K] in
lemma _root_.OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XPush.good {T U V : XCfg S K α}
    (p : XPush T U V) (hT : T.Good) (hU : U.Good) : V.Good :=
  (p (1/2) ⟨by norm_num, by norm_num⟩).good ⟨by norm_num, by norm_num⟩
    (hT.scale (by norm_num)) (hU.scale (by norm_num))

lemma Joined.price_le {z : XReel C Ω α} (j : Joined x y z)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    (v : Flavor K) {U V : XCfg S K α} (hT : T.Good) (hU : U.Good)
    (p : XPush T U V) :
    z.price v V ≤ x.price v T + y.price .cold U := by
  apply ge_of_tendsto ((hx.tendsto _ hT).add (hy.tendsto _ hU))
  filter_upwards [eventually_ge 0] with s hs
  exact (hz.price_le v (p.good hT hU) (add_nonneg hs hs)).trans
    ((j.trial hs hs p).bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs))

lemma Stock.price_push (hx : x.Stock) (v : Flavor K)
    {U V : XCfg S K α} (hT : T.Good) (hU : U.Good) (p : XPush T U V) :
    x.price v V ≤ x.price v T + x.price .cold U :=
  hx.joined.price_le hx.roll hx.roll hx.roll v hT hU p

/-- XReel homogeneity generalized to a relation between two different reels. -/
structure Scaled (x y : XReel C Ω α) (r : ℝ) : Prop where
  port : y.port = x.port
  eq {s : Clock} : 0 ≤ s → y.shot (r • s) = XShot.scale r (x.shot s)

variable {r : ℝ}

omit [Finite Ω] [Nonempty Ω] in
lemma Hom.scaled (h : x.Hom) (hr : 0 ≤ r) : Scaled x x r := ⟨rfl, fun hs => h hr hs⟩

omit [Finite Ω] [Nonempty Ω] in
lemma Scaled.trial (h : Scaled x y r) (T : XCfg S K α) (hs : 0 ≤ s) :
    y.trial (scale r T) (r • s) = XShot.scale r (x.trial T s) := by
  ext1 <;> simp [h.port, h.eq hs, pull_scale]

lemma Scaled.cold (h : Scaled x y r) (hr : 0 ≤ r) (hx : x.Roll) (hy : y.Roll)
    (hT : T.Good) :
    y.price .cold (scale r T) = r * x.price .cold T := by
  apply le_antisymm
  · apply ge_of_tendsto ((hx.tendsto _ hT).const_mul r)
    filter_upwards [eventually_ge 0] with s hs
    rw [← XShot.scale_bill (hx.trial_valid hT hs) hr, ← h.trial T hs]
    exact hy.price_le _ (hT.scale hr) (smul_nonneg hr hs)
  rcases hr.eq_or_lt with rfl|hp
  · rw [zero_mul]; exact hy.nonneg (hT.scale hr)
  apply ge_of_tendsto (hy.tendsto _ (hT.scale hr))
  filter_upwards [eventually_ge 0] with s hs
  have ht := smul_nonneg (inv_pos.mpr hp).le hs
  refine (mul_le_mul_of_nonneg_left (hx.price_le _ hT ht) hr).trans_eq ?_
  rw [← XShot.scale_bill (hx.trial_valid hT ht) hr, ← h.trial T ht, smul_inv_smul₀ hp.ne']

lemma Scaled.fees (h : Scaled x y r) (T : XCfg S K α) (f : Fees K) :
    f.total (y.trial (scale r T) 0).cfg = f.total (x.trial T 0).cfg := by
  have t := h.trial T le_rfl
  rw [smul_zero] at t
  rw [t,XShot.cfg_scale,fees_scaleX]

lemma Stock.scale (hx : x.Stock) (hT : T.Good) (hr : 0 ≤ r) :
    x.price .cold (scale r T) = r * x.price .cold T :=
  (hx.hom.scaled hr).cold hr hx.roll hx.roll hT

lemma Stock.expansion (hx : x.Stock) (v : Flavor K)
    {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hT : T.Good) :
    x.price v (XCfg.scale t T) ≤
      x.price v (XCfg.scale r T) + (t-r) * x.price .cold T := by
  have hh := sub_nonneg.mpr ht
  simpa only [add_sub_cancel, hx.scale hT hh]
    using hx.price_push v (hT.scale hr) (hT.scale hh) (XPush.along T hr hh)

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.ReelIso -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

/-- Reindex both labels and visible alphabet. -/
def rename (y : XReel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : XReel C Ω α where
  shot s := XShot.pull E (y.shot s)
  port := e.symm ∘ y.port ∘ E

structure Iso (x : XReel C Ω α) (y : XReel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Prop where
  shot (s) : x.shot s = XShot.pull E (y.shot s)
  port : e ∘ x.port = y.port ∘ E

variable {x : XReel C Ω α} {y : XReel C Ω' β} {e : α ≃ β} {E : Ω ≃ Ω'}

lemma Iso.comm (h : x.Iso y e E) (i) : e (x.port i) = y.port (E i) :=
  congrFun h.port i

lemma rename_iso (y : XReel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') :
    (y.rename e E).Iso y e E :=
  ⟨fun _ => rfl, funext fun _ => Equiv.apply_symm_apply ..⟩

lemma Iso.eq_rename (h : x.Iso y e E) : x = y.rename e E :=
  XReel.ext (funext h.shot) (funext fun i => e.eq_symm_apply.mpr (h.comm i))

lemma Iso.refl (x : XReel C Ω α) : x.Iso x (.refl _) (.refl _) :=
  ⟨fun _ => Eq.symm XShot.pull_id, rfl⟩

lemma Iso.symm (h : x.Iso y e E) : y.Iso x e.symm E.symm := by
  refine ⟨fun s => ?_, funext fun j => ?_⟩
  · rw [h.shot,XShot.pull_pull]; simp
  · apply e.injective; simp [h.comm]

lemma Iso.trans {Ω'' γ : Type} {z : XReel C Ω'' γ} {d : β ≃ γ} {D : Ω' ≃ Ω''}
    (h : x.Iso y e E) (g : y.Iso z d D) :
    x.Iso z (e.trans d) (E.trans D) := by
  refine ⟨fun s => ?_, funext fun i => ?_⟩
  · rw [h.shot,g.shot,XShot.pull_pull]; rfl
  · simp [h.comm,g.comm]

lemma Iso.onto (h : x.Iso y e E) (hy : Function.Surjective y.port) :
    Function.Surjective x.port := by
  intro a
  obtain ⟨i,hi⟩ := (hy.comp E.surjective) (e a)
  exact ⟨i,e.injective ((h.comm i).trans hi)⟩

lemma Iso.trial (h : x.Iso y e E) (T : XCfg S K β) (s : Clock) :
    x.trial (pull e T) s = XShot.pull E (y.trial T s) := by
  ext1 <;> simp [h.shot,pull_pull,h.port]

lemma Iso.ported (h : x.Iso y e E) (hy : y.Ported) : x.Ported := by
  rw [h.eq_rename]
  exact fun _ hs => ((hy hs).pull E).comp _

lemma Iso.port_eq {a : XReel C Ω α} {b : XReel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E) (p : y.port = b.port) :
    x.port = a.port :=
  e.injective.comp_left (by simp only [h.port,g.port,p])

lemma Iso.joined {x₂ x₃ : XReel C Ω α} {y₂ y₃ : XReel C Ω' β}
    (i : x.Iso y e E) (j : x₂.Iso y₂ e E) (k : x₃.Iso y₃ e E)
    (h : Joined y y₂ y₃) : Joined x x₂ x₃ :=
  ⟨i.port_eq k h.left,j.port_eq k h.right,fun hs ht => by
    rw [i.shot,j.shot,k.shot]
    exact (h.adv hs ht).pull _⟩

lemma Iso.scaled {a : XReel C Ω α} {b : XReel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E)
    {r : ℝ} (p : Scaled y b r) :
    Scaled x a r :=
  ⟨g.port_eq h p.port,fun hs => by rw [g.shot,h.shot,p.eq hs,XShot.pull_scale]⟩

lemma Iso.hom (h : x.Iso y e E) (hy : y.Hom) : x.Hom :=
  fun _ hr _ hs => (h.scaled h (hy.scaled hr)).eq hs

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Iso.pulse (h : x.Iso y e E) (hy : y.Pulse) : x.Pulse := by
  constructor
  · rw [funext h.shot]
    exact hy.light.map _
  · intro s hs
    rw [h.shot]
    exact (hy.valid hs).pull E.injective
  · intro a
    refine (hy.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    rw [h.shot,XShot.pull_bill _ (hy.valid (sub_nonneg.mpr hs))]

lemma Iso.reaches {a : XReel C Ω α} {b : XReel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E)
    (p : y.Reaches b) : x.Reaches a := by
  obtain ⟨u,m,n,j⟩ := p
  have k := rename_iso u e E
  exact ⟨_,k.pulse m,k.ported n,h.joined k g j⟩

lemma Iso.roll (h : x.Iso y e E) (hy : y.Roll) : x.Roll :=
  ⟨h.pulse hy.toPulse,h.reaches h hy.reaches⟩

lemma Iso.stock (h : x.Iso y e E) (hy : y.Stock) : x.Stock :=
  ⟨h.pulse hy.toPulse,h.onto hy.onto,h.ported hy.ported,
      h.joined h h hy.joined,h.hom hy.hom⟩

lemma Iso.price (h : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
    {T : XCfg S K β} (hT : T.Good) :
    x.price v (pull e T) = y.price v T := by
  apply tendsto_nhds_unique ((h.roll hy).tendsto v ((good_pull _).mpr hT))
  refine (hy.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [h.trial, XShot.pull_bill _ (hy.trial_valid hT hs)]

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.ReelProduct -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

def unit (C : Costs S K) : XReel C Unit Unit :=
  ⟨fun _ => 0,id⟩

@[simp] lemma unit_shot (s) : (unit C).shot s = 0 := rfl
@[simp] lemma unit_port : (unit C).port = id := rfl

lemma stock_unit : (unit C).Stock where
  light := Light.const _
  valid _ := valid_zero
  capture _ := by
    have h : (0 : XShot C Unit).bill .cold = 0 := by
      simpa using XShot.scale_bill (x := (0 : XShot C Unit)) valid_zero le_rfl
    simp [h]
  onto := Function.surjective_id
  ported := fun _ _ _ _ _ => Subsingleton.elim ..
  joined := ⟨rfl,rfl,fun _ _ => XShot.Adv.zero⟩
  hom := fun _ _ _ _ => (map_zero _).symm

def prod (x : XReel C Ω α) (y : XReel C Ω' β) : XReel C (Ω × Ω') (α × β) where
  shot s := (x.shot s).prod (y.shot s)
  port := Prod.map x.port y.port

variable {x x' x'' : XReel C Ω α} {y y' y'' : XReel C Ω' β}

@[simp] lemma prod_shot {s} : (x.prod y).shot s = (x.shot s).prod (y.shot s) := rfl
@[simp] lemma prod_port : (x.prod y).port = Prod.map x.port y.port := rfl

lemma prod_trial (T : XCfg S K α) (U : XCfg S K β) (s : Clock) :
    (x.prod y).trial (T.prod U) s = (x.trial T s).prod (y.trial U s) := by
  ext1
  · simp only [trial_cfg, prod_shot, XShot.cfg_prod, prod_port, XCfg.prod,
      map_add,pull_pull]
    abel
  · rfl

lemma prod_comm_iso (x : XReel C Ω α) (y : XReel C Ω' β) :
    (x.prod y).Iso (y.prod x) (Equiv.prodComm ..) (Equiv.prodComm ..) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot,XShot.prod,map_add,XShot.pull_pull]
  exact add_comm ..

lemma prod_assoc_iso {Ω'' γ : Type} (x : XReel C Ω α) (y : XReel C Ω' β) (z : XReel C Ω'' γ) :
    ((x.prod y).prod z).Iso (x.prod (y.prod z)) (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot, XShot.prod, map_add, XShot.pull_pull]
  exact add_assoc ..

lemma prod_unit_iso (x : XReel C Ω α) :
    (x.prod (unit C)).Iso x (Equiv.prodPUnit _) (Equiv.prodPUnit _) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot, unit_shot, XShot.prod, map_zero, add_zero]; rfl

lemma Iso.prod {A B α' β' : Type} {u : XReel C A α'} {v : XReel C B β'}
    {e E d D} (h : x.Iso u e E) (k : y.Iso v d D) :
    (x.prod y).Iso (u.prod v) (e.prodCongr d) (E.prodCongr D) := by
  constructor
  · intro s
    simp only [prod_shot,h.shot,k.shot,XShot.prod,map_add,XShot.pull_pull]
    rfl
  · funext ⟨i,j⟩; exact Prod.ext (h.comm i) (k.comm j)

omit [NumberField K] in
lemma prod_holds {X : XCfg S K Ω} {Y : XCfg S K Ω'} {p : S.Site}
    {f : Ω → α} {g : Ω' → β} (h : X.Holds p f) (k : Y.Holds p g) :
    (X.prod Y).Holds p (Prod.map f g) :=
  fun _ _ a => Prod.ext ((h.pull Prod.fst).add a) ((k.pull Prod.snd).add_left a)

lemma Ported.prod (hx : Ported x) (hy : Ported y) : Ported (x.prod y) :=
  fun _ hs => prod_holds (hx hs) (hy hs)

lemma Joined.prod (hx : Joined x x' x'') (hy : Joined y y' y'') :
    Joined (x.prod y) (x'.prod y') (x''.prod y'') :=
  ⟨congrArg₂ Prod.map hx.left hy.left,congrArg₂ Prod.map hx.right hy.right,
    fun hs ht => (hx.adv hs ht).prod (hy.adv hs ht)⟩

lemma Scaled.prod {r : ℝ} (hx : Scaled x x' r) (hy : Scaled y y' r) :
    Scaled (x.prod y) (x'.prod y') r :=
  ⟨congrArg₂ Prod.map hx.port hy.port,fun hs => by
    rw [prod_shot,prod_shot,hx.eq hs,hy.eq hs,XShot.scale_prod]⟩

lemma Hom.prod (hx : x.Hom) (hy : y.Hom) : (x.prod y).Hom :=
  fun _ hr _ hs => ((hx.scaled hr).prod (hy.scaled hr)).eq hs

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Pulse.prod (hx : x.Pulse) (hy : y.Pulse) : (x.prod y).Pulse where
  light := hx.light.combine hy.light XShot.prod
  valid hs := (hx.valid hs).prod (hy.valid hs)
  capture a := by
    have h := (hx.capture a).add (hy.capture a)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (XShot.prod_bill _ (hx.valid (sub_nonneg.mpr hs)) (hy.valid (sub_nonneg.mpr hs))).symm

lemma Reaches.prod (hx : x.Reaches x') (hy : y.Reaches y') :
    (x.prod y).Reaches (x'.prod y') := by
  obtain ⟨_,a,b,c⟩ := hx
  obtain ⟨_,u,v,w⟩ := hy
  exact ⟨_,a.prod u,b.prod v,c.prod w⟩

lemma Roll.prod (hx : x.Roll) (hy : y.Roll) : (x.prod y).Roll :=
  ⟨hx.toPulse.prod hy.toPulse,hx.reaches.prod hy.reaches⟩

lemma Stock.prod (hx : x.Stock) (hy : y.Stock) : (x.prod y).Stock :=
  ⟨hx.toPulse.prod hy.toPulse,hx.onto.prodMap hy.onto,hx.ported.prod hy.ported,
    hx.joined.prod hy.joined,hx.hom.prod hy.hom⟩

lemma Quote.prod {u : XShot C Ω} {v : XShot C Ω'}
    (hx : x.Quote u) (hy : y.Quote v) : (x.prod y).Quote (u.prod v) := by
  refine ⟨hx.valid.prod hy.valid, fun a => ?_⟩
  obtain ⟨d,l,e⟩ := hx.complete_to a
  obtain ⟨d',l',e'⟩ := hy.complete_to a
  refine ⟨fun t => (d t).prod (d' t), ?_, ?_⟩
  · have h := l.add l'
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [e,e'] with t i j
    exact (XShot.prod_bill _ i.1 j.1).symm
  · filter_upwards [e,e'] with t ⟨i,h,k⟩ ⟨j,h',k'⟩
    exact ⟨i.prod j,prod_holds h h',k.prod k'⟩

lemma Roll.price_prod (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : XCfg S K α} {U : XCfg S K β} (hT : T.Good) (hU : U.Good) :
    (x.prod y).price v (T.prod U) = x.price v T + y.price v U := by
  have hp : (T.prod U).Good := by simp [XCfg.prod,hT,hU]
  apply tendsto_nhds_unique ((hx.prod hy).tendsto v hp)
  refine ((hx.tendsto v hT).add (hy.tendsto v hU)).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [prod_trial,XShot.prod_bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs)]

lemma Roll.base_prod (hx : x.Roll) (hy : y.Roll) (v : Flavor K) :
    (x.prod y).price v 0 = x.price v 0 + y.price v 0 := by
  simpa [XCfg.prod] using hx.price_prod hy v good_zero good_zero

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
