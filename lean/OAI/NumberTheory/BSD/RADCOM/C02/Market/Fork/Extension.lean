module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Budget
public import OAI.NumberTheory.RankCircuits.DeskTheory.Credit

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Capital -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- Packaged Ready reel. Our desks. -/
structure XStation (C : Costs S K) (α : Type) where
  Ω : Type
  [fin : Finite Ω]
  [inh : Nonempty Ω]
  reel : XReel C Ω α
  ready : reel.Ready

attribute [instance] XStation.fin XStation.inh

lemma XStation.finite (x : XStation C α) : Finite α :=
  Finite.of_surjective _ x.ready.onto

lemma XStation.nonempty (x : XStation C α) : Nonempty α :=
  Nonempty.map x.reel.port inferInstance

abbrev XReel.Ready.box [Finite Ω] [Nonempty Ω] {x : XReel C Ω α} (hx : x.Ready) : XStation C α :=
  ⟨Ω, x, hx⟩

/-- Desk with alphabet. -/
structure XBundle (C : Costs S K) where
  α : Type
  st : XStation C α

namespace XBundle

def prod (x y : XBundle C) : XBundle C :=
  ⟨_, (x.st.ready.prod y.st.ready).box⟩

instance : Setoid (XBundle C) where
  r x y := ∃ e E, x.st.reel.Iso y.st.reel e E
  iseqv :=
    ⟨fun _ => ⟨_, _, XReel.Iso.refl _⟩,
     by rintro _ _ ⟨_,_,h⟩; exact ⟨_, _, h.symm⟩,
     by rintro _ _ _ ⟨_,_,h⟩ ⟨_,_,g⟩; exact ⟨_, _, h.trans g⟩⟩

end XBundle

def XClasses (C : Costs S K) := Quotient (α := XBundle C) inferInstance

namespace XClasses

def mk (b : XBundle C) : XClasses C := Quotient.mk' b

lemma exists_rep (t : XClasses C) : ∃ b, mk b = t := Quotient.exists_rep _

lemma congr {x y : XBundle C} {e E} (i : x.st.reel.Iso y.st.reel e E) :
    mk x = mk y := Quotient.sound ⟨_,_,i⟩

instance : Zero (XClasses C) := ⟨mk ⟨_,XReel.ready_unit.box⟩⟩
instance : Add (XClasses C) :=
  ⟨Quotient.map₂ XBundle.prod (by
    rintro _ _ ⟨_,_,h⟩ _ _ ⟨_,_,k⟩
    exact ⟨_,_,h.prod k⟩)⟩

lemma zero_eq : (0 : XClasses C) = mk ⟨_,XReel.ready_unit.box⟩ := rfl
lemma add_eq (x y : XBundle C) : mk x + mk y = mk (x.prod y) := rfl

lemma comm (a b : XClasses C) : a + b = b + a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  obtain ⟨y,rfl⟩ := exists_rep b
  rw [add_eq, add_eq]
  exact congr (XReel.prod_comm_iso x.st.reel y.st.reel)

lemma ident (a : XClasses C) : a + 0 = a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  rw [zero_eq, add_eq]
  exact congr (XReel.prod_unit_iso x.st.reel)

instance : AddCommMonoid (XClasses C) where
  add_zero := ident
  add_comm := comm
  zero_add _ := (comm ..).trans (ident _)
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := exists_rep a
    obtain ⟨y,rfl⟩ := exists_rep b
    obtain ⟨z,rfl⟩ := exists_rep c
    simp only [add_eq]
    exact congr (XReel.prod_assoc_iso x.st.reel y.st.reel z.st.reel)
  nsmul := nsmulRec

def budget : XClasses C → ℝ :=
  Quotient.lift (fun x : XBundle C => x.st.reel.budget) (by
    rintro x y ⟨_,_,i⟩
    exact i.budget y.st.ready.roll)

lemma budget_nonneg (a : XClasses C) : 0 ≤ a.budget := by
  obtain ⟨x,rfl⟩ := exists_rep a
  exact x.st.ready.roll.budget_nonneg

def cap : XClasses C → ℝ :=
  (Credit.exists_credit budget_nonneg).choose

lemma credit : Credit (budget (C := C)) cap :=
  (Credit.exists_credit budget_nonneg).choose_spec

end XClasses

namespace XReel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : XReel C Ω α} {y : XReel C Ω' β}
variable {T U : XCfg S K α}

namespace Ready

def cls (hx : x.Ready) : XClasses C := XClasses.mk ⟨_,hx.box⟩

lemma unit_cls : (ready_unit (C := C)).cls = 0 := rfl
lemma prod_cls (hx : x.Ready) (hy : y.Ready) :
    (hx.prod hy).cls = hx.cls + hy.cls := rfl

lemma iso_cls (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) :
    hx.cls = hy.cls := XClasses.congr i

lemma cls_budget (hx : x.Ready) : hx.cls.budget = x.budget := rfl

/-- Height credit. -/
def cap (hx : x.Ready) := hx.cls.cap

lemma cap_nonneg (hx : x.Ready) : 0 ≤ hx.cap := XClasses.credit.nonneg _

lemma cap_le (hx : x.Ready) : hx.cap ≤ x.budget :=
  (XClasses.credit.le _).trans hx.cls_budget.le

lemma cap_prod (hx : x.Ready) (hy : y.Ready) : hx.cap + hy.cap ≤ (hx.prod hy).cap := by
  unfold cap
  rw [prod_cls]
  exact XClasses.credit.add _ _

lemma cap_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.cap = hy.cap :=
  congrArg XClasses.cap (iso_cls hx hy i)

lemma cap_mono (hx : x.Ready) (hy : y.Ready)
    (h : ∀ {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] (z : XReel C Ω₁ γ),
      z.Ready → (x.prod z).budget ≤ (y.prod z).budget) :
    hx.cap ≤ hy.cap := by
  apply XClasses.credit.mono
  intro t
  obtain ⟨z,rfl⟩ := XClasses.exists_rep t
  change (hx.cls + z.st.ready.cls).budget ≤ (hy.cls + z.st.ready.cls).budget
  rw [← prod_cls, ← prod_cls, cls_budget, cls_budget]
  exact h _ z.st.ready

/-- Height. -/
def ht (hx : x.Ready) := x.pot 0 - hx.cap

lemma ht_nonneg (hx : x.Ready) : 0 ≤ hx.ht :=
  sub_nonneg.mpr (hx.cap_le.trans (hx.roll.budget_le good_zero))

lemma ht_prod (hx : x.Ready) (hy : y.Ready) : (hx.prod hy).ht ≤ hx.ht + hy.ht := by
  unfold ht
  rw [hx.roll.pot_prod hy.roll, ← add_sub_add_comm]
  exact sub_le_sub le_rfl (hx.cap_prod hy)

lemma ht_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.ht = hy.ht := by
  unfold ht; rw [i.pot hy.roll, cap_iso hx hy i]

lemma tight (hx : x.Ready) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (z : XBundle C), 0 < n ∧
      (n • hx.cls + z.st.ready.cls).budget < n * (hx.cap + ε) + z.st.ready.cap := by
  obtain ⟨n,t,p,h⟩ := XClasses.credit.tight hx.cls ε hε
  obtain ⟨z,rfl⟩ := XClasses.exists_rep t
  exact ⟨n,z,p,h⟩

end Ready
end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Edge -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α} {M : ℝ → XReel C Ω α} {r : ℝ}

lemma Rail.suffix (h : Rail x M r) {T : XCfg S K α} (hT : T.Good) :
    Rail (x.attach T)
      (fun a => (M a).install (fun t => XShot.scale t (x.tariff T))) r where
  zero := by rw [h.zero]; rfl
  onto := h.onto
  pulse a := (h.roll a).install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht =>
      (h.price a _ (hT.scale ht)).trans (h.stock.scale hT ht))
  ported a := (h.ported a).install _
  joined a b := (h.joined a b).install fun _ _ hs ht => XShot.Adv.along _ hs ht
  scaled hp a := (h.scaled hp a).install fun _ ht => (XShot.scale_scale hp ht).symm
  q a s := by
    rw [install_shot,attach_shot,XShot.q_add,XShot.q_add,XShot.q_pull,XShot.q_pull,h.q,add_right_comm]

lemma Rail.rebase (h : Rail x M r) {f : α → β} (hf : Function.Surjective f)
    (d : ℝ → Clock → ℝ) (hl : ∀ a, Light (d a))
    (hp : ∀ a, ((M a).rebase f (d a)).Ported)
    (ha : ∀ a b s t, d (a+b) (s+t) = d a s + d b t)
    (hh : ∀ p a s, d (p*a) (p • s) = p * d a s) :
    Rail (x.rebase f (d 0)) (fun a => (M a).rebase f (d a)) r where
  zero := by rw [h.zero]
  onto := hf.comp h.onto
  pulse a := (h.pulse a).rebase _ (hl a)
  ported := hp
  joined a b := (h.joined a b).rebase _ (ha a b)
  scaled ht a := (h.scaled ht a).rebase _ (hh _ _)
  q := h.q

/-- Residual reel: attach a record in the far positive direction. -/
def residual (x : XReel C Ω α) (f : α → β) :=
  x.attach (sendX 1 f)

lemma Stock.residual (hx : x.Stock) (f : α → β) :
    (x.residual f).Stock :=
  hx.attach good_sendX

@[simp] lemma residual_port {f : α → β} :
    (x.residual f).port = x.port := rfl

lemma residual_cfg (f : α → β) {s : Clock} (hs : 0 ≤ s.now) :
    ((x.residual f).shot s).cfg =
      (x.shot s.rest).cfg + sendX s.now (f ∘ x.port) := by
  rw [residual,attach_cfg,scale_sendX hs,mul_one,pull_sendX]

section Line

private def script (x : XReel C Ω α) (f : α → β) (b t : ℝ) : XShot C α :=
  ⟨shift b (scale t (sendX 1 f)), (t+b)*x.H f⟩

variable (f : α → β)

private lemma script_cfg (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (script x f b t).cfg = sendX (t+b) f := by
  rw [script]
  dsimp
  rw [scale_sendX ht,mul_one,shift_sendX]

private lemma script_zero (t : ℝ) :
    script x f 0 t = XShot.scale t (x.tariff (sendX 1 f)) := by
  ext1
  · exact shift_zero
  · exact congrArg (· * x.H f) (add_zero t)

private lemma Rail.edge (h : Rail x M r) (k : ℝ) :
    Rail (x.residual f)
      (fun a => (M a).install (script x f (k*a))) (r + k*x.H f) := by
  refine ⟨?_,h.onto,?_,fun a => (h.ported a).install _,?_,?_,?_⟩
  · rw [h.zero,mul_zero,funext (script_zero (x := x) f)]
    rfl
  · intro a
    apply (h.roll a).install_pulse
    · intro t ht
      rw [script_cfg _ _ ht]
      exact good_sendX
    · filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(k*a))] with t ht ht'
      rw [script_cfg _ _ ht,h.price _ _ good_sendX]
      exact h.stock.send_price _ (neg_le_iff_add_nonneg.mp ht')
  · intro a b
    rw [mul_add]
    refine (h.joined a b).install fun s t hs ht => ?_
    exact ⟨(XPush.along _ hs ht).shift _ _, by simp only [script]; ring⟩
  · intro p hp a
    refine (h.scaled hp a).install fun t ht => ?_
    ext1
    · simp only [script,XShot.cfg_scale]
      rw [mul_left_comm k p,scale_shift,scale_scale hp ht]
    · simp only [script,XShot.q_scale]; ring
  · intro a s
    simp only [install_shot,script,XShot.q_add,XShot.q_pull,h.q,residual,attach_q,H]
    ring

lemma Ready.residual_result (hx : x.Ready) :
    (x.residual f).Ready ∧ (x.residual f).e = x.e - x.H f := by
  obtain ⟨L,h⟩ := hx.mobile
  have b : (x.residual f).Behind := by
    unfold residual attach
    apply hx.behind.install
  have rail := h.toRail.edge f (-1)
  have m : Mobile (x.residual f)
      (fun a => (L a).install (script x f ((-1)*a))) (x.e - x.H f) := by
    refine ⟨by simpa only [sub_eq_add_neg,neg_one_mul] using rail,?_⟩
    intro a ha
    filter_upwards [rest_tendsto.eventually (h.slide ha)] with s hs
    rw [install_shot,XShot.cfg_add,XShot.cfg_pull,residual_port,
      residual,attach_cfg,h.port,map_add,add_right_comm _ _ (sendX _ _)]
    rw [← pull_shift, neg_one_mul]
    exact hs.add_right _
  exact ⟨m.ready b,m.entropy⟩

end Line

/-- Extend by a suffix at the old port, then fly to the far end of the
edge (rebasing the coordinate system). -/
def flight (x : XReel C Ω α) (f : α → β) (T : XCfg S K α) :=
  ((x.residual f).attach T).rebase f (fun s => -s.rest.now)

variable {T : XCfg S K α} {f : α → β}

@[simp] lemma flight_port : (x.flight f T).port = f ∘ x.port := rfl

lemma flight_shot (s : Clock) :
    (x.flight f T).shot s =
      XShot.shift (-s.rest.now) (((x.residual f).attach T).shot s) := rfl

lemma flight_cfg {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((x.flight f T).shot s).cfg =
      shift (-s.rest.now)
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + sendX 0 (f ∘ x.port) := by
  rw [flight_shot,XShot.cfg_shift,attach_cfg,residual_cfg f hs,residual_port,
    add_right_comm,map_add,shift_sendX,add_neg_cancel]

lemma Stock.flight_behind (hx : x.Stock) (f : α → β) (T : XCfg S K α) :
    (x.flight f T).Behind := by
  apply behind_of_full
  intro a
  filter_upwards [rest_tendsto.eventually (eventually_ge (cons (-a) 0))] with s hs
  rw [Clock.le_iff,now_cons,rest_cons] at hs
  refine ⟨-s.rest.now,by linarith only [hs.1],?_⟩
  rw [flight_port,flight_shot,XShot.cfg_shift,attach_cfg,XReel.residual,attach_cfg]
  have k := (hx.ported hs.2).comp f
  rw [show S.core (-s.rest.now) = Scene.shift (-s.rest.now) 0 by
    rw [← Scene.core_zero,Scene.shift_core,zero_add]]
  exact k.add.add.shift _

section

private def extending (x : XReel C Ω α) (f : α → β) (T : XCfg S K α)
    (a : ℝ) : XReel C Ω α :=
  (x.install (script x f a)).install
    (fun t => XShot.scale t ((x.residual f).tariff T))

private def rear (a : ℝ) (s : Clock) := -(s.rest.now+a)

private def soaring (x : XReel C Ω α) (f : α → β) (T : XCfg S K α)
    (a : ℝ) : XReel C Ω β :=
  (extending x f T a).rebase f (rear a)

private lemma soaring_cfg (a : ℝ) {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((soaring x f T a).shot s).cfg =
      shift (-(s.rest.now+a))
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + sendX 0 (f ∘ x.port) := by
  simp only [soaring,rear,extending,rebase_shot,install_shot,install_port,
    XShot.cfg_shift,XShot.cfg_add,XShot.cfg_pull,XShot.cfg_scale,tariff]
  rw [script_cfg _ _ hs, pull_sendX, add_right_comm, map_add, shift_sendX, add_neg_cancel]

lemma Stock.flight_result (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).Ready ∧ (x.flight f T).e = x.H f := by
  have line : Rail ((x.residual f).attach T) (extending x f T) (x.H f) := by
    unfold extending
    simpa only [one_mul,zero_add] using (hx.rail.edge f 1).suffix hT
  have ported (a : ℝ) : (soaring x f T a).Ported := by
    intro s hs
    rw [parts_nonneg,parts_nonneg (x := s.rest)] at hs
    rw [soaring_cfg _ hs.2.1]
    exact holds_record.add_left
  have rail : Rail (x.flight f T) (soaring x f T) (x.H f) := by
    rw [flight,← show rear 0 = (fun s => -s.rest.now) by ext; simp [rear]]
    exact line.rebase hf rear (fun a => .step fun _ => .step fun t => .const (-(t+a))) ported
      (by intros; simp only [rear,rest_add,now_add]; ring)
      (by intros; simp only [rear,rest_smul,now_smul]; ring)
  suffices m : Mobile (x.flight f T) (soaring x f T) (x.H f) from
    ⟨m.ready (hx.flight_behind f T),m.entropy⟩
  refine ⟨rail,?_⟩
  intro a ha
  filter_upwards [rest_tendsto.eventually (eventually_ge 0)] with s hs
  rw [parts_nonneg] at hs
  rw [soaring_cfg _ hs.1,flight_cfg hs.1,flight_port,map_add (shift (-a)),
    shift_shift, ← neg_add, shift_sendX, zero_add,
    add_right_comm _ (sendX (-a) _) (sendX 0 _)]
  apply XRD.cert
  apply XRD.between (a := -(s.rest.now+a)) (b := 0)
  · rw [show S.core (-(s.rest.now+a)) = Scene.shift (-(s.rest.now+a)) 0 by
      rw [← Scene.core_zero,Scene.shift_core,zero_add]]
    exact ((XRD.holds ((hx.ported hs.2).comp f)).add.shift _).add
  · exact XRD.record_self.add_left
  · exact neg_le_neg (le_add_of_nonneg_left hs.1)
  · exact neg_nonpos.mpr ha

end

lemma Stock.flight_base (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good)
    (v : Flavor K) :
    (x.flight f T).price v 0 = ((x.residual f).attach T).price v 0 := by
  unfold flight
  apply ((hx.residual f).attach hT).roll.rebase_base
  exact (hx.flight_result hf hT).1.roll

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Extension -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : XReel C Ω α} {y : XReel C Ω' β}
variable {T U : XCfg S K α}

/-- One desk extends another: joint entropy decreases, budget increases.
Both comparisons allow independent spectators. -/
structure Extension (x : XReel C Ω α) (y : XReel C Ω' β) (f : α → β) : Prop where
  onto : Function.Surjective f
  dom {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : XReel C Ω₁ γ} (hz : z.Ready)
    {A : Type} (g : β × γ → A) :
      (y.prod z).H g ≤ (x.prod z).H (g ∘ Prod.map f id)
  mono {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : XReel C Ω₁ γ} (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget

variable {f : α → β}

lemma Extension.trans {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω'']
    {z : XReel C Ω'' γ} {g : β → γ} (h : x.Extension y f) (k : y.Extension z g) :
    x.Extension z (g ∘ f) where
  onto := k.onto.comp h.onto
  dom hz _ r := (k.dom hz r).trans (h.dom hz _)
  mono hz := (h.mono hz).trans (k.mono hz)

lemma Extension.cap (h : x.Extension y f) (hx : x.Ready) (hy : y.Ready) :
    hx.cap ≤ hy.cap := hx.cap_mono hy (fun _ hz => h.mono hz)

lemma Extension.H (h : x.Extension y f) (hx : x.Roll) (hy : y.Roll)
    {A : Type} (g : β → A) : y.H g ≤ x.H (g ∘ f) := by
  rw [← (prod_unit_iso x).H hx (g ∘ f), ← (prod_unit_iso y).H hy g]
  exact h.dom ready_unit _

/-- Trial with independent clocks in a product. -/
def duet (x : XReel C Ω α) (y : XReel C Ω' β) (T : XCfg S K (α × β)) (s t : Clock) :=
  (x.prod y).test T ((x.shot s).prod (y.shot t))

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma duet_diag (T : XCfg S K (α × β)) (s) : x.duet y T s s = (x.prod y).trial T s := rfl

lemma Pulse.duet_valid (hx : x.Pulse) (hy : y.Pulse)
    {T : XCfg S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.duet y T s t).cfg.Valid :=
  ((hx.valid hs).prod (hy.valid ht)).add ((good_pull _).mpr hT)

lemma Roll.price_duet (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : XCfg S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.prod y).price v T ≤ (x.duet y T s t).bill v :=
  (hx.prod hy).price_quote ((hx.quote hs).prod (hy.quote ht)) v hT

/-- Generic budget comparison by approximating each test's profile
up to additive constants. -/
lemma Roll.budget_le_of (hx : x.Roll) (hy : y.Roll)
    (h : ∀ U : XCfg S K β, U.Good → ∀ t : Clock, 0 ≤ t →
      ∃ (T : XCfg S K α) (b : ℝ), T.Good ∧
        ∀ v, y.price v U ≤ x.price v T - b ∧
          x.price v T - b ≤ (y.trial U t).bill v) :
    x.budget ≤ y.budget := by
  refine le_budget fun U hU => le_pot fun s => ?_
  have : Nonempty (XCfg S K α) := ⟨0⟩
  choose! T b good sand using h U hU
  have tend (v : Flavor K) :
      Tendsto (fun t => x.price v (T t) - b t) horizon (𝓝 (y.price v U)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy.tendsto v hU)
      ((Clock.eventually_ge 0).mono fun t ht => (sand t ht v).1)
      ((Clock.eventually_ge 0).mono fun t ht => (sand t ht v).2)
  apply ge_of_tendsto (tendsto_flux (P := fun t v => x.profile (T t) v - b t) tend s)
  filter_upwards [Clock.eventually_ge 0] with t ht
  rw [flux_sub_const]
  exact (hx.budget_le (good t ht)).trans (hx.pot_le (good t ht) s)

section Scripts

variable {y : XReel C Ω β}

/-- Description of upper shot in terms of lower shot. -/
structure Script (S : Scene) (K : Type) [Field K] (α : Type) where
  A : XCfg S K α
  fee : ℝ
  depth : ℝ

structure Play (x : XReel C Ω α) (y : XReel C Ω β) (m : Script S K α) (s t : Clock) : Prop where
  cfg : shift m.depth (y.shot t).cfg = (x.shot s).cfg + pull x.port m.A
  q : (y.shot t).q = (x.shot s).q + m.fee

structure OpenScript (x : XReel C Ω α) (y : XReel C Ω β) (m : Script S K α) : Prop where
  good : m.A.Good
  pos : 0 ≤ m.depth
  play {s : Clock} : 0 ≤ s → ∃ t, 0 ≤ t ∧ Play x y m s t

/-- Upper shots are lower shots with scripts played, including a zero script. -/
structure Scripted (x : XReel C Ω α) (y : XReel C Ω β) (f : α → β) : Prop where
  port : y.port = f ∘ x.port
  cover {t : Clock} : 0 ≤ t → ∃ m, OpenScript x y m ∧ ∃ s, 0 ≤ s ∧ Play x y m s t
  zero : ∃ A, OpenScript x y ⟨scale 0 A,0,0⟩

variable {m : Script S K α} {γ : Type} {z : XReel C Ω' γ} {s t : Clock}

def Script.augment (m : Script S K α) (f : α → β) (T : XCfg S K (β × γ)) :=
  pull Prod.fst m.A + pull (Prod.map f (id (α := γ))) (shift m.depth T)

omit [Finite Ω] [Nonempty Ω] in
lemma OpenScript.good_aug (hm : OpenScript x y m)
    (f : α → β) {T : XCfg S K (β × γ)} (hT : T.Good) : (m.augment f T).Good := by
  simp [Script.augment, hm.good, hT]

lemma Play.bill (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (ht : 0 ≤ t) (v : Flavor K) {T : XCfg S K β} (hT : T.Good) :
    (y.trial T t).bill v =
      (x.trial (m.A + pull f (shift m.depth T)) s).bill v - m.fee := by
  unfold XShot.bill
  rw [← C.shift v (hy.trial_valid hT ht) m.depth]
  simp only [trial_cfg, trial_q, map_add, ← pull_shift, p.cfg, port, pull_pull,
    add_assoc, p.q, sub_add_eq_sub_sub]

lemma OpenScript.price (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (v : Flavor K) {T : XCfg S K β} (hT : T.Good) :
    y.price v T ≤ x.price v (m.A + pull f (shift m.depth T)) - m.fee := by
  have g : (m.A + pull f (shift m.depth T)).Good := by simp [hm.good,hT]
  apply ge_of_tendsto ((hx.tendsto v g).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  exact (hy.price_le v hT ht).trans (p.bill port hy.toPulse ht v hT).le

variable {T : XCfg S K (β × γ)}

lemma Play.bill_duet (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (hz : z.Pulse) (ht : 0 ≤ t) {r : Clock} (hr : 0 ≤ r)
    (v : Flavor K) (hT : T.Good) :
    (y.duet z T t r).bill v =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).bill v - m.fee := by
  have cfg : shift m.depth (y.duet z T t r).cfg =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).cfg := by
    simp only [duet, test, XShot.cfg_prod, XCfg.prod, prod_port, placeAt_port, placeAt_shot,
      XShot.cfg_shift, Script.augment, map_add, ← pull_shift, port, p.cfg, pull_pull]
    rw [add_assoc, add_assoc, add_assoc, add_left_comm (pull _ m.A)]
    rfl
  unfold XShot.bill
  rw [← C.shift v (hy.duet_valid hz hT ht hr) m.depth, cfg]
  simp only [duet, test, XShot.q_prod, placeAt_shot, XShot.q_shift, p.q]
  ring

lemma OpenScript.le_duet (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Roll) (v : Flavor K) (hT : T.Good) :
    (y.prod z).price v T ≤
      (x.prod (z.placeAt m.depth)).price v (m.augment f T) - m.fee := by
  apply ge_of_tendsto
    (((hx.prod (hz.placeAt _)).tendsto v (hm.good_aug f hT)).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  rw [← duet_diag, ← p.bill_duet port hy.toPulse hz.toPulse ht hs v hT]
  exact hy.price_duet hz v hT ht hs

lemma Scripted.budget (h : Scripted x y f)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget := by
  apply (hx.prod hz.roll).budget_le_of (hy.prod hz.roll)
  intro T hT t ht
  obtain ⟨m,hm,s,hs,p⟩ := h.cover ht
  refine ⟨sendX m.depth Prod.snd + m.augment f T, m.depth*z.e + m.fee,
    good_sendX.add (hm.good_aug f hT), fun v => ?_⟩
  rw [hx.move_snd hz hm.pos v (hm.good_aug f hT), sub_add_eq_sub_sub, add_sub_cancel_right]
  refine ⟨hm.le_duet h.port hx hy hz.roll v hT, ?_⟩
  rw [← duet_diag, p.bill_duet h.port hy.toPulse hz.toPulse ht ht v hT]
  exact sub_le_sub
    (hx.price_duet (hz.roll.placeAt _) v (hm.good_aug f hT) hs ht) le_rfl

lemma Scripted.cold (h : Scripted x y f)
    (hx : x.Stock) (hy : y.Stock) (hz : z.Stock) (hT : T.Good) :
    (y.prod z).price .cold T ≤ (x.prod z).price .cold (pull (Prod.map f id) T) := by
  obtain ⟨A,hm⟩ := h.zero
  apply (hm.le_duet h.port hx.roll hy.roll hz.roll .cold hT).trans
  simp only [Script.augment, placeAt_zero, pull_scale, shift_zero, sub_zero]
  rw [add_comm, (hx.prod hz).roll.collapse (hx.prod hz).ported ((good_pull _).mpr hT)]

lemma Scripted.extension (h : Scripted x y f)
    (hx : x.Stock) (hy : y.Stock) : x.Extension y f where
  onto b := by
    obtain ⟨i,hi⟩ := hy.onto b
    rw [h.port] at hi
    exact ⟨_,hi⟩
  dom hz _ g := by
    unfold H
    rw [← pull_sendX]
    exact h.cold hx hy hz.toStock good_sendX
  mono hz := h.budget hx.roll hy.roll hz

end Scripts
end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
