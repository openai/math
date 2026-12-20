module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Roll
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Budget
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Attach

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, Reel C (Ω i) (α i)}


abbrev proj {I : Type} {α : I → Type} (i : I) (x : ∀ i, α i) := x i

namespace Reel

/-- Family product. -/
def pi (x : ∀ i, Reel C (Ω i) (α i)) : Reel C (∀ i, Ω i) (∀ i, α i) where
  shot s := ∑ i, Shot.pull (proj i) ((x i).shot s)
  port u i := (x i).port (u i)

lemma pi_shot (s) : (pi x).shot s = ∑ i, Shot.pull (proj i) ((x i).shot s) := rfl

@[simp] lemma pi_port (u i) : (pi x).port u i = (x i).port (u i) := rfl

lemma pi_empty [IsEmpty I] (e : (∀ i, α i) ≃ Unit) (E : (∀ i, Ω i) ≃ Unit) :
    (pi x).Iso (unit C) e E :=
  ⟨by simp [pi_shot], funext (fun _ => rfl)⟩

lemma pi_split [DecidableEq I] (i : I) :
    (pi x).Iso ((x i).prod (pi (fun j : {j // j ≠ i} => x j)))
      (Equiv.piSplitAt i α) (Equiv.piSplitAt i Ω) where
  shot s := by
    rw [pi_shot, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [prod_shot, Shot.prod, pi_shot, map_add, map_sum, Shot.pull_pull]
    rfl
  port := rfl

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma pi_fold {M : Type*} [AddCommMonoid M]
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], Reel C X A → M → Prop)
    (base : P (unit C) 0)
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {a b}, P u a → P v b → P (u.prod v) (a+b))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {e E a}, u.Iso v e E → P v a → P u a)
    (a : I → M) (hx : ∀ i, P (x i) (a i)) :
    P (pi x) (∑ i, a i) := by
  classical
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases isEmpty_or_nonempty I with hem|hne
    · let e (A : I → Type) : (∀ i, A i) ≃ Unit :=
        ⟨fun _ => (), fun _ i => isEmptyElim i, fun _ => funext (fun i => isEmptyElim i), fun _ => rfl⟩
      rw [Fintype.sum_empty]
      exact congr (pi_empty (e _) (e _)) base
    obtain ⟨i⟩ := hne
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact congr (pi_split i)
      (step (hx i) (ih _ (h ▸ Fintype.card_subtype_lt (not_not.mpr (rfl : i = i))) _ (fun j => hx j) rfl))

lemma pi_of
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], Reel C X A → Prop)
    (base : P (unit C))
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B}, P u → P v → P (u.prod v))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {e E}, u.Iso v e E → P v → P u)
    (hx : ∀ i, P (x i)) : P (pi x) :=
  pi_fold (fun u (_ : ℕ) => P u) base (fun h k => step h k)
    (fun i h => congr i h) (fun _ => 0) hx

lemma Pulse.pi (hx : ∀ i, (x i).Pulse) : (pi x).Pulse :=
  pi_of Pulse stock_unit.toPulse Pulse.prod Iso.pulse hx

lemma Roll.pi (hx : ∀ i, (x i).Roll) : (pi x).Roll :=
  pi_of Roll stock_unit.roll Roll.prod Iso.roll hx

lemma Ported.pi (hx : ∀ i, (x i).Ported) : (pi x).Ported :=
  pi_of (fun x => x.Ported) stock_unit.ported (fun h k => h.prod k)
    (fun i h => i.ported h) hx

lemma unit_bill (v : Flavor K) : (0 : Shot C Unit).bill v = 0 := by
  have a := Shot.prod_bill (x := (0 : Shot C Unit)) (y := (0 : Shot C Unit)) v valid_zero valid_zero
  have b := Shot.pull_bill (x := (0 : Shot C Unit)) v valid_zero (Equiv.prodPUnit Unit)
  simp only [Shot.prod,map_zero,add_zero] at a b
  rw [b] at a
  exact add_left_cancel (a.symm.trans (add_zero _).symm)

lemma unit_price (v : Flavor K) : (unit C).price v 0 = 0 := by
  refine tendsto_nhds_unique (stock_unit.roll.tendsto_base v) ?_
  simp [unit_bill]

lemma pi_bill (s) (v : Flavor K) (hx : ∀ i, ((x i).shot s).cfg.Valid) :
    ((pi x).shot s).bill v = ∑ i, ((x i).shot s).bill v := by
  refine (pi_fold (x := x)
    (fun u a => (u.shot s).cfg.Valid ∧ (u.shot s).bill v = a)
    ⟨valid_zero, unit_bill v⟩ ?_ ?_ _ (fun i => ⟨hx i, rfl⟩)).2
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h k
    exact ⟨h.1.prod k.1, (Shot.prod_bill v h.1 k.1).trans (congrArg₂ _ h.2 k.2)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ E _ i h
    rw [i.shot]
    exact ⟨h.1.pull E.injective, (Shot.pull_bill v h.1 E).trans h.2⟩

end Reel

namespace Shot

variable {X : Type} {w : I → Shot C X} {s : Finset I}

omit [Fintype I] in
lemma cfg_sum : (∑ i ∈ s, w i).cfg = ∑ i ∈ s, (w i).cfg :=
  map_sum (⟨⟨cfg, rfl⟩, fun _ _ => rfl⟩ : Shot C X →+ Config O S K X) _ _

omit [Fintype I] in
lemma q_sum : (∑ i ∈ s, w i).q = ∑ i ∈ s, (w i).q :=
  map_sum (⟨⟨q, rfl⟩, fun _ _ => rfl⟩ : Shot C X →+ ℝ) _ _

omit [Fintype I] in
lemma Adv.sum {x y z : I → Shot C X} (h : ∀ i ∈ s, Adv (x i) (y i) (z i)) :
    Adv (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Adv.zero (C := C) (Ω := X))
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Shot

namespace Reel

lemma pi_cfg (s) : ((pi x).shot s).cfg = ∑ i, pull (proj i) ((x i).shot s).cfg :=
  Shot.cfg_sum

lemma pi_q (s) : ((pi x).shot s).q = ∑ i, ((x i).shot s).q :=
  Shot.q_sum

lemma pi_trial (T : ∀ i, Config O S K (α i)) (s) :
    (pi x).trial (∑ i, pull (proj i) (T i)) s =
      ∑ i, Shot.pull (proj i) ((x i).trial (T i) s) := by
  ext1
  · simp only [trial_cfg, pi_cfg, map_sum, Shot.cfg_sum, Shot.cfg_pull, map_add, pull_pull,
      Finset.sum_add_distrib]
    rfl
  · rw [trial_q, pi_q, Shot.q_sum]
    rfl

lemma pi_port_congr (h : ∀ i, (x i).port = (y i).port) : (pi x).port = (pi y).port :=
  funext fun _ => funext fun i => congrFun (h i) _

lemma Joined.pi (h : ∀ i, Joined (x i) (y i) (z i)) : Joined (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  adv hs ht := Shot.Adv.sum (fun i _ => ((h i).adv hs ht).pull _)

lemma Scaled.pi {r} (h : ∀ i, Scaled (x i) (y i) r) : Scaled (pi x) (pi y) r where
  port := pi_port_congr (fun i => (h i).port)
  eq hs := by
    rw [pi_shot, pi_shot, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq hs, Shot.pull_scale]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Reaches.pi (h : ∀ i, (x i).Reaches (y i)) : (pi x).Reaches (pi y) := by
  choose d pulse port join using h
  exact ⟨_, Pulse.pi pulse, Ported.pi port, Joined.pi join⟩

lemma price_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) {T : ∀ i, Config O S K (α i)}
    (hT : ∀ i, (T i).Good) :
    (pi x).price v (∑ i, pull (proj i) (T i)) = ∑ i, (x i).price v (T i) := by
  refine tendsto_nhds_unique ((Roll.pi hx).tendsto v (by simp [hT])) ?_
  refine (tendsto_finsetSum _ (fun i _ => (hx i).tendsto v (hT i))).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [pi_trial]
  exact (pi_bill (x := fun i => ⟨(x i).trial (T i), (x i).port⟩) s v
    (fun i => (hx i).trial_valid (hT i) hs)).symm

lemma base_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) :
    (pi x).price v 0 = ∑ i, (x i).price v 0 := by
  simpa using price_pi hx v (fun _ => good_zero)

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r : ℝ}

lemma Rail.suffix (h : Rail x M r) {T : Config O S K α} (hT : T.Good) :
    Rail (x.attach T)
      (fun a => (M a).install (fun t => Shot.scale t (x.tariff T))) r where
  zero := by rw [h.zero]; rfl
  onto := h.onto
  pulse a := (h.roll a).install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht =>
      (h.price a _ (hT.scale ht)).trans (h.stock.scale hT ht))
  ported a := (h.ported a).install _
  joined a b := (h.joined a b).install fun _ _ hs ht => Shot.Adv.along _ hs ht
  scaled hp a := (h.scaled hp a).install fun _ ht => (Shot.scale_scale hp ht).symm
  q a s := by
    rw [install_shot,attach_shot,Shot.q_add,Shot.q_add,Shot.q_pull,Shot.q_pull,h.q,add_right_comm]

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
def residual (x : Reel C Ω α) (f : α → β) :=
  x.attach (send 1 f)

lemma Stock.residual (hx : x.Stock) (f : α → β) :
    (x.residual f).Stock :=
  hx.attach good_send

@[simp] lemma residual_port {f : α → β} :
    (x.residual f).port = x.port := rfl

lemma residual_cfg (f : α → β) {s : Clock} (hs : 0 ≤ s.now) :
    ((x.residual f).shot s).cfg =
      (x.shot s.rest).cfg + send s.now (f ∘ x.port) := by
  rw [residual,attach_cfg,scale_send hs,mul_one,pull_send]

section Line

private def script (x : Reel C Ω α) (f : α → β) (b t : ℝ) : Shot C α :=
  ⟨shift b (scale t (send 1 f)), (t+b)*x.H f⟩

variable (f : α → β)

private lemma script_cfg (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (script x f b t).cfg = send (t+b) f := by
  rw [script]
  dsimp
  rw [scale_send ht,mul_one,shift_send]

private lemma script_zero (t : ℝ) :
    script x f 0 t = Shot.scale t (x.tariff (send 1 f)) := by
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
      exact good_send
    · filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(k*a))] with t ht ht'
      rw [script_cfg _ _ ht,h.price _ _ good_send]
      exact h.stock.send_price _ (neg_le_iff_add_nonneg.mp ht')
  · intro a b
    rw [mul_add]
    refine (h.joined a b).install fun s t hs ht => ?_
    exact ⟨(Push.along _ hs ht).shift _ _, by simp only [script]; ring⟩
  · intro p hp a
    refine (h.scaled hp a).install fun t ht => ?_
    ext1
    · simp only [script,Shot.cfg_scale]
      rw [mul_left_comm k p,scale_shift,scale_scale hp ht]
    · simp only [script,Shot.q_scale]; ring
  · intro a s
    simp only [install_shot,script,Shot.q_add,Shot.q_pull,h.q,residual,attach_q,H]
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
    rw [install_shot,Shot.cfg_add,Shot.cfg_pull,residual_port,
      residual,attach_cfg,h.port,map_add,add_right_comm _ _ (send _ _)]
    rw [← pull_shift, neg_one_mul]
    exact hs.add_right _
  exact ⟨m.ready b,m.entropy⟩

end Line

/-- Extend by a suffix at the old port, then fly to the far end of the
edge (rebasing the coordinate system). -/
def flight (x : Reel C Ω α) (f : α → β) (T : Config O S K α) :=
  ((x.residual f).attach T).rebase f (fun s => -s.rest.now)

variable {T : Config O S K α} {f : α → β}

@[simp] lemma flight_port : (x.flight f T).port = f ∘ x.port := rfl

lemma flight_shot (s : Clock) :
    (x.flight f T).shot s =
      Shot.shift (-s.rest.now) (((x.residual f).attach T).shot s) := rfl

lemma flight_cfg {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((x.flight f T).shot s).cfg =
      shift (-s.rest.now)
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + send 0 (f ∘ x.port) := by
  rw [flight_shot,Shot.cfg_shift,attach_cfg,residual_cfg f hs,residual_port,
    add_right_comm,map_add,shift_send,add_neg_cancel]

lemma Stock.flight_behind (hx : x.Stock) (f : α → β) (T : Config O S K α) :
    (x.flight f T).Behind := by
  apply behind_of_full
  intro a
  filter_upwards [rest_tendsto.eventually (eventually_ge (cons (-a) 0))] with s hs
  rw [Clock.le_iff,now_cons,rest_cons] at hs
  refine ⟨-s.rest.now,by linarith only [hs.1],?_⟩
  rw [flight_port,flight_shot,Shot.cfg_shift,attach_cfg,Reel.residual,attach_cfg]
  have k := (hx.ported hs.2).comp f
  rw [show S.core (-s.rest.now) = Scene.shift (-s.rest.now) 0 by
    rw [← Scene.core_zero,Scene.shift_core,zero_add]]
  exact k.add.add.shift _

section

private def extending (x : Reel C Ω α) (f : α → β) (T : Config O S K α)
    (a : ℝ) : Reel C Ω α :=
  (x.install (script x f a)).install
    (fun t => Shot.scale t ((x.residual f).tariff T))

private def rear (a : ℝ) (s : Clock) := -(s.rest.now+a)

private def soaring (x : Reel C Ω α) (f : α → β) (T : Config O S K α)
    (a : ℝ) : Reel C Ω β :=
  (extending x f T a).rebase f (rear a)

private lemma soaring_cfg (a : ℝ) {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((soaring x f T a).shot s).cfg =
      shift (-(s.rest.now+a))
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + send 0 (f ∘ x.port) := by
  simp only [soaring,rear,extending,rebase_shot,install_shot,install_port,
    Shot.cfg_shift,Shot.cfg_add,Shot.cfg_pull,Shot.cfg_scale,tariff]
  rw [script_cfg _ _ hs, pull_send, add_right_comm, map_add, shift_send, add_neg_cancel]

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
    shift_shift, ← neg_add, shift_send, zero_add,
    add_right_comm _ (send (-a) _) (send 0 _)]
  apply RD.cert
  apply RD.between (a := -(s.rest.now+a)) (b := 0)
  · rw [show S.core (-(s.rest.now+a)) = Scene.shift (-(s.rest.now+a)) 0 by
      rw [← Scene.core_zero,Scene.shift_core,zero_add]]
    exact ((RD.holds ((hx.ported hs.2).comp f)).add.shift _).add
  · exact RD.record_self.add_left
  · exact neg_le_neg (le_add_of_nonneg_left hs.1)
  · exact neg_nonpos.mpr ha

end

lemma Stock.flight_base (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good)
    (v : Flavor K) :
    (x.flight f T).price v 0 = ((x.residual f).attach T).price v 0 := by
  unfold flight
  apply ((hx.residual f).attach hT).roll.rebase_base
  exact (hx.flight_result hf hT).1.roll

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

lemma cons_nonneg {r : ℝ} {s : Clock} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ cons r s :=
  (parts_nonneg _).mpr ⟨hr,hs⟩

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α}
variable {T U : Config O S K α} {f : α → β}

lemma attach_scripted (x : Reel C Ω α) (hT : T.Good) :
    Scripted x (x.attach T) id := by
  let m (r : ℝ) : Script O S K α := ⟨scale r T, r * x.price .cold T, 0⟩
  have p (r s) : Play x (x.attach T) (m r) s (cons r s) := ⟨by simp [m], rfl⟩
  have o (r) (hr : 0 ≤ r) : OpenScript x (x.attach T) (m r) :=
    ⟨hT.scale hr, le_rfl, fun hs => ⟨_, cons_nonneg hr hs, p r _⟩⟩
  refine ⟨rfl, ?_, T, by simpa [m] using o 0 le_rfl⟩
  intro t ht
  obtain ⟨h,g⟩ := (parts_nonneg t).mp ht
  exact ⟨_,o _ h,_,g,by simpa using p t.now t.rest⟩

lemma Stock.attach_ext (hx : x.Stock) (hT : T.Good) :
    Extension x (x.attach T) id :=
  (attach_scripted x hT).extension hx (hx.attach hT)

lemma Stock.residual_ext (hx : x.Stock) (f : α → β) :
    Extension x (x.residual f) id :=
  hx.attach_ext good_send

def itinerary (x : Reel C Ω α) (f : α → β) (T : Config O S K α) (a b : ℝ) :
    Script O S K α where
  A := scale a (send 1 f) + scale b T
  fee := a * x.H f + b * (x.residual f).price .cold T
  depth := a

lemma flight_play (x : Reel C Ω α) (f : α → β) (T : Config O S K α) (a b : ℝ) (s : Clock) :
    Play x (x.flight f T) (x.itinerary f T a b) s (cons b (cons a s)) where
  cfg := by
    rw [flight_shot, Shot.cfg_shift, shift_shift]
    simp [itinerary, residual, add_assoc]
  q := by simp [flight_shot, itinerary, residual, add_assoc, H]

lemma itinerary_open (x : Reel C Ω α) (f : α → β) (hT : T.Good)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpenScript x (x.flight f T) (x.itinerary f T a b) where
  pos := ha
  good := (good_send.scale ha).add (hT.scale hb)
  play hs := ⟨_,cons_nonneg hb (cons_nonneg ha hs), flight_play ..⟩

lemma flight_scripted (x : Reel C Ω α) (f : α → β) (hT : T.Good) :
    Scripted x (x.flight f T) f where
  port := rfl
  zero := ⟨send 1 f + T, by simpa [itinerary] using x.itinerary_open f hT le_rfl le_rfl⟩
  cover {t} ht := by
    obtain ⟨hb,h⟩ := (parts_nonneg _).mp ht
    obtain ⟨ha,hs⟩ := (parts_nonneg _).mp h
    exact ⟨_,x.itinerary_open f hT ha hb,_,hs,
      by simpa using x.flight_play f T t.rest.now t.now t.rest.rest⟩

lemma Stock.flight (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).Ready := (hx.flight_result hf hT).1

lemma Stock.flight_ext (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    Extension x (x.flight f T) f :=
  (flight_scripted x f hT).extension hx (hx.flight hf hT).toStock

lemma Stock.flight_pot (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).pot 0 ≤ (x.residual f).pot T := by
  apply (hx.flight hf hT).roll.pot_mono good_zero
  intro v
  rw [(hx.flight hf hT).roll.cold_zero, sub_zero, hx.flight_base hf hT v]
  exact (hx.residual f).attach_base v hT

lemma Roll.record_free (hx : x.Roll) (v : Flavor K) (hT : T.Good)
    {p : S.Site} (h : ∀ᶠ s in horizon, RD (x.trial T s).cfg p (f ∘ x.port)) :
    x.price v (T + record p f) = x.price v T := by
  apply hx.eq_raw v (hT.add good_record) hT
  filter_upwards [Clock.eventually_ge 0, h] with s hs hd
  have m : Match (x.trial T s).cfg (x.trial (T + record p f) s).cfg := by
    rw [trial_cfg, trial_cfg, map_add, pull_record, ← add_assoc]
    exact hd.cert
  exact m.symm.cost C v (hx.trial_valid (hT.add good_record) hs) (hx.trial_valid hT hs)

lemma Stock.send_zero (hx : x.Stock) (v : Flavor K) (hT : T.Good) (f : α → β) :
    x.price v (send 0 f + T) = x.price v T := by
  rw [add_comm]
  apply hx.roll.record_free v hT
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [Scene.core_zero]
  exact RD.holds ((hx.ported hs).comp f).add

lemma Stock.residual_bound (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    (x.residual f).price v T ≤ x.price v (send d f + T) - d * x.H f := by
  have h := hx.attach_upper v (good_send (d := 1) (f := f)) hT hd
  rw [scale_send hd, mul_one] at h
  exact h

lemma Stock.residual_price (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good) :
    (x.residual f).price v T ≤ x.price v T := by
  have h := hx.residual_bound v f hT le_rfl
  rw [hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.residual_pot (hx : x.Stock) (f : α → β) :
    (x.residual f).pot 0 ≤ x.pot 0 := by
  apply (hx.residual f).roll.pot_mono good_zero
  intro v
  rw [(hx.residual f).roll.cold_zero, hx.roll.cold_zero, sub_zero, sub_zero]
  exact hx.residual_price v f good_zero

lemma Stock.residual_trivial (hx : x.Stock) (f : α → β) :
    (x.residual f).H f = 0 := by
  refine le_antisymm ?_ ((hx.residual f).roll.H_nonneg _)
  apply (hx.residual_bound .cold f good_send (d := 1) zero_le_one).trans
  rw [one_mul, H, hx.roll.price_match .cold (good_send.add good_send) good_send
    RD.record_self.cert.symm, sub_self]

lemma Ready.residual (hx : x.Ready) (f : α → β) : (x.residual f).Ready :=
  (hx.residual_result f).1

lemma Stock.short_pot (hx : x.Stock) (hf : Function.Surjective f) :
    (x.flight f 0).pot 0 ≤ x.pot 0 :=
  (hx.flight_pot hf good_zero).trans (hx.residual_pot f)

lemma Ready.short_ht (hx : x.Ready) (hf : Function.Surjective f) :
    (hx.flight hf good_zero).ht ≤ hx.ht :=
  sub_le_sub (hx.short_pot hf) ((hx.flight_ext hf good_zero).cap hx _)

/-- Promotion. -/
def promote (x : Reel C Ω α) := x.flight id 0

@[simp] lemma promote_port : x.promote.port = x.port := rfl

lemma Stock.promote (hx : x.Stock) : x.promote.Ready :=
  hx.flight Function.surjective_id good_zero

lemma Stock.promote_e (hx : x.Stock) : x.promote.e = x.e :=
  (hx.flight_result Function.surjective_id good_zero).2

lemma Stock.promote_ext (hx : x.Stock) : x.Extension x.promote id :=
  hx.flight_ext Function.surjective_id good_zero

lemma Stock.promote_bound (hx : x.Stock) (v : Flavor K) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    x.promote.price v T ≤ x.price v (send d id + shift d T) - d * x.e := by
  have h := (itinerary_open x id good_zero hd le_rfl).price (f := id) rfl hx.roll
    (hx.flight Function.surjective_id good_zero).roll v hT
  simp only [itinerary, scale_send hd, mul_one, map_zero, add_zero, pull_id, zero_mul] at h
  exact h

lemma Stock.promote_price (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    x.promote.price v T ≤ x.price v T := by
  have h := hx.promote_bound v hT le_rfl
  rw [shift_zero, hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.promote_pot (hx : x.Stock) : x.promote.pot 0 ≤ x.pot 0 :=
  hx.short_pot Function.surjective_id

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}


namespace Reel

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, Reel C (Ω i) (α i)}

lemma placeAt_pi (d : ℝ) : (pi x).placeAt d = pi (fun i => (x i).placeAt d) := by
  ext1
  · funext s; simp only [placeAt_shot, pi_shot, map_sum, Shot.pull_shift]
  · rfl

lemma Chase.pi {T : ∀ i, Config O S K (α i)} {d : I → ℝ}
    (h : ∀ i, Chase (x i) (y i) (T i) (d i)) :
    Chase (pi x) (pi y) (∑ i, pull (proj i) (T i)) (∑ i, d i) where
  port := pi_port_congr (fun i => (h i).port)
  recover := by
    filter_upwards [eventually_all.mpr (fun i => (h i).recover)] with s hs
    rw [pi_cfg, pi_trial, Shot.cfg_sum]
    exact Match.sum (fun i _ => (hs i).pull _)
  fee := by
    filter_upwards [eventually_all.mpr (fun i => (h i).fee)] with s hs
    simp only [pi_q, hs, Finset.sum_add_distrib]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Behind.pi (h : ∀ i, (x i).Behind) : (pi x).Behind :=
  pi_of (fun x => x.Behind) behind_unit (fun h k => h.prod k)
    (fun i h => i.behind h) h

lemma Ready.pi (h : ∀ i, (x i).Ready) : (pi x).Ready :=
  pi_of Ready ready_unit Ready.prod Iso.ready h

lemma price_tuple (h : ∀ i, (x i).Roll) (v : Flavor K) {B : I → Type}
    (f : ∀ i, α i → B i) (p : S.Site) :
    (pi x).price v (record p (fun a i => f i (a i))) =
      ∑ i, (x i).price v (record p (f i)) := by
  rw [← price_pi h v (fun _ => good_record)]
  simp only [pull_record]
  exact (Roll.pi h).price_match v good_record (by simp) (Match.tuple p _).symm

lemma H_tuple (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    (pi x).H (fun a i => f i (a i)) = ∑ i, (x i).H (f i) :=
  price_tuple h .cold f _

lemma cls_pi (h : ∀ i, (x i).Ready) :
    (Ready.pi h).cls = ∑ i, (h i).cls := by
  obtain ⟨_,q⟩ := pi_fold (fun x a => ∃ hx : x.Ready, hx.cls = a)
    ⟨ready_unit, Ready.unit_cls⟩
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨_,u.prod_cls v⟩)
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,rfl⟩
      exact ⟨i.ready u, Ready.iso_cls _ _ i⟩)
    (fun i => (h i).cls) (fun i => ⟨h i,rfl⟩)
  exact q

lemma pot_unit : (unit C).pot 0 = 0 := by
  unfold pot
  simp [flux, profile, unit_price]

lemma ht_unit : (ready_unit (C := C)).ht = 0 := by
  refine le_antisymm ?_ ready_unit.ht_nonneg
  unfold Ready.ht; rw [pot_unit]
  exact sub_nonpos.mpr ready_unit.cap_nonneg

lemma ht_pi (h : ∀ i, (x i).Ready) :
    (Ready.pi h).ht ≤ ∑ i, (h i).ht := by
  obtain ⟨_,q⟩ := pi_fold (fun x a => ∃ hx : x.Ready, hx.ht ≤ a)
    ⟨ready_unit, ht_unit.le⟩
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,a⟩ ⟨v,b⟩
      exact ⟨_,(u.ht_prod v).trans (add_le_add a b)⟩)
    (by
      rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,a⟩
      exact ⟨i.ready u,(Ready.ht_iso _ _ i).le.trans a⟩)
    (fun i => (h i).ht) (fun i => ⟨h i,le_rfl⟩)
  exact q

lemma residual_q {X A B : Type} [Finite X] [Nonempty X]
    (x : Reel C X A) (f : A → B) (s : Clock) :
    ((x.residual f).shot s).q = (x.shot s.rest).q + s.now * x.H f := rfl

lemma chase_residual_pi (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    Chase (pi (fun i => (x i).residual (f i)))
      ((pi x).residual (fun a i => f i (a i))) 0 0 where
  port := rfl
  recover := by
    filter_upwards [Clock.eventually_ge 0] with s hs
    have ht := ((parts_nonneg _).mp hs).1
    simp only [trial_zero, residual_cfg _ ht, pi_cfg, map_add, Finset.sum_add_distrib, pull_send]
    exact ((Match.tuple _ _).add_left _).symm
  fee := by
    filter_upwards with s
    simp only [residual_q, H_tuple h f, pi_q, add_zero, Finset.mul_sum, Finset.sum_add_distrib]

end Reel


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
