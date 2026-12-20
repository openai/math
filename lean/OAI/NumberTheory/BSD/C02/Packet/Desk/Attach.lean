module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Roll
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Push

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
variable {Ω Ω' α β : Type}

namespace Reel

/-- Install one more (slowest) scale. -/
def install (x : Reel C Ω α) (D : ℝ → Shot C α) : Reel C Ω α where
  shot s := x.shot s.rest + Shot.pull x.port (D s.now)
  port := x.port

variable {x y z : Reel C Ω α} {D : ℝ → Shot C α} {s : Clock}

@[simp] lemma install_shot :
    (x.install D).shot s = x.shot s.rest + Shot.pull x.port (D s.now) := rfl
@[simp] lemma install_port : (x.install D).port = x.port := rfl

lemma Ported.install (hx : x.Ported) (D : ℝ → Shot C α) : (x.install D).Ported :=
  fun s hs => (hx ((s.parts_nonneg).mp hs).2).add

lemma Joined.install (j : Joined x y z) {E F : ℝ → Shot C α}
    (h : ∀ a b, 0 ≤ a → 0 ≤ b → (D a).Adv (E b) (F (a+b))) :
    Joined (x.install D) (y.install E) (z.install F) := by
  refine ⟨j.left,j.right,?_⟩
  intro s t hs ht
  rw [parts_nonneg] at hs ht
  simp only [install_shot,now_add,rest_add,j.left,j.right]
  exact (j.adv hs.2 ht.2).add ((h _ _ hs.1 ht.1).pull _)

lemma Scaled.install {r : ℝ} (j : Scaled x y r) {E : ℝ → Shot C α}
    (h : ∀ a, 0 ≤ a → E (r*a) = Shot.scale r (D a)) :
    Scaled (x.install D) (y.install E) r := by
  refine ⟨j.port,?_⟩
  intro s hs
  rw [parts_nonneg] at hs
  rw [install_shot,install_shot,now_smul,rest_smul,j.port,j.eq hs.2,
    h _ hs.1, Shot.pull_scale,map_add]

variable [Finite Ω] [Nonempty Ω]

lemma install_bill (v : Flavor K) (T : Config O S K α) :
    ((x.install D).trial T s).bill v =
      (x.trial ((D s.now).cfg + T) s.rest).bill v - (D s.now).q := by
  simp [Shot.bill,add_assoc,sub_add_eq_sub_sub]

lemma Roll.install_pulse (hx : x.Roll)
    (hg : ∀ t, 0 ≤ t → (D t).cfg.Good)
    (hd : ∀ᶠ t in atTop, x.price .cold (D t).cfg = (D t).q) :
    (x.install D).Pulse where
  light := .step fun t => hx.light.map (fun u => u + Shot.pull x.port (D t))
  valid := by
    intro s hs
    rw [parts_nonneg] at hs
    exact (hx.valid hs.2).add ((good_pull _).mpr (hg _ hs.1))
  capture a := by
    refine tendsto_cons (g := fun _ => 0) ?_ tendsto_const_nhds
    apply Eventually.filter_mono slow_le
    have h := (tendsto_atTop_add_const_right atTop (-a.now) tendsto_id).eventually hd
    simp only [id_eq, ← sub_eq_add_neg] at h
    filter_upwards [h,eventually_ge_atTop a.now] with t ht tt
    have m := hx.tendsto_sub .cold (hg _ (sub_nonneg.mpr tt)) a.rest
    rw [ht] at m
    have n := m.sub_const (D (t-a.now)).q
    rw [sub_self] at n
    exact n.congr (fun s => by
      rw [← trial_zero (x := x.install D), install_bill, add_zero,
        now_sub,rest_sub,now_cons,rest_cons])

def tariff (x : Reel C Ω α) (T : Config O S K α) : Shot C α :=
  ⟨T,x.price .cold T⟩

/-- Attach a test and pay its asymptotic cold price. -/
def attach (x : Reel C Ω α) (T : Config O S K α) : Reel C Ω α :=
  x.install (fun t => Shot.scale t (x.tariff T))

variable {T U : Config O S K α}

lemma attach_shot :
    (x.attach T).shot s =
      x.shot s.rest + Shot.pull x.port (Shot.scale s.now (x.tariff T)) := rfl

@[simp] lemma attach_cfg :
    ((x.attach T).shot s).cfg =
      (x.shot s.rest).cfg + pull x.port (scale s.now T) := rfl

@[simp] lemma attach_q :
    ((x.attach T).shot s).q = (x.shot s.rest).q + s.now * x.price .cold T := rfl

@[simp] lemma attach_port : (x.attach T).port = x.port := rfl

lemma Stock.attach (hx : x.Stock) (hT : T.Good) : (x.attach T).Stock where
  toPulse := hx.roll.install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hx.scale hT ht)
  onto := hx.onto
  ported := hx.ported.install _
  joined := hx.joined.install fun _ _ ha hb => Shot.Adv.along _ ha hb
  hom := fun _ hr _ hs =>
    ((hx.hom.scaled hr).install (D := fun t => Shot.scale t (x.tariff T))
      (fun _ ht => (Shot.scale_scale hr ht).symm)).eq hs

lemma attach_bill (v : Flavor K) (T U : Config O S K α) (t : ℝ) (s : Clock) :
    ((x.attach T).trial U (cons t s)).bill v =
      (x.trial (scale t T + U) s).bill v - t * x.price .cold T :=
  install_bill ..

namespace Stock

lemma attach_upper (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {t : ℝ} (ht : 0 ≤ t) :
    (x.attach T).price v U ≤
      x.price v (Mill.Config.scale t T + U) - t * x.price .cold T := by
  apply ge_of_tendsto ((hx.roll.tendsto v ((hT.scale ht).add hU)).sub_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← attach_bill]
  exact (hx.attach hT).roll.price_le v hU ((parts_nonneg _).mpr ⟨ht,hs⟩)

lemma attach_tendsto (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    Tendsto (fun t => x.price v (Mill.Config.scale t T + U) - t * x.price .cold T)
      atTop (𝓝 ((x.attach T).price v U)) := by
  refine tendsto_order.mpr ⟨fun b hb => (eventually_ge_atTop 0).mono fun _ ht =>
    hb.trans_le (hx.attach_upper v hT hU ht), fun b hb => ?_⟩
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge 0).and
    (((hx.attach hT).roll.tendsto v hU).eventually (gt_mem_nhds hb))).exists
  rw [parts_nonneg] at hs
  rw [← cons_eta s,attach_bill] at hs'
  have g := (hT.scale hs.1).add hU
  have a := (sub_le_sub_right (hx.roll.price_le v g hs.2) _).trans_lt hs'
  filter_upwards [eventually_ge_atTop s.now] with t ht
  have hp := sub_nonneg.mpr ht
  have k := hx.price_push v g ((hT.scale hp).add (good_collapse U))
    ((Push.along T hs.1 hp).add (Push.stationary U))
  rw [add_sub_cancel, hx.roll.collapse hx.ported (hT.scale hp), hx.scale hT hp, sub_mul] at k
  linarith only [a,k]

lemma attach_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    (x.attach T).price v 0 ≤ x.price v T - x.price .cold T := by
  simpa using hx.attach_upper v hT good_zero zero_le_one

end Stock
end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

def rebase (x : Reel C Ω α) (f : α → β) (d : Clock → ℝ) : Reel C Ω β where
  shot s := Shot.shift (d s) (x.shot s)
  port := f ∘ x.port

variable {x y z : Reel C Ω α} {f : α → β} {d : Clock → ℝ} {s : Clock}

@[simp] lemma rebase_shot :
    (x.rebase f d).shot s = Shot.shift (d s) (x.shot s) := rfl
@[simp] lemma rebase_port : (x.rebase f d).port = f ∘ x.port := rfl

lemma Joined.rebase (j : Joined x y z) (f : α → β) {d e g : Clock → ℝ}
    (h : ∀ s t, g (s+t) = d s + e t) :
    Joined (x.rebase f d) (y.rebase f e) (z.rebase f g) :=
  ⟨by simp [j.left],by simp [j.right],fun hs ht => by
    simp only [rebase_shot,h]; exact (j.adv hs ht).shift ..⟩

lemma Scaled.rebase {r : ℝ} (j : Scaled x y r) (f : α → β) {d e : Clock → ℝ}
    (h : ∀ s, e (r • s) = r * d s) :
    Scaled (x.rebase f d) (y.rebase f e) r :=
  ⟨by simp [j.port],fun hs => by rw [rebase_shot,rebase_shot,h,j.eq hs,Shot.scale_shift]⟩

def placeAt (x : Reel C Ω α) (t : ℝ) : Reel C Ω α := x.rebase id (fun _ => t)

variable {a b : ℝ}

@[simp] lemma placeAt_shot : (x.placeAt a).shot s = Shot.shift a (x.shot s) := rfl
@[simp] lemma placeAt_port : (x.placeAt a).port = x.port := rfl

@[simp] lemma placeAt_zero : x.placeAt 0 = x :=
  Reel.ext (funext fun _ => Shot.shift_zero) rfl

lemma placeAt_placeAt : (x.placeAt a).placeAt b = x.placeAt (a+b) :=
  Reel.ext (funext fun _ => Shot.shift_shift) rfl

lemma placeAt_prod {y : Reel C Ω' β} :
    (x.prod y).placeAt a = (x.placeAt a).prod (y.placeAt a) :=
  Reel.ext (funext fun _ => Shot.shift_prod) rfl

lemma Joined.placeAt (j : Joined x y z) (a b : ℝ) :
    Joined (x.placeAt a) (y.placeAt b) (z.placeAt (a+b)) :=
  j.rebase id fun _ _ => rfl

lemma Scaled.placeAt {r : ℝ} (j : Scaled x y r) (a : ℝ) :
    Scaled (x.placeAt a) (y.placeAt (r*a)) r :=
  j.rebase id fun _ => rfl

lemma Iso.placeAt {y : Reel C Ω' β} {e E} (h : x.Iso y e E) (a : ℝ) :
    (x.placeAt a).Iso (y.placeAt a) e E :=
  ⟨fun _ => by rw [placeAt_shot,placeAt_shot,h.shot,Shot.pull_shift],h.port⟩

lemma placeAt_trial {T : Config O S K α} :
    (x.placeAt a).trial (shift a T) s = Shot.shift a (x.trial T s) := by
  ext1
  · simp [pull_shift]
  · rfl

variable [Finite Ω] [Nonempty Ω]

lemma Pulse.rebase (hx : x.Pulse) (f : α → β) (hd : Light d) :
    (x.rebase f d).Pulse where
  light := hd.combine hx.light (fun t u => Shot.shift t u)
  valid hs := (valid_shift _).mpr (hx.valid hs)
  capture a := by
    refine (hx.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (Shot.shift_bill _ (hx.valid (sub_nonneg.mpr hs)) _).symm

lemma Stock.rebase (hx : x.Stock) (hf : Function.Surjective f)
    (hd : Light d) (hp : (x.rebase f d).Ported)
    (ha : ∀ s t, d (s+t) = d s + d t)
    (hh : ∀ (r : ℝ) s, d (r • s) = r * d s) :
    (x.rebase f d).Stock :=
  ⟨hx.toPulse.rebase _ hd,hf.comp hx.onto,hp,hx.joined.rebase _ ha,
    fun r hr _ hs => ((hx.hom.scaled hr).rebase f (hh r)).eq hs⟩

lemma Roll.rebase_base (hx : x.Roll) (hy : (x.rebase f d).Roll) (v : Flavor K) :
    (x.rebase f d).price v 0 = x.price v 0 := by
  apply tendsto_nhds_unique (hy.tendsto_base v)
  refine (hx.tendsto_base v).congr' ?_
  exact (eventually_ge 0).mono fun _ hs => (Shot.shift_bill _ (hx.valid hs) _).symm

lemma Pulse.placeAt (hx : x.Pulse) (a : ℝ) : (x.placeAt a).Pulse :=
  hx.rebase _ (.const _)

lemma Reaches.placeAt (h : x.Reaches z) (a : ℝ) :
    (x.placeAt a).Reaches (z.placeAt a) := by
  obtain ⟨y,hp,ho,j⟩ := h
  exact ⟨y,hp,ho,by simpa using j.placeAt a 0⟩

lemma Roll.placeAt (hx : x.Roll) (a : ℝ) : (x.placeAt a).Roll :=
  ⟨hx.toPulse.placeAt _,hx.reaches.placeAt _⟩

lemma Roll.placeAt_price (hx : x.Roll) (a : ℝ) (v : Flavor K)
    {T : Config O S K α} (hT : T.Good) :
    (x.placeAt a).price v (shift a T) = x.price v T := by
  apply tendsto_nhds_unique ((hx.placeAt a).tendsto v ((good_shift _).mpr hT))
  refine (hx.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [placeAt_trial,Shot.shift_bill _ (hx.trial_valid hT hs)]

lemma Roll.placeAt_base (hx : x.Roll) (a : ℝ) (v : Flavor K) :
    (x.placeAt a).price v 0 = x.price v 0 := by
  simpa using hx.placeAt_price a v good_zero

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- This bit of the port can be recovered arbitrarily far behind. The
record may be different for each bit. -/
def Trail (x : Reel C Ω α) (f : α → Bool) :=
  ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a, (x.shot s).cfg.Holds (S.core d) (f ∘ x.port)

/-- The bits recovered behind separate the alphabet. -/
def Behind (x : Reel C Ω α) :=
  ∀ ⦃i j : α⦄, i ≠ j → ∃ f : α → Bool, x.Trail f ∧ f i ≠ f j

variable {x : Reel C Ω α} {y : Reel C Ω' β}

lemma Iso.trail {e E} (h : x.Iso y e E) {f : β → Bool} (hy : y.Trail f) :
    x.Trail (f ∘ e) := by
  intro a
  filter_upwards [hy a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  refine ⟨d,hd,?_⟩
  rw [h.shot,Function.comp_assoc,h.port]
  exact u.pull E

lemma Iso.behind {e E} (h : x.Iso y e E) (hy : y.Behind) : x.Behind := by
  intro i j hij
  obtain ⟨f,t,n⟩ := hy (e.injective.ne hij)
  exact ⟨_,h.trail t,n⟩

lemma Trail.prod_fst {f} (t : x.Trail f) :
    (x.prod y).Trail (f ∘ Prod.fst) := by
  intro a
  filter_upwards [t a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,(u.pull Prod.fst).add⟩

lemma Trail.prod_snd {f} (t : y.Trail f) :
    (x.prod y).Trail (f ∘ Prod.snd) :=
  (prod_comm_iso ..).trail t.prod_fst

lemma Behind.prod (hx : x.Behind) (hy : y.Behind) :
    (x.prod y).Behind := by
  intro i j hij
  by_cases h : i.1 = j.1
  · obtain ⟨_,t,n⟩ := hy (show i.2 ≠ j.2 from fun e => hij (Prod.ext h e))
    exact ⟨_,t.prod_snd,n⟩
  · obtain ⟨_,t,n⟩ := hx h
    exact ⟨_,t.prod_fst,n⟩

lemma behind_unit : (unit C).Behind :=
  fun _ _ h => (h (Subsingleton.elim ..)).elim

lemma Trail.install {f} (t : x.Trail f) (D : ℝ → Shot C α) :
    (x.install D).Trail f := by
  intro a
  filter_upwards [rest_tendsto.eventually (t a)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.add⟩

lemma Behind.install (h : x.Behind) (D : ℝ → Shot C α) :
    (x.install D).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.install D,n⟩

lemma Trail.placeAt {f} (t : x.Trail f) (b : ℝ) : (x.placeAt b).Trail f := by
  intro a
  filter_upwards [t (a-b)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d+b,le_sub_iff_add_le.mp hd,u.shift b⟩

lemma Behind.placeAt (h : x.Behind) (b : ℝ) : (x.placeAt b).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.placeAt b,n⟩

lemma behind_of_full
    (h : ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a,
      (x.shot s).cfg.Holds (S.core d) x.port) :
    x.Behind := by
  classical
  intro i j hij
  refine ⟨fun u => decide (u = j),fun a => ?_,by simp [hij]⟩
  filter_upwards [h a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.comp _⟩

lemma Trail.recover {f} (t : x.Trail f) (hp : x.Ported) {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core a) (f ∘ x.port) := by
  filter_upwards [t a,eventually_ge 0] with s hs s0
  obtain ⟨_,hl,u⟩ := hs
  exact (RD.holds u).between (RD.holds ((hp s0).comp f)) hl ha

lemma Behind.recover [Finite Ω] (h : x.Behind) (hp : x.Ported)
    {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core a) x.port := by
  have g : ∀ᶠ s in horizon, ∀ i j, x.port i ≠ x.port j →
      ∃ (B : Type) (f : Ω → B), RD (x.shot s).cfg (S.core a) f ∧ f i ≠ f j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : x.port i = x.port j
    · exact Eventually.of_forall fun _ k => (k e).elim
    obtain ⟨_,t,n⟩ := h e
    exact (t.recover hp ha).mono fun _ r _ => ⟨_,_,r,n⟩
  exact g.mono fun _ => RD.separated

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

abbrev send (d : ℝ) (f : α → β) : Config O S K α := record (S.core d) f

omit [NumberField K] in
lemma good_send {d : ℝ} {f : α → β} : (send d f : Config O S K α).Good := good_record

omit [NumberField K] in
lemma pull_send (g : Ω → α) (d : ℝ) (f : α → β) :
    pull g (send d f : Config O S K α) = send d (f ∘ g) := pull_record _

omit [NumberField K] in
lemma pull_full (g : Ω → α) (d : ℝ) :
    pull g (send d id : Config O S K α) = send d g := pull_send g d id

omit [NumberField K] in
lemma shift_send (t d : ℝ) (f : α → β) :
    shift t (send d f : Config O S K α) = send (d+t) f := shift_record _

omit [NumberField K] in
lemma scale_send {t : ℝ} (ht : 0 ≤ t) (d : ℝ) (f : α → β) :
    scale t (send d f : Config O S K α) = send (t*d) f := by
  rw [send,scale_record,Scene.smul_core ht]

-- A tuple read is equivalent to reading components.
omit [NumberField K] in
lemma match_pair (d : ℝ) (f : Ω → α) (g : Ω → β) :
    Match (send d f + send d g : Config O S K Ω) (send d (fun i => (f i,g i))) := by
  have u : RD (send d (fun i => (f i,g i)) : Config O S K Ω) (S.core d)
      (fun i => (f i,g i)) := .record_self
  have h : RD _ _ f := u.comp Prod.fst
  have k : RD _ _ g := u.comp Prod.snd
  refine ((RD.record_self.add.pair RD.record_self.add_left).cert).trans ?_
  rw [add_comm (_+_) _, ← add_assoc]
  exact (h.cert_two k).symm

omit [NumberField K] in
lemma match_prod {A B : Type} (d : ℝ) (f : α → A) (g : β → B) :
    Match ((send d f : Config O S K α).prod (send d g)) (send d (Prod.map f g)) := by
  rw [Mill.Config.prod,pull_send,pull_send]
  exact match_pair ..

namespace Reel

/-- The second reel is up to recovery the first reel with a test
(and fee adjusted by a scalar). -/
structure Chase (x y : Reel C Ω α) (T : Config O S K α) (d : ℝ) : Prop where
  port : y.port = x.port
  recover : ∀ᶠ s in horizon, Match (y.shot s).cfg (x.trial T s).cfg
  fee : ∀ᶠ s in horizon, (y.shot s).q = (x.shot s).q + d

variable {x y : Reel C Ω α} {T : Config O S K α} {d : ℝ}

lemma Chase.refl (x : Reel C Ω α) : Chase x x 0 0 :=
  ⟨rfl, Eventually.of_forall fun _ => by rw [trial_zero]; exact .refl _,
    Eventually.of_forall fun _ => (add_zero _).symm⟩

lemma Chase.change (h : Chase x y T d) {U : Config O S K α} (m : Match T U) :
    Chase x y U d :=
  ⟨h.port,h.recover.mono (fun _ n => n.trans ((m.pull _).add_left _)),h.fee⟩

lemma Chase.recover_trial (h : Chase x y T d) (U : Config O S K α) :
    ∀ᶠ s in horizon, Match (y.trial U s).cfg (x.trial (T+U) s).cfg :=
  h.recover.mono fun _ n => by
    rw [trial_cfg,trial_cfg,h.port,map_add,← add_assoc]
    exact n.add_right _

lemma Chase.placeAt (h : Chase x y T d) (t : ℝ) :
    Chase (x.placeAt t) (y.placeAt t) (shift t T) d := by
  refine ⟨h.port,?_,h.fee⟩
  filter_upwards [h.recover] with s n
  rw [placeAt_trial]
  exact n.shift t

lemma Chase.prod (h : Chase x y T d) {u v : Reel C Ω' β} {U d'} (k : Chase u v U d') :
    Chase (x.prod u) (y.prod v) (T.prod U) (d+d') := by
  refine ⟨congrArg₂ Prod.map h.port k.port,?_,?_⟩
  · filter_upwards [h.recover,k.recover] with s a b
    rw [prod_trial]
    exact a.prod b
  · filter_upwards [h.fee,k.fee] with s a b
    simp only [prod_shot,Shot.q_prod,a,b]; abel

lemma Iso.chase {u v : Reel C Ω' β} {e E} (i : x.Iso u e E) (j : y.Iso v e E)
    {U : Config O S K β} (h : Chase u v U d) :
    Chase x y (pull e U) d := by
  refine ⟨j.port_eq i h.port,?_,?_⟩
  · filter_upwards [h.recover] with s m
    rw [j.shot,i.trial]
    exact m.pull E
  · filter_upwards [h.fee] with s m
    rw [i.shot,j.shot]
    exact m

variable [Finite Ω] [Nonempty Ω]

lemma Chase.price (h : Chase x y T d) (hx : x.Roll) (hy : y.Roll)
    (v : Flavor K) {U : Config O S K α} (hT : T.Good) (hU : U.Good) :
    x.price v (T+U) = y.price v U + d := by
  apply tendsto_nhds_unique (hx.tendsto v (hT.add hU))
  refine ((hy.tendsto v hU).add_const d).congr' ?_
  filter_upwards [h.recover_trial U,h.fee,eventually_ge 0] with s m f hs
  unfold Shot.bill
  rw [m.cost C v (hy.trial_valid hU hs) (hx.trial_valid (hT.add hU) hs),trial_q,trial_q,f]
  abel

lemma Roll.price_match (hx : x.Roll) (v : Flavor K) {U : Config O S K α}
    (hT : T.Good) (hU : U.Good) (m : Match T U) :
    x.price v T = x.price v U := by
  apply hx.eq_raw v hT hU
  filter_upwards [eventually_ge 0] with s hs
  exact ((m.pull x.port).add_left _).cost C v (hx.trial_valid hT hs) (hx.trial_valid hU hs)

/-- Cold unit transmission price. -/
def H (x : Reel C Ω α) (f : α → β) : ℝ :=
  x.price .cold (send 1 f)

abbrev e (x : Reel C Ω α) := x.H id

lemma Roll.H_nonneg (hx : x.Roll) (f : α → β) : 0 ≤ x.H f :=
  hx.nonneg good_send

lemma Stock.send_price (hx : x.Stock) (f : α → β) (hd : 0 ≤ d) :
    x.price .cold (send d f) = d * x.H f := by
  rw [H,← hx.scale good_send hd,scale_send hd,mul_one]

variable [Finite Ω'] [Nonempty Ω']

lemma Roll.H_prod (hx : x.Roll) {y : Reel C Ω' β} (hy : y.Roll)
    {A B : Type} (f : α → A) (g : β → B) :
    (x.prod y).H (Prod.map f g) = x.H f + y.H g := by
  rw [H,H,H,← hx.price_prod hy .cold good_send good_send]
  exact (hx.prod hy).price_match .cold good_send
    (by simp [Mill.Config.prod,send]) (match_prod ..).symm

lemma Roll.e_prod (hx : x.Roll) {y : Reel C Ω' β} (hy : y.Roll) :
    (x.prod y).e = x.e + y.e :=
  hx.H_prod hy id id

lemma Iso.H {y : Reel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll)
    {A : Type} (f : β → A) :
    x.H (f ∘ e) = y.H f := by
  rw [Reel.H,← pull_send]
  exact i.price hy .cold good_send

end Reel

omit [NumberField K] in
lemma send_inj {f : α → β} (hf : Function.Injective f) (d : ℝ) :
    send d f = (send d id : Config O S K α) :=
  record_congr _ fun _ _ => hf.eq_iff

lemma Reel.Iso.e [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : Reel C Ω α} {y : Reel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll) :
    x.e = y.e := by
  rw [Reel.e, Reel.H, ← send_inj e.injective]
  exact i.H hy id


end

section


open BSD.C02.Mill.Config

variable {S : Scene} {K X A I : Type} [Field K]

lemma Match.sum {x y : I → Config O S K X} {s : Finset I}
    (h : ∀ i ∈ s, Match (x i) (y i)) :
    Match (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Match.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {x : Config O S K X}

lemma Match.omit_sum {y : I → Config O S K X} {s : Finset I} (h : ∀ i ∈ s, Match x (x + y i)) :
    Match x (x + ∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact Match.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, ← add_assoc]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
      ((h i (by simp)).add_right _)

lemma Match.of_both {y : Config O S K X} (h : Match x (x + y)) (k : Match y (y + x)) :
    Match x y :=
  h.trans (add_comm y x ▸ k.symm)

lemma RD.of_sum {y : I → Config O S K X} {s : Finset I} {i : I} (hi : i ∈ s)
    {p : S.Site} {f : X → A} (h : RD (y i) p f) :
    RD (∑ j ∈ s, y j) p f := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  exact h.add

variable [Fintype I] {B : I → Type}

lemma Match.tuple (p : S.Site) (f : X → ∀ i, B i) :
    Match (∑ i, record p (fun a => f a i) : Config O S K X) (record p f) := by
  apply Match.of_both
  · apply RD.holds
    intro a b h
    funext i
    exact (holds_sum (Finset.mem_univ i) holds_record) h
  · exact Match.omit_sum (fun i _ => ((RD.record_self (f := f)).comp (fun g => g i)).cert)

lemma RD.tuple {p : S.Site} {f : X → ∀ i, B i} (h : ∀ i, RD x p (fun a => f a i)) :
    RD x p f :=
  (Match.omit_sum (fun i _ => (h i).cert)).trans ((Match.tuple p f).add_left x)


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
