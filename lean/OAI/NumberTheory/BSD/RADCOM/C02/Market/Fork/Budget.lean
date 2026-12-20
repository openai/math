module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Behind
public import OAI.NumberTheory.RankCircuits.DeskTheory.Budget

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Chase -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

abbrev sendX (d : ℝ) (f : α → β) : XCfg S K α := record (S.core d) f

omit [NumberField K] in
lemma good_sendX {d : ℝ} {f : α → β} : (sendX d f : XCfg S K α).Good := good_record

omit [NumberField K] in
lemma pull_sendX (g : Ω → α) (d : ℝ) (f : α → β) :
    pull g (sendX d f : XCfg S K α) = sendX d (f ∘ g) := pull_record _

omit [NumberField K] in
lemma pull_fullX (g : Ω → α) (d : ℝ) :
    pull g (sendX d id : XCfg S K α) = sendX d g := pull_sendX g d id

omit [NumberField K] in
lemma shift_sendX (t d : ℝ) (f : α → β) :
    shift t (sendX d f : XCfg S K α) = sendX (d+t) f := shift_record _

omit [NumberField K] in
lemma scale_sendX {t : ℝ} (ht : 0 ≤ t) (d : ℝ) (f : α → β) :
    scale t (sendX d f : XCfg S K α) = sendX (t*d) f := by
  rw [sendX,scale_record,Scene.smul_core ht]

-- A tuple read is equivalent to reading components.
omit [NumberField K] in
lemma match_pairX (d : ℝ) (f : Ω → α) (g : Ω → β) :
    XMatch (sendX d f + sendX d g : XCfg S K Ω) (sendX d (fun i => (f i,g i))) := by
  have u : XRD (sendX d (fun i => (f i,g i)) : XCfg S K Ω) (S.core d)
      (fun i => (f i,g i)) := .record_self
  have h : XRD _ _ f := u.comp Prod.fst
  have k : XRD _ _ g := u.comp Prod.snd
  refine ((XRD.record_self.add.pair XRD.record_self.add_left).cert).trans ?_
  rw [add_comm (_+_) _, ← add_assoc]
  exact (h.cert_two k).symm

omit [NumberField K] in
lemma match_prodX {A B : Type} (d : ℝ) (f : α → A) (g : β → B) :
    XMatch ((sendX d f : XCfg S K α).prod (sendX d g)) (sendX d (Prod.map f g)) := by
  rw [XCfg.prod,pull_sendX,pull_sendX]
  exact match_pairX ..

namespace XReel

/-- The second reel is up to recovery the first reel with a test
(and fee adjusted by a scalar). -/
structure Chase (x y : XReel C Ω α) (T : XCfg S K α) (d : ℝ) : Prop where
  port : y.port = x.port
  recover : ∀ᶠ s in horizon, XMatch (y.shot s).cfg (x.trial T s).cfg
  fee : ∀ᶠ s in horizon, (y.shot s).q = (x.shot s).q + d

variable {x y : XReel C Ω α} {T : XCfg S K α} {d : ℝ}

lemma Chase.refl (x : XReel C Ω α) : Chase x x 0 0 :=
  ⟨rfl, Eventually.of_forall fun _ => by rw [trial_zero]; exact .refl _,
    Eventually.of_forall fun _ => (add_zero _).symm⟩

lemma Chase.change (h : Chase x y T d) {U : XCfg S K α} (m : XMatch T U) :
    Chase x y U d :=
  ⟨h.port,h.recover.mono (fun _ n => n.trans ((m.pull _).add_left _)),h.fee⟩

lemma Chase.recover_trial (h : Chase x y T d) (U : XCfg S K α) :
    ∀ᶠ s in horizon, XMatch (y.trial U s).cfg (x.trial (T+U) s).cfg :=
  h.recover.mono fun _ n => by
    rw [trial_cfg,trial_cfg,h.port,map_add,← add_assoc]
    exact n.add_right _

lemma Chase.placeAt (h : Chase x y T d) (t : ℝ) :
    Chase (x.placeAt t) (y.placeAt t) (shift t T) d := by
  refine ⟨h.port,?_,h.fee⟩
  filter_upwards [h.recover] with s n
  rw [placeAt_trial]
  exact n.shift t

lemma Chase.prod (h : Chase x y T d) {u v : XReel C Ω' β} {U d'} (k : Chase u v U d') :
    Chase (x.prod u) (y.prod v) (T.prod U) (d+d') := by
  refine ⟨congrArg₂ Prod.map h.port k.port,?_,?_⟩
  · filter_upwards [h.recover,k.recover] with s a b
    rw [prod_trial]
    exact a.prod b
  · filter_upwards [h.fee,k.fee] with s a b
    simp only [prod_shot,XShot.q_prod,a,b]; abel

lemma Iso.chase {u v : XReel C Ω' β} {e E} (i : x.Iso u e E) (j : y.Iso v e E)
    {U : XCfg S K β} (h : Chase u v U d) :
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
    (v : Flavor K) {U : XCfg S K α} (hT : T.Good) (hU : U.Good) :
    x.price v (T+U) = y.price v U + d := by
  apply tendsto_nhds_unique (hx.tendsto v (hT.add hU))
  refine ((hy.tendsto v hU).add_const d).congr' ?_
  filter_upwards [h.recover_trial U,h.fee,eventually_ge 0] with s m f hs
  unfold XShot.bill
  rw [m.cost C v (hy.trial_valid hU hs) (hx.trial_valid (hT.add hU) hs),trial_q,trial_q,f]
  abel

lemma Roll.price_match (hx : x.Roll) (v : Flavor K) {U : XCfg S K α}
    (hT : T.Good) (hU : U.Good) (m : XMatch T U) :
    x.price v T = x.price v U := by
  apply hx.eq_raw v hT hU
  filter_upwards [eventually_ge 0] with s hs
  exact ((m.pull x.port).add_left _).cost C v (hx.trial_valid hT hs) (hx.trial_valid hU hs)

/-- Cold unit transmission price. -/
def H (x : XReel C Ω α) (f : α → β) : ℝ :=
  x.price .cold (sendX 1 f)

abbrev e (x : XReel C Ω α) := x.H id

lemma Roll.H_nonneg (hx : x.Roll) (f : α → β) : 0 ≤ x.H f :=
  hx.nonneg good_sendX

lemma Stock.send_price (hx : x.Stock) (f : α → β) (hd : 0 ≤ d) :
    x.price .cold (sendX d f) = d * x.H f := by
  rw [H,← hx.scale good_sendX hd,scale_sendX hd,mul_one]

variable [Finite Ω'] [Nonempty Ω']

lemma Roll.H_prod (hx : x.Roll) {y : XReel C Ω' β} (hy : y.Roll)
    {A B : Type} (f : α → A) (g : β → B) :
    (x.prod y).H (Prod.map f g) = x.H f + y.H g := by
  rw [H,H,H,← hx.price_prod hy .cold good_sendX good_sendX]
  exact (hx.prod hy).price_match .cold good_sendX
    (by simp [XCfg.prod,sendX]) (match_prodX ..).symm

lemma Roll.e_prod (hx : x.Roll) {y : XReel C Ω' β} (hy : y.Roll) :
    (x.prod y).e = x.e + y.e :=
  hx.H_prod hy id id

lemma Iso.H {y : XReel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll)
    {A : Type} (f : β → A) :
    x.H (f ∘ e) = y.H f := by
  rw [XReel.H,← pull_sendX]
  exact i.price hy .cold good_sendX

end XReel

omit [NumberField K] in
lemma send_injX {f : α → β} (hf : Function.Injective f) (d : ℝ) :
    sendX d f = (sendX d id : XCfg S K α) :=
  record_congr _ fun _ _ => hf.eq_iff

lemma XReel.Iso.e [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : XReel C Ω α} {y : XReel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll) :
    x.e = y.e := by
  rw [XReel.e, XReel.H, ← send_injX e.injective]
  exact i.H hy id

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Tuple -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg

variable {S : Scene} {K X A I : Type} [Field K]

lemma XMatch.sum {x y : I → XCfg S K X} {s : Finset I}
    (h : ∀ i ∈ s, XMatch (x i) (y i)) :
    XMatch (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact XMatch.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {x : XCfg S K X}

lemma XMatch.omit_sum {y : I → XCfg S K X} {s : Finset I} (h : ∀ i ∈ s, XMatch x (x + y i)) :
    XMatch x (x + ∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact XMatch.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, ← add_assoc]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
      ((h i (by simp)).add_right _)

lemma XMatch.of_both {y : XCfg S K X} (h : XMatch x (x + y)) (k : XMatch y (y + x)) :
    XMatch x y :=
  h.trans (add_comm y x ▸ k.symm)

lemma XRD.of_sum {y : I → XCfg S K X} {s : Finset I} {i : I} (hi : i ∈ s)
    {p : S.Site} {f : X → A} (h : XRD (y i) p f) :
    XRD (∑ j ∈ s, y j) p f := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  exact h.add

variable [Fintype I] {B : I → Type}

lemma XMatch.tuple (p : S.Site) (f : X → ∀ i, B i) :
    XMatch (∑ i, record p (fun a => f a i) : XCfg S K X) (record p f) := by
  apply XMatch.of_both
  · apply XRD.holds
    intro a b h
    funext i
    exact (holds_sum (Finset.mem_univ i) holds_record) h
  · exact XMatch.omit_sum (fun i _ => ((XRD.record_self (f := f)).comp (fun g => g i)).cert)

lemma XRD.tuple {p : S.Site} {f : X → ∀ i, B i} (h : ∀ i, XRD x p (fun a => f a i)) :
    XRD x p f :=
  (XMatch.omit_sum (fun i _ => (h i).cert)).trans ((XMatch.tuple p f).add_left x)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Ready -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

variable [Finite Ω] [Nonempty Ω]

/-- Line through a reel, forming a cone with the clock variables.
We record the slope of the charge along that line. -/
structure Rail (x : XReel C Ω α) (M : ℝ → XReel C Ω α) (r : ℝ) : Prop where
  zero : M 0 = x
  onto : Function.Surjective x.port
  pulse (a) : (M a).Pulse
  ported (a) : (M a).Ported
  joined (a b) : Joined (M a) (M b) (M (a+b))
  scaled {t : ℝ} (ht : 0 ≤ t) (a) : Scaled (M a) (M (t*a)) t
  q (a s) : ((M a).shot s).q = (x.shot s).q + a*r

/-- A line such that positive displacement implements a slide: move
the base configuration left, with an added read at zero. -/
structure Mobile (x : XReel C Ω α) (M : ℝ → XReel C Ω α) (r : ℝ) : Prop
    extends Rail x M r where
  slide {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ s in horizon, XMatch ((M a).shot s).cfg
      (shift (-a) (x.shot s).cfg + sendX 0 x.port)

/-- A stock ready for movement, with arbitrarily far behind trails.
These will be the desks. -/
structure Ready (x : XReel C Ω α) : Prop extends Stock x where
  behind : x.Behind
  mobile : ∃ M, Mobile x M x.e

variable {x : XReel C Ω α} {M : ℝ → XReel C Ω α} {r a : ℝ}

namespace Rail

variable (h : Rail x M r)
include h

lemma port (a) : (M a).port = x.port := by
  rw [← h.zero]
  exact (h.joined a 0).left.trans (h.joined a 0).right.symm

lemma stock : x.Stock where
  toPulse := h.zero ▸ h.pulse 0
  onto := h.onto
  ported := h.zero ▸ h.ported 0
  joined := by simpa [h.zero] using h.joined 0 0
  hom := by
    intro t ht s hs
    simpa [h.zero] using (h.scaled ht 0).eq hs

lemma reaches (a b) : (M a).Reaches (M b) :=
  ⟨_,h.pulse (b-a),h.ported _,by simpa using h.joined a (b-a)⟩

lemma roll (a) : (M a).Roll :=
  ⟨h.pulse a,h.reaches ..⟩

lemma out (a) : x.Reaches (M a) := h.zero ▸ h.reaches 0 a

lemma back (a) : (M a).Reaches x := h.zero ▸ h.reaches a 0

lemma price (a) (v : Flavor K) {T : XCfg S K α} (hT : T.Good) :
    (M a).price v T = x.price v T :=
  le_antisymm
    (h.stock.roll.reaches_le (h.roll a) (h.out a) v hT)
    ((h.roll a).reaches_le h.stock.roll (h.back a) v hT)

end Rail

namespace Mobile

variable (h : Mobile x M r)
include h

lemma chase (ha : 0 ≤ a) : Chase (x.placeAt (-a)) (M a) (sendX 0 id) (a*r) where
  port := h.port _
  recover := by simpa only [trial_cfg,placeAt_port,pull_fullX] using! h.slide ha
  fee := Eventually.of_forall (h.q _)

lemma chase_right (ha : 0 ≤ a) : Chase x ((M a).placeAt a) (sendX a id) (a*r) := by
  simpa only [placeAt_placeAt,neg_add_cancel,placeAt_zero,shift_sendX,zero_add]
    using (h.chase ha).placeAt a

lemma move (ha : 0 ≤ a) (v : Flavor K) {T : XCfg S K α} (hT : T.Good) :
    x.price v (sendX a id + shift a T) = x.price v T + a*r := by
  rw [(h.chase_right ha).price h.stock.roll ((h.roll a).placeAt a)
    v good_sendX ((good_shift _).mpr hT),
    (h.roll a).placeAt_price _ _ hT,h.price _ _ hT]

lemma entropy : x.e = r := by
  simpa [h.stock.roll.cold_zero] using! h.move zero_le_one .cold good_zero

lemma ready (b : x.Behind) : x.Ready :=
  ⟨h.stock,b,M,h.entropy.symm ▸ h⟩

end Mobile

lemma Ready.move (hx : x.Ready) (ha : 0 ≤ a) (v : Flavor K)
    {T : XCfg S K α} (hT : T.Good) :
    x.price v (sendX a id + shift a T) = x.price v T + a*x.e :=
  hx.mobile.choose_spec.move ha v hT

lemma Rail.mobile (h : Rail x M r)
    (g : ∀ a, 0 ≤ a → Chase (x.placeAt (-a)) (M a) (sendX 0 id) (a*r)) :
    Mobile x M r :=
  ⟨h,fun ha => by simpa only [trial_cfg,placeAt_port,pull_fullX] using! (g _ ha).recover⟩

lemma Stock.rail (hx : x.Stock) : Rail x (fun _ => x) 0 :=
  ⟨rfl,hx.onto,fun _ => hx.toPulse,fun _ => hx.ported,fun _ _ => hx.joined,
   fun ht _ => hx.hom.scaled ht, by simp⟩

lemma mobile_unit : Mobile (unit C) (fun _ => unit C) 0 := by
  refine ⟨stock_unit.rail, fun ha => Eventually.of_forall fun s => ?_⟩
  simp only [unit_shot,XShot.cfg_zero,map_zero]
  exact (XRD.holds (fun _ _ _ => Subsingleton.elim ..)).cert

lemma ready_unit : (unit C).Ready :=
  mobile_unit.ready behind_unit

variable [Finite Ω'] [Nonempty Ω']
variable {y : XReel C Ω' β} {N : ℝ → XReel C Ω' β} {r' : ℝ}

lemma Iso.rail {e E} (i : x.Iso y e E) (j : ∀ a, (M a).Iso (N a) e E)
    (h : Rail y N r) :
    Rail x M r where
  zero := by rw [(j 0).eq_rename,h.zero]; exact i.eq_rename.symm
  onto := i.onto h.onto
  pulse a := (j a).pulse (h.pulse a)
  ported a := (j a).ported (h.ported a)
  joined a b := (j a).joined (j b) (j _) (h.joined a b)
  scaled ht a := (j a).scaled (j _) (h.scaled ht a)
  q a s := by rw [(j a).shot,i.shot]; exact h.q a s

lemma Iso.mobile {e E} (i : x.Iso y e E) (j : ∀ a, (M a).Iso (N a) e E)
    (h : Mobile y N r) :
    Mobile x M r := by
  refine (i.rail j h.toRail).mobile fun a ha => ?_
  have t := (i.placeAt _).chase (j a) (h.chase ha)
  rwa [pull_fullX, send_injX e.injective] at t

lemma Iso.ready {e E} (i : x.Iso y e E) (hy : y.Ready) : x.Ready := by
  obtain ⟨L,h⟩ := hy.mobile
  exact (i.mobile (fun _ => rename_iso _ e E) h).ready (i.behind hy.behind)

lemma Rail.prod (h : Rail x M r) (k : Rail y N r') :
    Rail (x.prod y) (fun a => (M a).prod (N a)) (r+r') where
  zero := by rw [h.zero,k.zero]
  onto := h.onto.prodMap k.onto
  pulse a := (h.pulse a).prod (k.pulse a)
  ported a := (h.ported a).prod (k.ported a)
  joined a b := (h.joined a b).prod (k.joined a b)
  scaled ht a := (h.scaled ht a).prod (k.scaled ht a)
  q a s := by simp only [prod_shot,XShot.q_prod,h.q,k.q,mul_add]; abel

lemma Mobile.prod (h : Mobile x M r) (k : Mobile y N r') :
    Mobile (x.prod y) (fun a => (M a).prod (N a)) (r+r') := by
  refine (h.toRail.prod k.toRail).mobile fun a ha => ?_
  rw [placeAt_prod,mul_add]
  exact ((h.chase ha).prod (k.chase ha)).change (match_prodX ..)

lemma Ready.prod (hx : x.Ready) (hy : y.Ready) : (x.prod y).Ready :=
  (hx.mobile.choose_spec.prod hy.mobile.choose_spec).ready (hx.behind.prod hy.behind)

/-- Movement of second component, in presence of arbitrary spectator. -/
lemma Roll.move_snd (hx : x.Roll) (hy : y.Ready)
    (ha : 0 ≤ a) (v : Flavor K)
    {T : XCfg S K (α × β)} (hT : T.Good) :
    (x.prod y).price v (sendX a Prod.snd + T) =
      (x.prod (y.placeAt a)).price v T + a*y.e := by
  obtain ⟨L,h⟩ := hy.mobile
  have k := (Chase.refl x).prod (h.chase_right ha)
  rw [XCfg.prod,map_zero,zero_add,pull_fullX,zero_add] at k
  have r := hx.prod ((h.roll a).placeAt a)
  have p := hx.prod (hy.roll.placeAt a)
  rw [k.price (hx.prod hy.roll) r v good_sendX hT]
  congr 1
  exact le_antisymm
    (p.reaches_le r (hx.reaches.prod ((h.out a).placeAt a)) _ hT)
    (r.reaches_le p (hx.reaches.prod ((h.back a).placeAt a)) _ hT)

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Budget -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XReel
export OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Reel (flux_mono)
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.XReel

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : XReel C Ω α} {y : XReel C Ω' β}
variable {T U : XCfg S K α}

def profile (x : XReel C Ω α) (T : XCfg S K α) (v : Flavor K) := x.price v T

/-- PF potential. -/
def pot (x : XReel C Ω α) (T : XCfg S K α) :=
  ⨅ s, flux (x.profile T) s

/-- Ceiling for credit. -/
def budget (x : XReel C Ω α) :=
  ⨅ T : {T : XCfg S K α // T.Good}, x.pot T

lemma le_pot {a : ℝ} (h : ∀ s, a ≤ flux (x.profile T) s) : a ≤ x.pot T :=
  le_ciInf h

lemma le_budget {a : ℝ} (h : ∀ T : XCfg S K α, T.Good → a ≤ x.pot T) : a ≤ x.budget := by
  have : Nonempty {T : XCfg S K α // T.Good} := ⟨⟨0,good_zero⟩⟩
  exact le_ciInf fun T => h T.1 T.2

lemma pot_congr {U : XCfg S K β}
    (h : ∀ v, x.price v T = y.price v U) : x.pot T = y.pot U := by
  have : x.profile T = y.profile U := funext h
  unfold pot; rw [this]

namespace Roll
variable (hx : x.Roll)
include hx

lemma flux_nonneg (hT : T.Good) (s) : 0 ≤ flux (x.profile T) s := by
  apply mul_nonneg weight_nonneg
  rw [← neg_le_iff_add_nonneg, ← Finset.sum_neg_distrib]
  simpa only [profile, neg_sub] using hx.pf hT s

lemma flux_bdd (hT : T.Good) : BddBelow (Set.range (flux (x.profile T))) :=
  ⟨0, by rintro _ ⟨s,rfl⟩; exact hx.flux_nonneg hT s⟩

lemma pot_le (hT : T.Good) (s) : x.pot T ≤ flux (x.profile T) s := ciInf_le (hx.flux_bdd hT) s

lemma tendsto_pot (hT : T.Good) : Tendsto (flux (x.profile T)) atTop (𝓝 (x.pot T)) := by
  refine tendsto_atTop_ciInf ?_ (hx.flux_bdd hT)
  intro s t st
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  refine add_le_add le_rfl ?_
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum_of_subset_of_nonneg st
    fun v _ _ => neg_nonneg.mpr (sub_nonpos.mpr (hx.fin_le v hT))

lemma pot_nonneg (hT : T.Good) : 0 ≤ x.pot T := le_pot (hx.flux_nonneg hT)

lemma budget_nonneg : 0 ≤ x.budget := le_budget (fun _ => hx.pot_nonneg)

lemma budget_le (hT : T.Good) : x.budget ≤ x.pot T := by
  unfold budget
  refine ciInf_le (f := fun t : {t : XCfg S K α // t.Good} => x.pot t) ?_ ⟨T,hT⟩
  exact ⟨0, by rintro _ ⟨⟨_,h⟩,rfl⟩; exact hx.pot_nonneg h⟩

lemma pot_prod (hy : y.Roll) : (x.prod y).pot 0 = x.pot 0 + y.pot 0 := by
  have h : (x.prod y).profile 0 = x.profile 0 + y.profile 0 := funext (hx.base_prod hy)
  have a := (hx.prod hy).tendsto_pot good_zero
  rw [h] at a
  refine tendsto_nhds_unique a ?_
  rw [show flux (x.profile 0 + y.profile 0) = flux (x.profile 0) + flux (y.profile 0)
    from funext (flux_add _ _)]
  exact (hx.tendsto_pot good_zero).add (hy.tendsto_pot good_zero)

end Roll

lemma Iso.budget_le {e E} (i : x.Iso y e E) (hy : y.Roll) : x.budget ≤ y.budget := by
  refine le_budget fun T hT => ?_
  exact ((i.roll hy).budget_le ((good_pull e).mpr hT)).trans
    (pot_congr (fun v => i.price hy v hT)).le

lemma Iso.budget {e E} (i : x.Iso y e E) (hy : y.Roll) : x.budget = y.budget :=
  le_antisymm (i.budget_le hy) (i.symm.budget_le (i.roll hy))

lemma Iso.pot {e E} (i : x.Iso y e E) (hy : y.Roll) : x.pot 0 = y.pot 0 :=
  pot_congr (fun v => by simpa using i.price hy v good_zero)

lemma Roll.pot_mono (hx : x.Roll) (hT : T.Good) {U : XCfg S K β}
    (h : ∀ v, x.price v T - x.price .cold T ≤ y.price v U - y.price .cold U) :
    x.pot T ≤ y.pot U :=
  le_pot (fun s => (hx.pot_le hT s).trans (flux_mono h s))

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
