module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Roll
public import OAI.NumberTheory.BSD.C02.Packet.Desk.Attach
public import OAI.NumberTheory.RankCircuits.DeskTheory.Credit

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


/-- Weighted sum of hot-cold discrepancies over archimedean places and
the indicated finite places. -/
def flux (P : Flavor K → ℝ) (s : Finset (FinPlace K)) :=
  wt K * ((∑ σ, (P (.arch σ) - P .cold)) + ∑ v ∈ s, (P (.fin v) - P .cold))

lemma weight_nonneg : 0 ≤ wt K := by unfold wt; positivity

lemma flux_add (P Q : Flavor K → ℝ) (s : Finset (FinPlace K)) :
    flux (P+Q) s = flux P s + flux Q s := by
  simp only [flux, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib]
  ring

lemma flux_sub_const (P : Flavor K → ℝ) (b : ℝ) (s : Finset (FinPlace K)) :
    flux (fun v => P v - b) s = flux P s := by simp [flux]

lemma tendsto_flux {I : Type*} {l : Filter I} {P : I → Flavor K → ℝ} {Q : Flavor K → ℝ}
    (h : ∀ v, Tendsto (fun i => P i v) l (𝓝 (Q v))) (s : Finset (FinPlace K)) :
    Tendsto (fun i => flux (P i) s) l (𝓝 (flux Q s)) := by
  unfold flux
  exact tendsto_const_nhds.mul
    ((tendsto_finsetSum _ fun _ _ => (h _).sub (h _)).add
      (tendsto_finsetSum _ fun _ _ => (h _).sub (h _)))

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config O S K α}

def profile (x : Reel C Ω α) (T : Config O S K α) (v : Flavor K) := x.price v T

/-- PF potential. -/
def pot (x : Reel C Ω α) (T : Config O S K α) :=
  ⨅ s, flux (x.profile T) s

/-- Ceiling for credit. -/
def budget (x : Reel C Ω α) :=
  ⨅ T : {T : Config O S K α // T.Good}, x.pot T

lemma le_pot {a : ℝ} (h : ∀ s, a ≤ flux (x.profile T) s) : a ≤ x.pot T :=
  le_ciInf h

lemma le_budget {a : ℝ} (h : ∀ T : Config O S K α, T.Good → a ≤ x.pot T) : a ≤ x.budget := by
  have : Nonempty {T : Config O S K α // T.Good} := ⟨⟨0,good_zero⟩⟩
  exact le_ciInf fun T => h T.1 T.2

lemma pot_congr {U : Config O S K β}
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
  refine ciInf_le (f := fun t : {t : Config O S K α // t.Good} => x.pot t) ?_ ⟨T,hT⟩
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

lemma flux_mono {P Q : Flavor K → ℝ}
    (h : ∀ v, P v - P .cold ≤ Q v - Q .cold) (s) : flux P s ≤ flux Q s :=
  mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun _ _ => h _)
    (Finset.sum_le_sum fun _ _ => h _)) weight_nonneg

lemma Roll.pot_mono (hx : x.Roll) (hT : T.Good) {U : Config O S K β}
    (h : ∀ v, x.price v T - x.price .cold T ≤ y.price v U - y.price .cold U) :
    x.pot T ≤ y.pot U :=
  le_pot (fun s => (hx.pot_le hT s).trans (flux_mono h s))

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω]

/-- Line through a reel, forming a cone with the clock variables.
We record the slope of the charge along that line. -/
structure Rail (x : Reel C Ω α) (M : ℝ → Reel C Ω α) (r : ℝ) : Prop where
  zero : M 0 = x
  onto : Function.Surjective x.port
  pulse (a) : (M a).Pulse
  ported (a) : (M a).Ported
  joined (a b) : Joined (M a) (M b) (M (a+b))
  scaled {t : ℝ} (ht : 0 ≤ t) (a) : Scaled (M a) (M (t*a)) t
  q (a s) : ((M a).shot s).q = (x.shot s).q + a*r

/-- A line such that positive displacement implements a slide: move
the base configuration left, with an added read at zero. -/
structure Mobile (x : Reel C Ω α) (M : ℝ → Reel C Ω α) (r : ℝ) : Prop
    extends Rail x M r where
  slide {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ s in horizon, Match ((M a).shot s).cfg
      (shift (-a) (x.shot s).cfg + send 0 x.port)

/-- A stock ready for movement, with arbitrarily far behind trails.
These will be the desks. -/
structure Ready (x : Reel C Ω α) : Prop extends Stock x where
  behind : x.Behind
  mobile : ∃ M, Mobile x M x.e

variable {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r a : ℝ}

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

lemma price (a) (v : Flavor K) {T : Config O S K α} (hT : T.Good) :
    (M a).price v T = x.price v T :=
  le_antisymm
    (h.stock.roll.reaches_le (h.roll a) (h.out a) v hT)
    ((h.roll a).reaches_le h.stock.roll (h.back a) v hT)

end Rail

namespace Mobile

variable (h : Mobile x M r)
include h

lemma chase (ha : 0 ≤ a) : Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r) where
  port := h.port _
  recover := by simpa only [trial_cfg,placeAt_port,pull_full] using! h.slide ha
  fee := Eventually.of_forall (h.q _)

lemma chase_right (ha : 0 ≤ a) : Chase x ((M a).placeAt a) (send a id) (a*r) := by
  simpa only [placeAt_placeAt,neg_add_cancel,placeAt_zero,shift_send,zero_add]
    using (h.chase ha).placeAt a

lemma move (ha : 0 ≤ a) (v : Flavor K) {T : Config O S K α} (hT : T.Good) :
    x.price v (send a id + shift a T) = x.price v T + a*r := by
  rw [(h.chase_right ha).price h.stock.roll ((h.roll a).placeAt a)
    v good_send ((good_shift _).mpr hT),
    (h.roll a).placeAt_price _ _ hT,h.price _ _ hT]

lemma entropy : x.e = r := by
  simpa [h.stock.roll.cold_zero] using! h.move zero_le_one .cold good_zero

lemma ready (b : x.Behind) : x.Ready :=
  ⟨h.stock,b,M,h.entropy.symm ▸ h⟩

end Mobile

lemma Ready.move (hx : x.Ready) (ha : 0 ≤ a) (v : Flavor K)
    {T : Config O S K α} (hT : T.Good) :
    x.price v (send a id + shift a T) = x.price v T + a*x.e :=
  hx.mobile.choose_spec.move ha v hT

lemma Rail.mobile (h : Rail x M r)
    (g : ∀ a, 0 ≤ a → Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r)) :
    Mobile x M r :=
  ⟨h,fun ha => by simpa only [trial_cfg,placeAt_port,pull_full] using! (g _ ha).recover⟩

lemma Stock.rail (hx : x.Stock) : Rail x (fun _ => x) 0 :=
  ⟨rfl,hx.onto,fun _ => hx.toPulse,fun _ => hx.ported,fun _ _ => hx.joined,
   fun ht _ => hx.hom.scaled ht, by simp⟩

lemma mobile_unit : Mobile (unit C) (fun _ => unit C) 0 := by
  refine ⟨stock_unit.rail, fun ha => Eventually.of_forall fun s => ?_⟩
  simp only [unit_shot,Shot.cfg_zero,map_zero]
  exact (RD.holds (fun _ _ _ => Subsingleton.elim ..)).cert

lemma ready_unit : (unit C).Ready :=
  mobile_unit.ready behind_unit

variable [Finite Ω'] [Nonempty Ω']
variable {y : Reel C Ω' β} {N : ℝ → Reel C Ω' β} {r' : ℝ}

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
  rwa [pull_full, send_inj e.injective] at t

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
  q a s := by simp only [prod_shot,Shot.q_prod,h.q,k.q,mul_add]; abel

lemma Mobile.prod (h : Mobile x M r) (k : Mobile y N r') :
    Mobile (x.prod y) (fun a => (M a).prod (N a)) (r+r') := by
  refine (h.toRail.prod k.toRail).mobile fun a ha => ?_
  rw [placeAt_prod,mul_add]
  exact ((h.chase ha).prod (k.chase ha)).change (match_prod ..)

lemma Ready.prod (hx : x.Ready) (hy : y.Ready) : (x.prod y).Ready :=
  (hx.mobile.choose_spec.prod hy.mobile.choose_spec).ready (hx.behind.prod hy.behind)

/-- Movement of second component, in presence of arbitrary spectator. -/
lemma Roll.move_snd (hx : x.Roll) (hy : y.Ready)
    (ha : 0 ≤ a) (v : Flavor K)
    {T : Config O S K (α × β)} (hT : T.Good) :
    (x.prod y).price v (send a Prod.snd + T) =
      (x.prod (y.placeAt a)).price v T + a*y.e := by
  obtain ⟨L,h⟩ := hy.mobile
  have k := (Chase.refl x).prod (h.chase_right ha)
  rw [Mill.Config.prod,map_zero,zero_add,pull_full,zero_add] at k
  have r := hx.prod ((h.roll a).placeAt a)
  have p := hx.prod (hy.roll.placeAt a)
  rw [k.price (hx.prod hy.roll) r v good_send hT]
  congr 1
  exact le_antisymm
    (p.reaches_le r (hx.reaches.prod ((h.out a).placeAt a)) _ hT)
    (r.reaches_le p (hx.reaches.prod ((h.back a).placeAt a)) _ hT)

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}


/-- Packaged Ready reel. Our desks. -/
structure Station (C : Costs O S K) (α : Type) where
  Ω : Type
  [fin : Finite Ω]
  [inh : Nonempty Ω]
  reel : Reel C Ω α
  ready : reel.Ready

attribute [instance] Station.fin Station.inh

lemma Station.finite (x : Station C α) : Finite α :=
  Finite.of_surjective _ x.ready.onto

lemma Station.nonempty (x : Station C α) : Nonempty α :=
  Nonempty.map x.reel.port inferInstance

abbrev Reel.Ready.box [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} (hx : x.Ready) : Station C α :=
  ⟨Ω, x, hx⟩

/-- Desk with alphabet. -/
structure Bundle (C : Costs O S K) where
  α : Type
  st : Station C α

namespace Bundle

def prod (x y : Bundle C) : Bundle C :=
  ⟨_, (x.st.ready.prod y.st.ready).box⟩

instance : Setoid (Bundle C) where
  r x y := ∃ e E, x.st.reel.Iso y.st.reel e E
  iseqv :=
    ⟨fun _ => ⟨_, _, Reel.Iso.refl _⟩,
     by rintro _ _ ⟨_,_,h⟩; exact ⟨_, _, h.symm⟩,
     by rintro _ _ _ ⟨_,_,h⟩ ⟨_,_,g⟩; exact ⟨_, _, h.trans g⟩⟩

end Bundle

def Classes (C : Costs O S K) := Quotient (α := Bundle C) inferInstance

namespace Classes

def mk (b : Bundle C) : Classes C := Quotient.mk' b

lemma exists_rep (t : Classes C) : ∃ b, mk b = t := Quotient.exists_rep _

lemma congr {x y : Bundle C} {e E} (i : x.st.reel.Iso y.st.reel e E) :
    mk x = mk y := Quotient.sound ⟨_,_,i⟩

instance : Zero (Classes C) := ⟨mk ⟨_,Reel.ready_unit.box⟩⟩
instance : Add (Classes C) :=
  ⟨Quotient.map₂ Bundle.prod (by
    rintro _ _ ⟨_,_,h⟩ _ _ ⟨_,_,k⟩
    exact ⟨_,_,h.prod k⟩)⟩

lemma zero_eq : (0 : Classes C) = mk ⟨_,Reel.ready_unit.box⟩ := rfl
lemma add_eq (x y : Bundle C) : mk x + mk y = mk (x.prod y) := rfl

lemma comm (a b : Classes C) : a + b = b + a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  obtain ⟨y,rfl⟩ := exists_rep b
  rw [add_eq, add_eq]
  exact congr (Reel.prod_comm_iso x.st.reel y.st.reel)

lemma ident (a : Classes C) : a + 0 = a := by
  obtain ⟨x,rfl⟩ := exists_rep a
  rw [zero_eq, add_eq]
  exact congr (Reel.prod_unit_iso x.st.reel)

instance : AddCommMonoid (Classes C) where
  add_zero := ident
  add_comm := comm
  zero_add _ := (comm ..).trans (ident _)
  add_assoc a b c := by
    obtain ⟨x,rfl⟩ := exists_rep a
    obtain ⟨y,rfl⟩ := exists_rep b
    obtain ⟨z,rfl⟩ := exists_rep c
    simp only [add_eq]
    exact congr (Reel.prod_assoc_iso x.st.reel y.st.reel z.st.reel)
  nsmul := nsmulRec

def budget : Classes C → ℝ :=
  Quotient.lift (fun x : Bundle C => x.st.reel.budget) (by
    rintro x y ⟨_,_,i⟩
    exact i.budget y.st.ready.roll)

lemma budget_nonneg (a : Classes C) : 0 ≤ a.budget := by
  obtain ⟨x,rfl⟩ := exists_rep a
  exact x.st.ready.roll.budget_nonneg

def cap : Classes C → ℝ :=
  (Credit.exists_credit budget_nonneg).choose

lemma credit : Credit (budget (C := C)) cap :=
  (Credit.exists_credit budget_nonneg).choose_spec

end Classes

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config O S K α}

namespace Ready

def cls (hx : x.Ready) : Classes C := Classes.mk ⟨_,hx.box⟩

lemma unit_cls : (ready_unit (C := C)).cls = 0 := rfl
lemma prod_cls (hx : x.Ready) (hy : y.Ready) :
    (hx.prod hy).cls = hx.cls + hy.cls := rfl

lemma iso_cls (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) :
    hx.cls = hy.cls := Classes.congr i

lemma cls_budget (hx : x.Ready) : hx.cls.budget = x.budget := rfl

/-- Height credit. -/
def cap (hx : x.Ready) := hx.cls.cap

lemma cap_nonneg (hx : x.Ready) : 0 ≤ hx.cap := Classes.credit.nonneg _

lemma cap_le (hx : x.Ready) : hx.cap ≤ x.budget :=
  (Classes.credit.le _).trans hx.cls_budget.le

lemma cap_prod (hx : x.Ready) (hy : y.Ready) : hx.cap + hy.cap ≤ (hx.prod hy).cap := by
  unfold cap
  rw [prod_cls]
  exact Classes.credit.add _ _

lemma cap_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E) : hx.cap = hy.cap :=
  congrArg Classes.cap (iso_cls hx hy i)

lemma cap_mono (hx : x.Ready) (hy : y.Ready)
    (h : ∀ {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] (z : Reel C Ω₁ γ),
      z.Ready → (x.prod z).budget ≤ (y.prod z).budget) :
    hx.cap ≤ hy.cap := by
  apply Classes.credit.mono
  intro t
  obtain ⟨z,rfl⟩ := Classes.exists_rep t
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
    ∃ (n : ℕ) (z : Bundle C), 0 < n ∧
      (n • hx.cls + z.st.ready.cls).budget < n * (hx.cap + ε) + z.st.ready.cap := by
  obtain ⟨n,t,p,h⟩ := Classes.credit.tight hx.cls ε hε
  obtain ⟨z,rfl⟩ := Classes.exists_rep t
  exact ⟨n,z,p,h⟩

end Ready
end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config O S K α}

/-- One desk extends another: joint entropy decreases, budget increases.
Both comparisons allow independent spectators. -/
structure Extension (x : Reel C Ω α) (y : Reel C Ω' β) (f : α → β) : Prop where
  onto : Function.Surjective f
  dom {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : Reel C Ω₁ γ} (hz : z.Ready)
    {A : Type} (g : β × γ → A) :
      (y.prod z).H g ≤ (x.prod z).H (g ∘ Prod.map f id)
  mono {Ω₁ γ : Type} [Finite Ω₁] [Nonempty Ω₁] {z : Reel C Ω₁ γ} (hz : z.Ready) :
    (x.prod z).budget ≤ (y.prod z).budget

variable {f : α → β}

lemma Extension.trans {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω'']
    {z : Reel C Ω'' γ} {g : β → γ} (h : x.Extension y f) (k : y.Extension z g) :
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
def duet (x : Reel C Ω α) (y : Reel C Ω' β) (T : Config O S K (α × β)) (s t : Clock) :=
  (x.prod y).test T ((x.shot s).prod (y.shot t))

omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma duet_diag (T : Config O S K (α × β)) (s) : x.duet y T s s = (x.prod y).trial T s := rfl

lemma Pulse.duet_valid (hx : x.Pulse) (hy : y.Pulse)
    {T : Config O S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.duet y T s t).cfg.Valid :=
  ((hx.valid hs).prod (hy.valid ht)).add ((good_pull _).mpr hT)

lemma Roll.price_duet (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config O S K (α × β)} (hT : T.Good) {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (x.prod y).price v T ≤ (x.duet y T s t).bill v :=
  (hx.prod hy).price_quote ((hx.quote hs).prod (hy.quote ht)) v hT

/-- Generic budget comparison by approximating each test's profile
up to additive constants. -/
lemma Roll.budget_le_of (hx : x.Roll) (hy : y.Roll)
    (h : ∀ U : Config O S K β, U.Good → ∀ t : Clock, 0 ≤ t →
      ∃ (T : Config O S K α) (b : ℝ), T.Good ∧
        ∀ v, y.price v U ≤ x.price v T - b ∧
          x.price v T - b ≤ (y.trial U t).bill v) :
    x.budget ≤ y.budget := by
  refine le_budget fun U hU => le_pot fun s => ?_
  have : Nonempty (Config O S K α) := ⟨0⟩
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


variable {y : Reel C Ω β}

/-- Description of upper shot in terms of lower shot. -/
structure Script (O : Objects) (S : Scene) (K : Type) [Field K] (α : Type) where
  A : Config O S K α
  fee : ℝ
  depth : ℝ

structure Play (x : Reel C Ω α) (y : Reel C Ω β) (m : Script O S K α) (s t : Clock) : Prop where
  cfg : shift m.depth (y.shot t).cfg = (x.shot s).cfg + pull x.port m.A
  q : (y.shot t).q = (x.shot s).q + m.fee

structure OpenScript (x : Reel C Ω α) (y : Reel C Ω β) (m : Script O S K α) : Prop where
  good : m.A.Good
  pos : 0 ≤ m.depth
  play {s : Clock} : 0 ≤ s → ∃ t, 0 ≤ t ∧ Play x y m s t

/-- Upper shots are lower shots with scripts played, including a zero script. -/
structure Scripted (x : Reel C Ω α) (y : Reel C Ω β) (f : α → β) : Prop where
  port : y.port = f ∘ x.port
  cover {t : Clock} : 0 ≤ t → ∃ m, OpenScript x y m ∧ ∃ s, 0 ≤ s ∧ Play x y m s t
  zero : ∃ A, OpenScript x y ⟨scale 0 A,0,0⟩

variable {m : Script O S K α} {γ : Type} {z : Reel C Ω' γ} {s t : Clock}

def Script.augment (m : Script O S K α) (f : α → β) (T : Config O S K (β × γ)) :=
  pull Prod.fst m.A + pull (Prod.map f (id (α := γ))) (shift m.depth T)

omit [Finite Ω] [Nonempty Ω] in
lemma OpenScript.good_aug (hm : OpenScript x y m)
    (f : α → β) {T : Config O S K (β × γ)} (hT : T.Good) : (m.augment f T).Good := by
  simp [Script.augment, hm.good, hT]


lemma Play.bill (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (ht : 0 ≤ t) (v : Flavor K) {T : Config O S K β} (hT : T.Good) :
    (y.trial T t).bill v =
      (x.trial (m.A + pull f (shift m.depth T)) s).bill v - m.fee := by
  unfold Shot.bill
  rw [← C.shift v (hy.trial_valid hT ht) m.depth]
  simp only [trial_cfg, trial_q, map_add, ← pull_shift, p.cfg, port, pull_pull,
    add_assoc, p.q, sub_add_eq_sub_sub]

lemma OpenScript.price (hm : OpenScript x y m) (port : y.port = f ∘ x.port)
    (hx : x.Roll) (hy : y.Roll) (v : Flavor K) {T : Config O S K β} (hT : T.Good) :
    y.price v T ≤ x.price v (m.A + pull f (shift m.depth T)) - m.fee := by
  have g : (m.A + pull f (shift m.depth T)).Good := by simp [hm.good,hT]
  apply ge_of_tendsto ((hx.tendsto v g).sub_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  obtain ⟨t,ht,p⟩ := hm.play hs
  exact (hy.price_le v hT ht).trans (p.bill port hy.toPulse ht v hT).le

variable {T : Config O S K (β × γ)}

lemma Play.bill_duet (p : Play x y m s t) (port : y.port = f ∘ x.port)
    (hy : y.Pulse) (hz : z.Pulse) (ht : 0 ≤ t) {r : Clock} (hr : 0 ≤ r)
    (v : Flavor K) (hT : T.Good) :
    (y.duet z T t r).bill v =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).bill v - m.fee := by
  have cfg : shift m.depth (y.duet z T t r).cfg =
      (x.duet (z.placeAt m.depth) (m.augment f T) s r).cfg := by
    simp only [duet, test, Shot.cfg_prod, Mill.Config.prod, prod_port, placeAt_port, placeAt_shot,
      Shot.cfg_shift, Script.augment, map_add, ← pull_shift, port, p.cfg, pull_pull]
    rw [add_assoc, add_assoc, add_assoc, add_left_comm (pull _ m.A)]
    rfl
  unfold Shot.bill
  rw [← C.shift v (hy.duet_valid hz hT ht hr) m.depth, cfg]
  simp only [duet, test, Shot.q_prod, placeAt_shot, Shot.q_shift, p.q]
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
  refine ⟨send m.depth Prod.snd + m.augment f T, m.depth*z.e + m.fee,
    good_send.add (hm.good_aug f hT), fun v => ?_⟩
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
    rw [← pull_send]
    exact h.cold hx hy hz.toStock good_send
  mono hz := h.budget hx.roll hy.roll hz

end Scripts
end Reel


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
