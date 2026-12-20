module

public import OAI.NumberTheory.BSD.RADCOM.C02.Market.Fork.Extension
public import OAI.NumberTheory.RankCircuits.DeskTheory.Flight
public import OAI.NumberTheory.RankCircuits.DeskTheory.Pi

@[expose] public section
noncomputable section

/-! ## Source: RC DeskTheory.Flight -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace XReel

variable [Finite Ω] [Nonempty Ω] {x : XReel C Ω α}
variable {T U : XCfg S K α} {f : α → β}

lemma attach_scripted (x : XReel C Ω α) (hT : T.Good) :
    Scripted x (x.attach T) id := by
  let m (r : ℝ) : Script S K α := ⟨scale r T, r * x.price .cold T, 0⟩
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
  hx.attach_ext good_sendX

def itinerary (x : XReel C Ω α) (f : α → β) (T : XCfg S K α) (a b : ℝ) :
    Script S K α where
  A := scale a (sendX 1 f) + scale b T
  fee := a * x.H f + b * (x.residual f).price .cold T
  depth := a

lemma flight_play (x : XReel C Ω α) (f : α → β) (T : XCfg S K α) (a b : ℝ) (s : Clock) :
    Play x (x.flight f T) (x.itinerary f T a b) s (cons b (cons a s)) where
  cfg := by
    rw [flight_shot, XShot.cfg_shift, shift_shift]
    simp [itinerary, residual, add_assoc]
  q := by simp [flight_shot, itinerary, residual, add_assoc, H]

lemma itinerary_open (x : XReel C Ω α) (f : α → β) (hT : T.Good)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    OpenScript x (x.flight f T) (x.itinerary f T a b) where
  pos := ha
  good := (good_sendX.scale ha).add (hT.scale hb)
  play hs := ⟨_,cons_nonneg hb (cons_nonneg ha hs), flight_play ..⟩

lemma flight_scripted (x : XReel C Ω α) (f : α → β) (hT : T.Good) :
    Scripted x (x.flight f T) f where
  port := rfl
  zero := ⟨sendX 1 f + T, by simpa [itinerary] using x.itinerary_open f hT le_rfl le_rfl⟩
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
    {p : S.Site} (h : ∀ᶠ s in horizon, XRD (x.trial T s).cfg p (f ∘ x.port)) :
    x.price v (T + record p f) = x.price v T := by
  apply hx.eq_raw v (hT.add good_record) hT
  filter_upwards [Clock.eventually_ge 0, h] with s hs hd
  have m : XMatch (x.trial T s).cfg (x.trial (T + record p f) s).cfg := by
    rw [trial_cfg, trial_cfg, map_add, pull_record, ← add_assoc]
    exact hd.cert
  exact m.symm.cost C v (hx.trial_valid (hT.add good_record) hs) (hx.trial_valid hT hs)

lemma Stock.send_zero (hx : x.Stock) (v : Flavor K) (hT : T.Good) (f : α → β) :
    x.price v (sendX 0 f + T) = x.price v T := by
  rw [add_comm]
  apply hx.roll.record_free v hT
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [Scene.core_zero]
  exact XRD.holds ((hx.ported hs).comp f).add

lemma Stock.residual_bound (hx : x.Stock) (v : Flavor K) (f : α → β) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    (x.residual f).price v T ≤ x.price v (sendX d f + T) - d * x.H f := by
  have h := hx.attach_upper v (good_sendX (d := 1) (f := f)) hT hd
  rw [scale_sendX hd, mul_one] at h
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
  apply (hx.residual_bound .cold f good_sendX (d := 1) zero_le_one).trans
  rw [one_mul, H, hx.roll.price_match .cold (good_sendX.add good_sendX) good_sendX
    XRD.record_self.cert.symm, sub_self]

lemma Ready.residual (hx : x.Ready) (f : α → β) : (x.residual f).Ready :=
  (hx.residual_result f).1

lemma Stock.short_pot (hx : x.Stock) (hf : Function.Surjective f) :
    (x.flight f 0).pot 0 ≤ x.pot 0 :=
  (hx.flight_pot hf good_zero).trans (hx.residual_pot f)

lemma Ready.short_ht (hx : x.Ready) (hf : Function.Surjective f) :
    (hx.flight hf good_zero).ht ≤ hx.ht :=
  sub_le_sub (hx.short_pot hf) ((hx.flight_ext hf good_zero).cap hx _)

/-- Promotion. -/
def promote (x : XReel C Ω α) := x.flight id 0

@[simp] lemma promote_port : x.promote.port = x.port := rfl

lemma Stock.promote (hx : x.Stock) : x.promote.Ready :=
  hx.flight Function.surjective_id good_zero

lemma Stock.promote_e (hx : x.Stock) : x.promote.e = x.e :=
  (hx.flight_result Function.surjective_id good_zero).2

lemma Stock.promote_ext (hx : x.Stock) : x.Extension x.promote id :=
  hx.flight_ext Function.surjective_id good_zero

lemma Stock.promote_bound (hx : x.Stock) (v : Flavor K) (hT : T.Good)
    {d : ℝ} (hd : 0 ≤ d) :
    x.promote.price v T ≤ x.price v (sendX d id + shift d T) - d * x.e := by
  have h := (itinerary_open x id good_zero hd le_rfl).price (f := id) rfl hx.roll
    (hx.flight Function.surjective_id good_zero).roll v hT
  simp only [itinerary, scale_sendX hd, mul_one, map_zero, add_zero, pull_id, zero_mul] at h
  exact h

lemma Stock.promote_price (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    x.promote.price v T ≤ x.price v T := by
  have h := hx.promote_bound v hT le_rfl
  rw [shift_zero, hx.send_zero v hT, zero_mul, sub_zero] at h
  exact h

lemma Stock.promote_pot (hx : x.Stock) : x.promote.pot 0 ≤ x.pot 0 :=
  hx.short_pot Function.surjective_id

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Pi -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, XReel C (Ω i) (α i)}

namespace XReel

/-- Family product. -/
def pi (x : ∀ i, XReel C (Ω i) (α i)) : XReel C (∀ i, Ω i) (∀ i, α i) where
  shot s := ∑ i, XShot.pull (proj i) ((x i).shot s)
  port u i := (x i).port (u i)

lemma pi_shot (s) : (pi x).shot s = ∑ i, XShot.pull (proj i) ((x i).shot s) := rfl

@[simp] lemma pi_port (u i) : (pi x).port u i = (x i).port (u i) := rfl

lemma pi_empty [IsEmpty I] (e : (∀ i, α i) ≃ Unit) (E : (∀ i, Ω i) ≃ Unit) :
    (pi x).Iso (unit C) e E :=
  ⟨by simp [pi_shot], funext (fun _ => rfl)⟩

lemma pi_split [DecidableEq I] (i : I) :
    (pi x).Iso ((x i).prod (pi (fun j : {j // j ≠ i} => x j)))
      (Equiv.piSplitAt i α) (Equiv.piSplitAt i Ω) where
  shot s := by
    rw [pi_shot, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [prod_shot, XShot.prod, pi_shot, map_add, map_sum, XShot.pull_pull]
    rfl
  port := rfl

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma pi_fold {M : Type*} [AddCommMonoid M]
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], XReel C X A → M → Prop)
    (base : P (unit C) 0)
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : XReel C X A} {v : XReel C Y B} {a b}, P u a → P v b → P (u.prod v) (a+b))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : XReel C X A} {v : XReel C Y B} {e E a}, u.Iso v e E → P v a → P u a)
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
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], XReel C X A → Prop)
    (base : P (unit C))
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : XReel C X A} {v : XReel C Y B}, P u → P v → P (u.prod v))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : XReel C X A} {v : XReel C Y B} {e E}, u.Iso v e E → P v → P u)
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

lemma unit_bill (v : Flavor K) : (0 : XShot C Unit).bill v = 0 := by
  have a := XShot.prod_bill (x := (0 : XShot C Unit)) (y := (0 : XShot C Unit)) v valid_zero valid_zero
  have b := XShot.pull_bill (x := (0 : XShot C Unit)) v valid_zero (Equiv.prodPUnit Unit)
  simp only [XShot.prod,map_zero,add_zero] at a b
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
    exact ⟨h.1.prod k.1, (XShot.prod_bill v h.1 k.1).trans (congrArg₂ _ h.2 k.2)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ E _ i h
    rw [i.shot]
    exact ⟨h.1.pull E.injective, (XShot.pull_bill v h.1 E).trans h.2⟩

end XReel

namespace XShot

variable {X : Type} {w : I → XShot C X} {s : Finset I}

omit [Fintype I] in
lemma cfg_sum : (∑ i ∈ s, w i).cfg = ∑ i ∈ s, (w i).cfg :=
  map_sum (⟨⟨cfg, rfl⟩, fun _ _ => rfl⟩ : XShot C X →+ XCfg S K X) _ _

omit [Fintype I] in
lemma q_sum : (∑ i ∈ s, w i).q = ∑ i ∈ s, (w i).q :=
  map_sum (⟨⟨q, rfl⟩, fun _ _ => rfl⟩ : XShot C X →+ ℝ) _ _

omit [Fintype I] in
lemma Adv.sum {x y z : I → XShot C X} (h : ∀ i ∈ s, Adv (x i) (y i) (z i)) :
    Adv (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Adv.zero (C := C) (Ω := X))
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end XShot

namespace XReel

lemma pi_cfg (s) : ((pi x).shot s).cfg = ∑ i, pull (proj i) ((x i).shot s).cfg :=
  XShot.cfg_sum

lemma pi_q (s) : ((pi x).shot s).q = ∑ i, ((x i).shot s).q :=
  XShot.q_sum

lemma pi_trial (T : ∀ i, XCfg S K (α i)) (s) :
    (pi x).trial (∑ i, pull (proj i) (T i)) s =
      ∑ i, XShot.pull (proj i) ((x i).trial (T i) s) := by
  ext1
  · simp only [trial_cfg, pi_cfg, map_sum, XShot.cfg_sum, XShot.cfg_pull, map_add, pull_pull,
      Finset.sum_add_distrib]
    rfl
  · rw [trial_q, pi_q, XShot.q_sum]
    rfl

lemma pi_port_congr (h : ∀ i, (x i).port = (y i).port) : (pi x).port = (pi y).port :=
  funext fun _ => funext fun i => congrFun (h i) _

lemma Joined.pi (h : ∀ i, Joined (x i) (y i) (z i)) : Joined (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  adv hs ht := XShot.Adv.sum (fun i _ => ((h i).adv hs ht).pull _)

lemma Scaled.pi {r} (h : ∀ i, Scaled (x i) (y i) r) : Scaled (pi x) (pi y) r where
  port := pi_port_congr (fun i => (h i).port)
  eq hs := by
    rw [pi_shot, pi_shot, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq hs, XShot.pull_scale]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Reaches.pi (h : ∀ i, (x i).Reaches (y i)) : (pi x).Reaches (pi y) := by
  choose d pulse port join using h
  exact ⟨_, Pulse.pi pulse, Ported.pi port, Joined.pi join⟩

lemma price_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) {T : ∀ i, XCfg S K (α i)}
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

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

/-! ## Source: RC DeskTheory.Family -/

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open XCfg Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}

namespace XReel

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, XReel C (Ω i) (α i)}

lemma placeAt_pi (d : ℝ) : (pi x).placeAt d = pi (fun i => (x i).placeAt d) := by
  ext1
  · funext s; simp only [placeAt_shot, pi_shot, map_sum, XShot.pull_shift]
  · rfl

lemma Chase.pi {T : ∀ i, XCfg S K (α i)} {d : I → ℝ}
    (h : ∀ i, Chase (x i) (y i) (T i) (d i)) :
    Chase (pi x) (pi y) (∑ i, pull (proj i) (T i)) (∑ i, d i) where
  port := pi_port_congr (fun i => (h i).port)
  recover := by
    filter_upwards [eventually_all.mpr (fun i => (h i).recover)] with s hs
    rw [pi_cfg, pi_trial, XShot.cfg_sum]
    exact XMatch.sum (fun i _ => (hs i).pull _)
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
  exact (Roll.pi h).price_match v good_record (by simp) (XMatch.tuple p _).symm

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
    (x : XReel C X A) (f : A → B) (s : Clock) :
    ((x.residual f).shot s).q = (x.shot s.rest).q + s.now * x.H f := rfl

lemma chase_residual_pi (h : ∀ i, (x i).Roll) {B : I → Type} (f : ∀ i, α i → B i) :
    Chase (pi (fun i => (x i).residual (f i)))
      ((pi x).residual (fun a i => f i (a i))) 0 0 where
  port := rfl
  recover := by
    filter_upwards [Clock.eventually_ge 0] with s hs
    have ht := ((parts_nonneg _).mp hs).1
    simp only [trial_zero, residual_cfg _ ht, pi_cfg, map_add, Finset.sum_add_distrib, pull_sendX]
    exact ((XMatch.tuple _ _).add_left _).symm
  fee := by
    filter_upwards with s
    simp only [residual_q, H_tuple h f, pi_q, add_zero, Finset.mul_sum, Finset.sum_add_distrib]

end XReel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
