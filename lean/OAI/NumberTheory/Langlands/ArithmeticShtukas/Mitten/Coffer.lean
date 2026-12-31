module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Ward
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Payment


/-!
# Annual credentials
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac


open PIT Supply Emission Lander
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I}
    {σ : Type} {O : Pillar.Orchard σ}

open Cabinet

abbrev folio (r : Run g.costumer T) (m : T.Records) :
    Books (r.holder m).gears :=
  fun i => ((r.actor i).chart (m i)).book

abbrev aim (m : T.Records) (i : I) (β : Badges) :=
  β.withZoom (m i).tray.badgeZoom

abbrev raw (r : Run g.costumer T) (m : T.Records) (i : I) (β : Badges) :=
  purchaseWire g (r.actor i).wire (aim m i β)

structure Coffer (r : Run g.costumer T) (m : T.Records) (U : UFrame I) (f : Face)
    (O : Pillar.Orchard σ) where
  lit : r.Lit
  d : Deck U
  rate : I → Vacuum.RateCard
  W : ℝ
  paint : (f → ℝ) →ₗ[ℝ] (σ → ℝ)
  prices (β : Badges) (i : I) : Stall (r.locker i).gear O.S (raw r m i β)

variable {r : Run g.costumer T} {m : T.Records} {f : Face}

namespace Coffer

variable (b : Coffer r m U f O) (c : Cabinet r O)

abbrev period : YearPeriod r m U f O where
  lit := b.lit
  D := b.d
  c := b.rate
  b := folio r m
  booklet := ⟨fun β i => ⟨raw r m i β, ((r.actor i).chart (m i)).π β, b.prices β i⟩⟩
  W := b.W
  paint := b.paint


abbrev safeWire (a : O.Fee) (β : Badges) : Move ((folio r m).v β) :=
  fun i => (c i a (aim m i β)).sp.post (((r.actor i).chart (m i)).π β)

abbrev cut (a : O.Fee) (t : I) (β : Badges) :
    Epic.Plate _ (b.period.wallet t β).amb :=
  fun i => (c i a (aim m i β)).clip

structure Trusted : Prop where
  flat (β i) : (b.prices β i).width = 1
  good : b.period.Good
  single : f.slots.card = 1
  rank (i a w) : (r.actor i).B.rank (c i a w).sp.carrier = 1
  sal (i a w) : (r.locker i).shelf.sal (c i a w).clip
  valid : ∀ᶠ t in U.f, ∀ β, b.period.ok t β → ∀ a,
    O.Live (b.period.pigment β) a → (b.period.wallet t β).crate.Room a →
      (b.period.wallet t β).Authorized O (holders _) (b.period.pigment β) a (safeWire (m := m) c a β) ∧
      (b.period.wallet t β).crate.Full a (cut b c a t β)


private lemma post_cast {l : Gear} {X Y Z : l.N} (p : Mor X Y) (v : Spigot X) (e : Y = Z) :
    Sync Spigot (v.post (castArrow rfl e p)) (v.post p) := by
  subst Z; exact .refl

private lemma pull_cast {l : Gear} {X Y Z : l.N} (p : Mor X Y) (x : l.c.Cut Y) (e : Y = Z) :
    (l.c.ev.map (castArrow rfl e p)).pull (reseat Z x) = (l.c.ev.map p).pull x := by
  subst Z
  rw [reseat, dite_eq_left rfl]
  rfl

lemma give_sync (i : I) (A : Tokens) (a : O.Fee) (β : Badges)
    (e : (m i).tray.base A = β)
    (h : (r.years.machine m).V i A = (folio r m i).v β) :
    Sync Spigot (give c m a i A) (safeWire (m := m) c a β i) := by
  subst β
  unfold give Costume.bill Dust.Chart.bill
  erw [dite_eq_left h.symm]
  exact post_cast (l := (r.locker i).gear) _ _ _


abbrev glued (t : I) (β : Badges) (a : O.Fee) :=
  (b.period.wallet t β).pre (b.period.booklet.sticker (b.period.year t) β a)

lemma dist_glued (i : I) (A : Tokens) (a : O.Fee) (β : Badges)
    (e : (m i).tray.base A = β) (f : A.pay = β)
    (h : (r.years.machine m).V i A = (folio r m i).v β)
    (t : I) (same : b.period.year i = b.period.year t) :
    dist (c i a (Addr (m i).tray A)).clip (pricePull b.period a i A)
     = @dist ((r.locker i).gear.c.Cut (raw r m i β)) _
         (cut b c a t β i) (glued b t β a i) := by
  subst β
  suffices pricePull b.period a i A = glued b t ((m i).tray.base A) a i from by rw [this]
  unfold pricePull Costume.bill Dust.Chart.bill Custodian.Period.panel Booklet.pin
  erw [dite_eq_left h.symm]
  rw [same, f]
  exact pull_cast _ _ _


variable {b c}

lemma Trusted.insured (s : b.Trusted c) {x a} (_ : f.White x)
    (l : O.Live (b.period.annual.ink x) a) :
    b.period.Insured x a (tickets c m a) := by
  have paper := s.good.printing
  filter_upwards [s.good.ae_room l.valid, s.valid,
      b.d.epoch.eventually_iff.mp (paper.written.and paper.kit)]
    with t room valid read
  intro n hn β ok eq y tags
  have l' : O.Live (b.period.pigment β) ((n:ℝ)⁻¹ • a) := by
    unfold Custodian.Period.pigment
    rw [eq, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast,
      map_smul]
    exact l.smul s.good.sound (by positivity)
  obtain ⟨G, P, seen, clear⟩ :=
    (valid β ok _ l' (Custodian.Period.room_small (room β ok) hn)).1
  refine ⟨G, P, ?_, clear⟩
  filter_upwards [read, seen, tags] with i hr seen tags
  obtain ⟨A, sub, pay, v, sync, step, _, rfl⟩ := tags
  subst β
  rw [hr.2] at sub
  have s' := give_sync c i A ((n:ℝ)⁻¹ • a) _ (step.plain.base _)
    (hr.1.page sub step.plain)
  rwa [(sync.symm.trans s').eq]


private lemma Trusted.live (s : b.Trusted c) {x a} (w : f.White x)
    (l : O.Live (b.period.annual.ink x) a) {t β}
    (ok : b.period.ok t β) (h : x ≤ β.width) :
    O.Live (b.period.pigment β) a := by
  change O.Live (b.period.paint ((m.station U f).here x)) a at l
  rcases eq_or_ne x β.width with rfl | n
  · exact l
  have supp : f.supports β.width := by
    intro k hk
    exact Finset.sum_eq_zero fun i hi => ite_eq_right fun e =>
      hk (ok.face (Finset.mem_image.mpr ⟨i, hi, e⟩))
  have supp := supp.sub w.supports
  have diff : f.White (β.width - x) := by
    refine ⟨supp, sub_nonneg.mpr h, ?_⟩
    obtain ⟨⟨r, k⟩, ne⟩ := Function.ne_iff.mp n
    have pos : 0 < (β.width - x) (r,k) := sub_pos.mpr ((h (r,k)).lt_of_ne ne)
    have mem : (r,k) ∈ f := by_contra fun e => pos.ne' (supp _ e)
    intro j hj
    have : r ∈ f.slots := Finset.mem_image.mpr ⟨_, mem, rfl⟩
    have : j = r := Finset.card_le_one.mp s.single.le _ hj _ this
    exact this.symm ▸ ⟨k, pos⟩
  have wide := s.good.extensive diff le_rfl
  have := l.add ⟨wide, ⟨O.costs.zero_mem, fun _ => le_rfl⟩, s.good.free wide⟩ s.good.sound
  rw [add_zero, ← map_add, ← map_add, add_sub_cancel] at this
  exact this


private lemma tendsto_dist {I : Type} {U : UFrame I} {G : I → Gear} {X : Type*}
    {B : ∀ i, (G i).N} {p : Crate U G X B} {a} {E F}
    (h : p.Full a E) (k : p.Full a F) :
    Tendsto (fun i => dist (E i) (F i) / p.cash i) U.f (𝓝 0) := by
  have h₁ := k.spans _ h.pays
  have h₂ := h.spans _ k.pays
  unfold Crate.Below Crate.Limit at h₁ h₂
  have h₃ := h₁.add h₂
  simp only [add_zero, ← add_div] at h₃
  exact h₃

lemma Trusted.earned [PrintingKit] (s : b.Trusted c) :
    c.Earned b.period where
  rank := s.rank
  sal := s.sal
  insured := s.insured
  coupon {x a A} w l page wide := by
    refine tendsto_def.2 ?_
    intro N hN
    apply b.d.epoch.eventually_iff.mpr
    filter_upwards [s.good.ae_room l.valid,
      (PrintingKit.claims s.good.printing).page page, s.valid, wide,
      page.plain, b.d.epoch.eventually_iff.mp page.plain,
      s.good.imprint.alignment, b.d.epoch.fixed]
      with t room read val width pl plain align same
    let β := (A t).pay
    have ok := read.1
    have rm := room β ok
    have full := (val β ok _ (s.live w l ok (width.trans pl.lower)) rm).2
    obtain ⟨-, print, al⟩ := align β ok
    have f : (b.period.wallet t β).crate.Full a (glued b t β a) := print.full rm
    filter_upwards [tendsto_dist full f hN, al, read.2.paid, read.2.page, plain, same]
    intro i h al pay page pl same
    have k : (b.rate i).unit (A i).pay = (b.period.wallet t β).crate.cash i := by
      change _ = (b.prices β i).width * (b.prices β i).unit
      rw [s.flat, one_mul, al.2, pay]
    rw [b.dist_glued c i _ _ β ((pl.base _).trans pay) pay page t same, k]
    exact h


private lemma reseat_thick {l : Gear} {X : l.N} {p : l.c.Cut X} {t : ℝ}
    (h : Depths.D t _ ≤ p) (Y : l.N) :
    Depths.D t _ ≤ reseat Y p := by
  unfold reseat
  split
  · subst Y; exact h
  · exact le_top

lemma panel_thick (flat : ∀ β i, (b.prices β i).width = 1)
    {a : O.Fee} {t : ℝ} (h : ∀ k, a k ≤ t) (i) (A : Tokens) :
    Depths.D t _ ≤ b.period.panel a i A := by
  refine reseat_thick (l := (r.holder m).gears i) ?_ _
  have z := (b.period.wallet i A.pay).sticker_thick (holders _) h i
  nth_rw 1 [← one_mul t, ← flat A.pay i]
  exact z

end Coffer
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
