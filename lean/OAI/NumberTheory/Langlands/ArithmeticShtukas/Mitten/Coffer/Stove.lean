module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Chalice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Merchant
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Firing the stove from episode data
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac



open Lander Cabinet Pillar Supply PIT Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    {σ : Type} {O : Orchard σ}
    {f : Face}

namespace Coffer
variable (b : Coffer r m U f O)

structure Stove : Prop where
  ci : U.CI
  single : f.slots.card = 1
  ground : r.Ground
  ready (i) : (r.actor i).Ready
  deep : Tendsto r.e U.f atTop
  printing : Printing (m.station U f) b.d b.rate (folio r m)
  age : r.years.Age U r.buttons (fun _ => S.clock.totalDim) b.d f m
  tray (i) : (m i).tray = b.d.tray i
  sound : ∀ᶠ i in U.f, (m i).Sound
  width (i) : r.d i = b.W
  flat (β i) : (b.prices β i).width = 1
  dim : O.dim = f.light (fun _ => S.clock.totalDim)
  orchard : O.Sound
  mix : O.native.Mixable
  free : O.Free
  debit : ¬O.credit
  extensive {x u} : f.White x → (m.station U f).here x ≤ u → O.wide (b.paint u)
  trusted : ∃ d : ℝ → ℝ, ∀ᶠ t in U.f,
    (b.period.wallet t).Trusted O (holders _) d b.period.pigment (b.period.ok t) (b.period.lag t)
  hourly : ∀ᶠ t in U.f, ∀ β, b.period.ok t β →
    ∀ᶠ i in (b.period.year t).f, (b.prices β i).unit = (b.rate i).unit β

namespace Stove
variable {b} (h : b.Stove)
include h

lemma high (t : ℝ) : ∀ᶠ i in U.f, t ≤ (r.locker i).c.W :=
  (h.deep.eventually (eventually_ge_atTop t)).mono fun i hi => hi.trans_eq (h.ground.high i).symm

lemma pos : 0 < b.W := by
  obtain ⟨i,-⟩ := h.sound.exists
  rw [← h.width i]
  exact h.ground.pos i

lemma w (i) : ((r.holder m) i).width = b.W :=
  (h.ground.width i).trans (h.width i)

lemma warm : (r.holder m).Deep U :=
  fun d => (h.high (b.W*d)).mono fun i hi => by rw [h.w]; exact hi


lemma good : b.period.Good where
  sound := h.orchard
  debit := h.debit
  free := h.free
  sleeve := .of_forall h.ground.sleeve
  printing := h.printing
  extensive := h.extensive
  trusted := h.trusted
  imprint := {
    pos := h.pos
    alignment := by
      obtain ⟨_,t⟩ := h.trusted
      filter_upwards [t,h.hourly] with i ht hr
      intro A ok
      exact ⟨⟨_,(ht.promising ok).fiscal⟩,(ht.promising ok).printable,
        (hr A ok).mono fun j hj => ⟨show (b.prices A j).width * b.W = _ from
          by rw [h.flat,one_mul]; exact (h.w j).symm, hj⟩⟩
    deep := by
      intro k hk
      exact (b.d.epoch.eventually_iff.mp (h.high k)).mono fun _ hi A _ => ⟨hk,
        hi.mono fun j hj => by
          change (b.prices A j).width * k ≤ _
          rw [h.flat,one_mul]
          exact hj⟩
  }

lemma bank : b.period.Bank where
  toGood := h.good
  slots := Finset.card_pos.mp (h.single.symm ▸ Nat.zero_lt_one)
  binding := by
    filter_upwards [h.sound] with i hi
    change ((r.actor i).chart (m i)).book.Valid (b.d.tray i).badges
    rw [← h.tray]
    exact ((h.ready i).valid _ hi).signed.book

lemma actual : r.Actual b.period :=
  ⟨h.ready,rfl,.of_forall fun i => (h.tray i).symm,h.sound⟩

omit h in
lemma mild : Mild (m.station U f) where
  pad := le_rfl
  lax _ _ s hn := Buffered.mono hn s
  union _ _ := Buffered.union

lemma lamps : ∀ᶠ i in U.f, ((r.month m).lamp i).Good :=
  .of_forall fun i => (h.ground.full i).toGood

theorem operating [PeriodKit] [SpringKit] : Operating b.period where
  bank := h.bank
  mild := mild
  one := Finset.card_eq_one.mp h.single
  mix := h.mix
  lamps := h.lamps
  squeeze := SpringKit.squeezed (h.good.warm h.warm) h.lamps mild h.mix
    (PeriodKit.sound h.good).promotes
  ground := h.ground
  actual := h.actual
  ci := h.ci
  age := h.age
  dim := h.dim
  width i := (h.width i).symm

end Stove
end Coffer

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
