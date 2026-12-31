module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Ward
public import OAI.NumberTheory.Langlands.LatticeModifications.YearTill
import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Salary.Margin

/-!
# Presenting sales as reliable reels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open PIT Supply Emission Lander Teller Wall
open Cabinet
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I}
    {r : Run g.costumer T} {m : T.Records}
    {σ : Type} {O : Pillar.Orchard σ}
    {f : Face} {q : YearPeriod r m U f O}

namespace Cabinet

variable {D : Type} [AddCommGroup D]

def reel (c : Cabinet r O) (m : T.Records) (fee : D →+ O.Fee) :
    Reel (r.years.machine m) D :=
  ⟨fun _ b i A v => v = give c m (fee b) i A⟩

variable [Module ℚ D] {fee : D →+ O.Fee} {c : Cabinet r O}

lemma Earned.knits (h : Earned c q) (x b) :
    (reel c m fee).Knits (m.station U f) x b := by
  intro t ht y hy
  filter_upwards [hy.steps, hy.width] with i s w
  exact ⟨_, s, w, h.give_rank _ _ _, rfl⟩

lemma Earned.finances (h : Earned c q) {x b} (w : f.White x)
    (l : O.Live (q.annual.ink x) (fee b)) :
    q.Finances fee (reel c m fee) x b := by
  have e : Period.tickets (reel c m fee) x b = tickets c m (fee b) := by
    funext n
    unfold Period.tickets reel tickets
    simp only [map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_natCast]
    rfl
  rw [Period.Finances,e]
  exact h.insured w l


variable {R : Roster} {H : Wall.Shape R} {Q : Counter H f}
    {a : Period.Till (m.station U f) (r.month m) (r.holder m) Q}

theorem Earned.capital [Period.TillKit] (ok : a.Opened)
    {c : Cabinet r a.O} (h : Earned c a.era) :
    a.deposit.Capital (reel c m a.fee) := by
  have v := Period.TillKit.active ok
  intro x b hb
  refine ⟨?_, h.knits x b⟩
  have fnd {x b} (l : Q.ledger.live x b) :
      f.White x ∧ a.O.Live (a.era.annual.ink x) (a.fee b) :=
    ⟨(v.posted.heading.bright l).1, v.posted.live l le_rfl⟩
  refine v.reserve.reliable (fnd hb).1 (fnd hb).2 fun t ht => ?_
  have g := fnd (v.posted.ledger.live_smul ht hb)
  exact h.finances g.1 g.2

end Cabinet


variable {R : Roster} {H : Wall.Shape R} {Q : Counter H f}

abbrev Radiation (r : Run g.costumer T) (m : T.Records) :=
  ℝ → Sun (r.years.machine m)

def Radiant {r : Run g.costumer T} {m : T.Records} (s : Radiation r m) : Prop :=
  ∀ t, 0 < t → ∀ i Z, (s t).acts (r.month m) i Z = ((r.pay i).alpha t).app _

abbrev cashier (q : YearPeriod r m U f O) (p : O.Prices Q)
    (s : Radiation r m) : Period.Till (m.station U f) (r.month m) (r.holder m) Q :=
  ⟨_, _, q, p, s⟩

/-- A paid era at the indicated width. -/
structure Operating (q : YearPeriod r m U f O) : Prop where
  bank : q.Bank
  mild : Pillar.Mild (m.station U f)
  one : (m.station U f).F.HasOneSlot
  mix : O.native.Mixable
  lamps : ∀ᶠ i in U.f, ((r.month m).lamp i).Good
  squeeze : q.annual.Squeezed
  ground : r.Ground
  actual : r.Actual q
  ci : U.CI
  age : r.years.Age U r.buttons (fun _ => S.clock.totalDim) q.D f m
  dim : O.dim = f.light (fun _ => S.clock.totalDim)
  width (i) : q.W = r.d i


theorem Operating.registered (ok : Operating q) (h : Q.Healthy)
    {p : O.Prices Q} (tiled : p.Tiler)
    (align : ∀ u, q.paint u = p.pigment u)
    {s : Radiation r m} (rad : Radiant s) :
    r.Registered (cashier q p s) (fun _ => S.clock.totalDim) where
  ground := ok.ground
  actual := ok.actual
  ci := ok.ci
  age := ⟨_, ok.age⟩
  dim := ok.dim
  opened := {
    bank := ok.bank
    mild := ok.mild
    one := ok.one
    healthy := h
    tiler := tiled
    paint := align
    mix := ok.mix
    lamps := ok.lamps
    squeeze := ok.squeeze
    acts := by
      intro t ht i X
      change (s t).acts (r.month m) i X = ((r.pay i).alpha ((r.pay i).width * (t / q.W))).app _
      rw [ok.ground.width, ok.width i, mul_div_cancel₀ _ (ok.ground.pos i).ne']
      exact rad _ ht _ _
  }


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
