module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BookPrice

/-! Effective fee certificate: ambient and endpoint gap, washed and unwashed -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.OK

open CategoryTheory.Langlands

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Backdrop} {d : Place.Actual B p} {t : Timbral d}
open Filter _root_.Topology
open scoped Ac
variable {a : t.Tally l y} {ε : ℝ} (s : a.OK ε)
include s
variable {m : Cabin} (c : a.v.Deck)

lemma spot_bound (p : a.Seat) : a.spot p ∈ Set.Icc 0 a.H :=
  ⟨(s.bound p).1, le_trans (s.bound p).2 (min_le_left ..)⟩

lemma cost_le (b : a.Bid m) :
    a.fee m b * (Vesper.rindSum a.w * a.v.bill a.w) ≤ a.loss ε := by
  have q := s.fee_bounds m b
  apply (mul_le_mul_of_nonneg_left s.glitter.err q.1).trans
  exact mul_le_mul_of_nonneg_right (le_trans q.2 (min_le_right ..))
    (mul_nonneg s.nonneg a.w.mass_pos.le)

lemma offer_on (b : a.Bid m) :
    (t.scene c.band m).act.door.On (X := a.topic m c) s.pos (a.offer m c b) :=
  ((t.logged (a.host m) c a.w b).on _ s.pos).tau_push _

lemma rank_offer {b : a.Bid m} (hb : a.Takes m b) :
    rk (a.offer m c b) = a.fee m b * a.v.bill a.w := by
  obtain ⟨lo,hi⟩ := s.fee_bounds m b
  rw [offer,rk_genTail_of_le (hi.trans (min_le_left ..)),max_eq_left lo,
    (s.coupon m c hb).pay]

abbrev wash (z : c.band.Ends m.J) (q : a.Box m c) : a.Side m c :=
  rinse c.band m s.h z s.pos q

variable {b : a.Bid m}

lemma matchEP (hb : a.Takes m b) (z : c.band.Ends m.J) :
    Matched (a.EP m c z b) (s.wash c z (a.offer m c b)) (a.loss ε) := by
  have r := s.coupon m c hb
  refine (a.half m c).match_tail (D := m.V.brew fun _ => d.A) (X := a.topic m c) (v := a.v.bill a.w)
    (fun j => music d (a.host m) c a.w b j (z j))
    _ (s.due m b) (fun _ => s.spot_bound _) (r.due.mono (fun j hj => hj _))
    (s.wash c z (a.offer m c b)) ?_ s.nonneg_loss ?_
  · exact ((washer _ _ s.h z).size (s.offer_on c b)).trans (s.rank_offer c hb)
  intro pos le
  refine ⟨_,?_,(r.ep _ pos z s.h).trans (s.cost_le b)⟩
  rw [offer,genTail_of_le le]
  exact (washer _ _ s.h z).up_push (r.on _ pos) le

lemma matchAmbient (hb : a.Takes m b) :
    Matched (a.ambient m c b) (a.offer m c b) (a.loss ε) := by
  have r := s.coupon m c hb
  have f := (m.V.prodFst c.band.g).tendsto
  refine (a.both m c).match_tail (X := a.topic m c)
    (fun j => music d (a.host m) c a.w b j.1 (c.band.trim j.2))
    _ ((s.due m b).comp f) (fun _ => s.spot_bound _)
    ((f.eventually r.due).mono (fun j hj => hj _))
    _ (s.rank_offer c hb) s.nonneg_loss ?_
  intro pos le
  exact ⟨_,genTail_of_le le _,(r.ambient _ pos).trans (s.cost_le b)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tally.OK
