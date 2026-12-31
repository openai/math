module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Round
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Pair
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.OC.SmallBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Costs

/-!
# Amplifying rounds: pairs

Independent tensor product of rounds, for both play and offers.
Each pair of played rounds has the summed price, without changing
the set of sites needed if already covering both.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

namespace Round

variable (a b : Round I R)

abbrev left := a.cap.pull (Prod.fst (β := b.L))
abbrev right := b.cap.pull (Prod.snd (α := a.L))

abbrev twin (M : a.Stocks) (M' : b.Stocks) :=
  fun j : a.T × b.T => (M j.1).tensor (M' j.2)

def both (x : Probe q.data a.L) (y : Probe q.data b.L) :=
  x.pull Prod.fst * y.pull Prod.snd

abbrev pair : Round I R where
  L := a.L × b.L
  cap := (left a b).pair (right a b)
  z := (left a b).pairSignal (right a b) a.z b.z
  g := (left a b).pairPack (right a b) a.g b.g
  cash := (a.cash.pull Prod.fst).mul (b.cash.pull Prod.snd)
  T := a.T × b.T
  ctrl l := (a.ctrl l.1, b.ctrl l.2)
  score j := a.score j.1 + b.score j.2
  Y := a.Y.pair b.Y
  stock := twin a b a.stock b.stock
  V := a.V ⊗ₚ b.V
  post l := a.post l.1 ⊗ₐ b.post l.2

lemma cash_pair :
    q.ofTrial (a.pair b).cash = both a b (q.ofTrial a.cash) (q.ofTrial b.cash) := by
  change q.ofTrial ((a.cash.pull _).mul _) = _ * _
  rw [q.ofTrial_mul, q.ofTrial_pull Prod.fst a.cash, q.ofTrial_pull Prod.snd b.cash]

lemma both_mul (x x' : Probe q.data a.L) (y y' : Probe q.data b.L) :
    both a b x y * both a b x' y' = both a b (x * x') (y * y') := by
  rw [both, both, both, Probe.pull_mul, Probe.pull_mul]
  exact mul_mul_mul_comm ..

variable {a b}

lemma pair_accept (t : Tuned I R) {z z' u v u' v'}
    (h : R.accept a.cap z u v) (k : R.accept b.cap z' u' v') :
    R.accept (a.pair b).cap ((left a b).pairSignal (right a b) z z')
      (both a b u u') (both a b v v') :=
  t.law.pair (t.law.relabel h Prod.fst) (t.law.relabel k Prod.snd)

lemma Licensed.pair (t : Tuned I R) (h : a.Licensed) (k : b.Licensed) :
    (a.pair b).Licensed := by
  obtain ⟨_, _, m⟩ := h.license
  obtain ⟨_, _, n⟩ := k.license
  have accept := pair_accept t m n
  have legal := (left a b).pairPack_legal (right a b) h.legal k.legal
  refine ⟨⟨(t.law.license accept legal).1, legal,
      fun _ => (Mat.small_admission p).tensor (h.small _) (k.small _), ?_, ?_,
      h.good.pair k.good⟩, ⟨_, _, accept⟩⟩
  · exact Sum.rec h.now k.now
  · exact Sum.rec h.later k.later

lemma Covers.pair {w} (h : a.Covers w) (k : b.Covers w) :
    (a.pair b).Covers w :=
  ⟨h.zero, ports_pair h.input k.input, ports_pair h.output k.output, h.tag.prod k.tag,
    ports_pair h.target k.target, ports_pair h.cashIn k.cashIn, ports_pair h.cashOut k.cashOut,
    h.cashTag.prod k.cashTag⟩

lemma exists_covers (a : Round I R) : ∃ w, a.Covers w := by
  classical
  have P (X : Ports C) : ∀ᶠ w : Finset (Book N) in atTop, X.On w :=
    eventually_all.mpr fun i => eventually_finset_mem_atTop _
  have T {J} (F : Tensor.Format (Book N) J) : ∀ᶠ w in atTop, F.On w :=
    (eventually_ge_atTop F.support).mono fun _ h => Tensor.Format.on_iff.mpr h
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_finset_mem_atTop ((0, 0) : Book N), P (a.cap.input.ports I.atom),
    P (a.cap.output.ports I.atom), T a.cap.tag.fmt, P a.V, P a.cash.A, P a.cash.B, T a.cash.F]
    with _ z i o t v c d f using ⟨z, i, o, t, v, c, d, f⟩

variable (t : Tuned I R)
include t

lemma pay_pair (h : a.Valid) (k : b.Valid)
    {M : a.Stocks} {M' : b.Stocks} (s : ∀ j, (M j).Small) (s' : ∀ j, (M' j).Small)
    (d d' x x') :
    (a.pair b).pay (twin a b M M') (fun j => d j.1 + d' j.2) (both a b x x') =
      both a b (a.pay M d x) (b.pay M' d' x') := by
  rw [pay, pay, pay, ← both_mul, ← both_mul]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) rfl ?_)
  · have r := h.runnable t M
    have r' := k.runnable t M'
    rw [both, q.pull_arrow r, q.pull_arrow r',
      ← q.arrow_tensor (r.pull Prod.fst) (r'.pull Prod.snd)]
    refine congrArg (q.arrow _ _) (funext fun l => ?_)
    rw [run, run, run, tMap_seq]
    exact congrArg₂ (· ≫ₐ ·) (t.inc.tensor (s _) (s' _)) rfl
  · rw [both, q.pull_score, q.pull_score, q.score_mul]

lemma price_pair [Helpers] (h : a.Valid) (k : b.Valid) :
    (a.pair b).probe.price = a.probe.price + b.probe.price := by
  have eq : (a.pair b).cap.read r (a.pair b).z (a.pair b).g =
      both a b (a.cap.read r a.z a.g) (b.cap.read r b.z b.g) :=
    ((left a b).read_pairPack (right a b) a.g b.g a.z b.z t.law.toLaw
      ⟨h.played.grade, fun _ => h.played.runs _⟩
      ⟨k.played.grade, fun _ => k.played.runs _⟩).trans
      (congrArg₂ (· * ·) (t.law.pull Prod.fst h.played) (t.law.pull Prod.snd k.played))
  rw [probe, cash_pair, eq, both_mul,
    pay_pair t h k h.small k.small a.score b.score]
  exact Probe.price_prod ..

abbrev Offer.pair (u : a.Offer) (v : b.Offer) : (a.pair b).Offer where
  z := (left a b).pairSignal (right a b) u.z v.z
  stock := twin a b u.stock v.stock
  score j := u.score j.1 + v.score j.2
  credit := both a b u.credit v.credit
  fund := both a b u.fund v.fund
  rate := u.rate + v.rate

lemma Offer.Valid.pair (h : a.Valid) (k : b.Valid) {u : a.Offer} {v : b.Offer}
    (m : u.Valid) (n : v.Valid) : (u.pair v).Valid where
  small _ := (Mat.small_admission p).tensor (m.small _) (n.small _)
  license := pair_accept t m.license n.license
  credit := by
    rw [cash_pair]
    exact mul_le_mul' (Probe.pull_mono _ m.credit) (Probe.pull_mono _ n.credit)
  price := by
    change _ ≤ (↑(u.rate + v.rate) : EReal)
    rw [pay_pair t h k m.small n.small u.score v.score u.fund v.fund, both,
      Probe.price_prod, EReal.coe_add]
    exact add_le_add m.price n.price

end Round

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
