module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Load
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Beacon
import OAI.NumberTheory.HeckeWeil.Money

/-! The Gaussian conditions for one transcript and the resulting weight. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open Real OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory Set

variable {g n k : ℕ} {ι C : Type*}

/-- Trials: one winner for each axis; all others had specified rejection durations. -/
abbrev Bid (g : ℕ) (C : Type*) := Axis g ⊕ C

def span (time : C → Duration g n) : Bid g C → ℕ
  | .inl _ => horizon g n
  | .inr c => (time c).val

structure Packet (g n : ℕ) (ι C : Type*) extends Beacon g n ι where
  time : C → Duration g n
  route : Bid g C → Route g n ι

@[money_unfold] def pay (k : ℕ) : ℝ := η k * (1 - δ k 0.9)

/-- Lower bound before multiplying in any failure tickets. -/
def fee (g k : ℕ) (price : ℝ) := pay k ^ (g + 1) * ((1 - η k) * price)

namespace Packet

variable (P : Packet g n ι C)

structure Law (M : Model ι) (k : ℕ) (price : ℝ) : Prop
    extends P.toBeacon.Law M k price where
  trial (d) : Trial g n (P.route d).info
  coins (d) : (P.route d).Coins M (span P.time d)
  apart {d e} : d ≠ e → ∀ q ∈ ticks (span P.time e),
    (P.route e).step q ∈ (P.route d).perp M (span P.time d)
  words (d b) : P.marker b ∈ (P.route d).perp M (span P.time d)
  noise (c j) : P.score j ∈ (P.route (.inr c)).perp M (P.time c)
  signal (i) : (P.route (.inl i)).Signal M k P.toBeacon

def finish (k : ℕ) (s : Finset (Axis g)) : Set (Sample ι) :=
  P.caught ∩ ⋂ i ∈ s, (P.route (.inl i)).pass k

def withFailures (k : ℕ) (s : Finset C) : Set (Sample ι) :=
  P.finish k Finset.univ ∩ ⋂ c ∈ s, (P.route (.inr c)).fail k (P.time c)

def win (k : ℕ) [Fintype C] : Set (Sample ι) := P.withFailures k Finset.univ

lemma finish_meas {m} (k) (s : Finset (Axis g))
    (score : ∀ j, Measurable[m] (P.score j)) (marker : ∀ b, Measurable[m] (P.marker b))
    (steps : ∀ i ∈ s, ∀ q ∈ ticks (horizon g n),
      Measurable[m] ((P.route (.inl i)).step q)) :
    MeasurableSet[m] (P.finish k s) :=
  (P.caught_meas score marker).inter (.iInter fun _ =>
    .iInter fun hi => Route.pass_meas _ _ (steps _ hi))

lemma failures_meas {m} (k) (s : Finset C)
    (finish : MeasurableSet[m] (P.finish k Finset.univ))
    (steps : ∀ c ∈ s, ∀ q ∈ ticks (P.time c).val,
      Measurable[m] ((P.route (.inr c)).step q)) :
    MeasurableSet[m] (P.withFailures k s) :=
  finish.inter (.biInter s.countable_toSet fun _ hc => Route.fail_meas _ _ (steps _ hc))

section
variable [Fintype C]

lemma win_meas {m} (k)
    (score : ∀ j, Measurable[m] (P.score j)) (marker : ∀ b, Measurable[m] (P.marker b))
    (steps : ∀ d, ∀ q ∈ ticks (span P.time d),
      Measurable[m] ((P.route d).step q)) :
    MeasurableSet[m] (P.win k) :=
  P.failures_meas _ _ (P.finish_meas _ _ score marker (fun i _ => steps (.inl i)))
    (fun c _ => steps (.inr c))

variable {ω : Sample ι}

lemma win_hit (h : ω ∈ P.win k) : ω ∈ P.hit :=
  h.1.1.1

lemma win_bin (h : ω ∈ P.win k) (b) : ω ∈ P.right b :=
  mem_iInter.mp h.1.1.2 b

lemma win_pass (h : ω ∈ P.win k) (i) : ω ∈ (P.route (.inl i)).pass k :=
  mem_iInter₂.mp h.1.2 i (Finset.mem_univ _)

lemma win_fail (h : ω ∈ P.win k) (c) : ω ∈ (P.route (.inr c)).fail k (P.time c) :=
  mem_iInter₂.mp h.2 c (Finset.mem_univ _)

end

namespace Law
variable {P} {M : Model ι} {price : ℝ} (h : P.Law M k price)
include h

lemma finish (s : Finset (Axis g)) :
    pay k ^ s.card * ((1 - η k) * price) ≤ M.P.real (P.finish k s) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa [Packet.finish] using h.toLaw.start
  | @insert i s hi ih =>
    have e : P.finish k (insert i s) = (P.route (.inl i)).pass k ∩ P.finish k s := by
      rw [Packet.finish, Packet.finish, Finset.set_biInter_insert, inter_left_comm]
    rw [e, Finset.card_insert_of_notMem hi]
    have gain := (h.signal i).gain h.toLaw (A := P.finish k s) (fun _ m => m.1.1) (by
      refine P.finish_meas _ _ (fun j => observe_mem (Or.inr ⟨j, rfl⟩))
        (fun b => observe_mem (Or.inl (h.words (.inl i) b))) (fun j hj q hq => ?_)
      have ne : (Sum.inl i : Bid g C) ≠ .inl j := by
        simpa using (ne_of_mem_of_not_mem hj hi).symm
      exact observe_mem (Or.inl (h.apart ne q hq)))
    have coef : pay k + η k ^ 2 ≤ η k - 2 * η k ^ 2 := by money only [h.env.big]
    have cp : 0 ≤ pay k + η k ^ 2 := by money only [h.env.big]
    have count : s.card ≤ g + 1 := by simpa [Axis] using s.card_le_univ
    have small : T g n ^ (-20 : ℝ) ≤ η k ^ 2 * pay k ^ s.card * (1 - η k) := by
      money only [count, h.env.bank]
    have nn : 0 ≤ M.P.real (P.finish k s) := measureReal_nonneg
    rw [pow_succ]
    linear_combination gain + (mul_le_mul_of_nonneg_left ih cp) +
      (mul_le_mul_of_nonneg_right coef nn) + (mul_le_mul_of_nonneg_right small h.toLaw.nn)

lemma failures (s : Finset C) :
    M.P.real (P.withFailures k s) =
      (∏ c ∈ s, ticket g n k (P.route (.inr c)).info (P.time c)) *
      M.P.real (P.finish k Finset.univ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [withFailures]
  | @insert c s hc ih =>
    have e : P.withFailures k (insert c s) =
        (P.route (.inr c)).fail k (P.time c) ∩ P.withFailures k s := by
      rw [withFailures, withFailures, Finset.set_biInter_insert, inter_left_comm]
    have m : MeasurableSet[observe ((P.route (.inr c)).perp M (P.time c))] (P.withFailures k s) :=
      P.failures_meas _ _ (P.finish_meas _ _
        (fun j => observe_mem (h.noise c j))
        (fun b => observe_mem (h.words (.inr c) b))
        (fun i _ q hq => observe_mem
          (h.apart (show Sum.inr c ≠ .inl i by simp) q hq)))
        (fun x hx q hq => observe_mem
          (h.apart (show (Sum.inr c : Bid g C) ≠ .inr x by
            simpa using (ne_of_mem_of_not_mem hx hc).symm) q hq))
    rw [e, Finset.prod_insert hc, Route.independent_fail _ m, ih,
      (h.coins (.inr c)).failure (a := P.time c) (h.trial _), mul_assoc]

lemma weight [Fintype C] :
    Load.mass k (fun c => (P.route (.inr c)).info) P.time * fee g k price ≤
      M.P.real (P.win k) := by
  rw [win, h.failures]
  refine mul_le_mul_of_nonneg_left ?_ (Load.mass_nonneg ..)
  simpa [fee, Axis] using h.finish Finset.univ

end Law
end Packet
end OAI.NumberTheory.BSD.RADCOM.Find.Search
