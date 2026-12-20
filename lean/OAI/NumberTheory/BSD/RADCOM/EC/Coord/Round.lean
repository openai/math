module

public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Principal
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Approx

/-! # Adelic approximation for the row constructions

Seat is simply a sector including rational place. Target values
may vary with seat and need only be integral outside finitely many
seats, not eventually zero. We put all degree adjustment / bounded
cost at archimedean places. Errors can be required strictly small
at a prescribed finite set of primes, affecting bounded cost.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.RowAux

open Real Filter
set_option autoImplicit false

abbrev Seat (F : NF) := Σ r, Sector F r

@[expose] def seat (F : NF) {r : RP} (v : Abs r) : Seat F := ⟨r,v.restr F⟩

instance (F : NF) : Nonempty (Seat F) := ⟨⟨none, Classical.ofNonempty⟩⟩

lemma seat_lift {F : NF} {r : RP} (s : Sector F r) :
    seat F s.lift = ⟨r,s⟩ := by rw [seat, AV.restr_lift]

variable (F : NF) (S : Finset Nat.Primes)

def penalty : Bill := ∑ p ∈ S, Bill.atRP (some p)

lemma penalty_over : (penalty S).Over F :=
  Bill.over_sum fun _ _ => Bill.over_atRP _

lemma penalty_deg : (penalty S).deg = S.card := by simp [penalty]

lemma penalty_none (v : Abs none) : penalty S v = 0 := by
  simp [penalty, Bill.atRP_apply]

lemma penalty_some {p} (v : Abs (some p)) :
    penalty S v = if p ∈ S then 1 else 0 := by
  simp [penalty, Bill.atRP_apply]

def fee : ℝ := (Budget.approximation F S).choose + S.card

lemma fee_nonneg : 0 ≤ fee F S :=
  add_nonneg (Budget.approximation F S).choose_spec.1 (Nat.cast_nonneg _)

variable {F S} {a : Bill} {x : Seat F → KB}

@[expose] def FinTail (x : Seat F → KB) : Prop :=
  ∀ᶠ p in cofinite, ∀ v : Abs (some p), v.abs (x (seat F v)) ≤ 1

lemma FinTail.zero : FinTail (F := F) (fun _ => 0) :=
  Eventually.of_forall fun _ _ => by simp

private lemma approxAF (ha : a.Over F) (hd : 0 ≤ a.deg)
    (hr : ∀ p ∉ S, ∀ v : Abs (some p), ∃ z ∈ F, v.abs z = exp (-a v))
    (hx : ∀ t, x t ∈ F) (ht : FinTail x) :
    ∃ y, Budget.Solution F (a + (Budget.approximation F S).choose • Bill.atRP none)
      (fun _ v => x (seat F v)) y := by
  classical
  let good (r : RP) :=
    r ≠ none ∧ ∀ v : Abs r, v.abs (x (seat F v)) ≤ exp (a v)
  have hg : ∀ᶠ r in cofinite, good r := by
    rw [RP.cofinite_iff]
    filter_upwards [ht, RP.cofinite_iff.mp a.cofinite] with p h1 h2
    exact ⟨by simp, fun v => by simpa [h2] using h1 v⟩
  let f r (v : Abs r) := if good r then 0 else x (seat F v)
  have tgt : Budget.Target F f := {
    mem := fun _ => by dsimp [f]; split <;> simp [hx]
    eq := fun h => by simp [f, seat, h]
    tail := hg.mono fun _ h _ => ite_eq_left h
  }
  obtain ⟨y,hy,ne,h⟩ := (Budget.approximation F S).choose_spec.2 a ha hd hr f tgt
  refine ⟨y,hy,ne,fun {r} v => ?_⟩
  specialize h v
  dsimp only [f] at h
  split at h
  · rename_i g
    cases r with
    | none => exact (g.1 rfl).elim
    | some p =>
      rw [sub_zero] at h
      rw [sub_eq_add_neg]
      refine (v.nonarch ..).trans (max_le h ?_)
      simpa [Bill.atRP_apply] using g.2 v
  · exact h

@[expose] def Realizable (F : NF) (a : Bill) (p : Nat.Primes) : Prop :=
  ∀ v : Abs (some p), ∃ z ∈ F, v.abs z = exp (a v)

/-- Compensation by degree at infinity, arbitrary support away from
the fixed exceptional set if exactly achievable there. -/
theorem approx (ha : a.Over F) (hr : ∀ p ∉ S, Realizable F a p)
    (hx : ∀ t, x t ∈ F) (ht : FinTail x) :
    ∃ y ∈ F, y ≠ 0 ∧
      (∀ p (v : Abs (some p)), v.abs (y - x (seat F v)) ≤ exp (a v)) ∧
      (∀ p ∈ S, ∀ v : Abs (some p), v.abs (y - x (seat F v)) < exp (a v)) ∧
      (∀ v : Abs none, v.abs (y - x (seat F v)) ≤ exp (a v - a.deg + fee F S)) := by
  let b := (a - penalty S) + (S.card - a.deg) • Bill.atRP none
  have hb : b.Over F := (ha.sub (penalty_over ..)).add ((Bill.over_atRP _).smul _)
  obtain ⟨y,hy,ne,h⟩ := approxAF (S := S) hb
    (by simp [b, penalty_deg])
    (fun p hp v => by
      obtain ⟨z,hz,e⟩ := hr p hp v
      refine ⟨z⁻¹, inv_mem hz, ?_⟩
      simp [b, Bill.atRP_apply, penalty_some, hp, e, exp_neg])
    hx ht
  have hf (p) (v : Abs (some p)) :
      v.abs (y - x (seat F v)) ≤ exp (a v - if p ∈ S then 1 else 0) := by
    simpa [b, Bill.atRP_apply, penalty_some] using h v
  refine ⟨y,hy,ne,fun p v => (hf p v).trans ?_,
    fun p hp v => (hf p v).trans_lt ?_, fun v => (h v).trans_eq ?_⟩
  · simp only [exp_le_exp, sub_le_self_iff]; split <;> simp
  · simp [hp]
  · simp [b, penalty_none, fee]
    ring

theorem approx0 (S : Finset Nat.Primes) (hx : ∀ t, x t ∈ F) (ht : FinTail x) :
    ∃ y ∈ F,
      (∀ p (v : Abs (some p)), v.abs (y - x (seat F v)) ≤ 1) ∧
      (∀ p ∈ S, ∀ v : Abs (some p), v.abs (y - x (seat F v)) < 1) ∧
      (∀ v : Abs none, v.abs (y - x (seat F v)) ≤ exp (fee F S)) := by
  obtain ⟨y,hy,-,h⟩ := approx (S := S) Bill.over_zero
    (fun _ _ _ => ⟨1,one_mem _,by simp⟩) hx ht
  exact ⟨y, hy, by simpa using h⟩

/-- Exact finite value at realizable primes in S. -/
theorem realize (ha : a.Over F) (hr : ∀ p ∉ S, Realizable F a p) :
    ∃ y ∈ F, y ≠ 0 ∧
      (∀ p (v : Abs (some p)), v.abs y ≤ exp (a v)) ∧
      (∀ p ∈ S, Realizable F a p → ∀ v : Abs (some p), v.abs y = exp (a v)) ∧
      (∀ v : Abs none, v.abs y ≤ exp (a v - a.deg + fee F S)) := by
  have loc (p) (w : Sector F (some p)) :
      ∃ z ∈ F, ∀ v : Abs (some p), v.restr F = w →
        v.abs z ≤ exp (a v) ∧ (Realizable F a p → v.abs z = exp (a v)) := by
    by_cases h : Realizable F a p
    · obtain ⟨z,hz,e⟩ := h w.lift
      refine ⟨z,hz, fun v hv => ?_⟩
      have hrest : v.restr F = w.lift.restr F := by simp [hv]
      rw [AV.restr_eq_iff.mp hrest _ hz, e, ha.restr hrest]
      exact ⟨le_rfl, fun _ => rfl⟩
    · exact ⟨0,zero_mem _,fun _ _ => ⟨by rw [map_zero]; exact exp_nonneg _, fun h' => (h h').elim⟩⟩
  choose z hz ez using loc
  let x : Seat F → KB
    | ⟨none,_⟩ => 0
    | ⟨some p,w⟩ => z p w
  have hx : ∀ t, x t ∈ F
    | ⟨none,_⟩ => zero_mem _
    | ⟨some p,w⟩ => hz p w
  have ht : FinTail x := by
    filter_upwards [RP.cofinite_iff.mp a.cofinite] with p hp v
    simpa [x, seat, hp] using (ez p _ v rfl).1
  obtain ⟨y,hy,ne,hf,hs,hi⟩ := approx ha hr hx ht
  refine ⟨y,hy,ne,?_,?_,fun v => by simpa [x,seat] using hi v⟩
  · intro p v
    rw [← sub_add_cancel y (x (seat F v))]
    exact (v.nonarch ..).trans (max_le (hf p v) (ez p _ v rfl).1)
  · intro p hp h v
    have e : v.abs (x (seat F v)) = exp (a v) := (ez p _ v rfl).2 h
    rw [← sub_add_cancel y (x (seat F v)),
      v.nonarch.add_eq_right_of_lt v.abs.map_neg ((hs p hp v).trans_eq e.symm), e]

variable {p : Nat.Primes}

lemma abs_mul_le_one (v : Abs (some p)) {a b : KB} (ha : v.abs a ≤ 1) (hb : v.abs b ≤ 1) :
    v.abs (a*b) ≤ 1 := by
  rw [map_mul]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ha (v.abs.nonneg _) hb

lemma abs_sum_le (v : Abs (some p)) {ι : Type*} (s : Finset ι) {f : ι → KB} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ i ∈ s, v.abs (f i) ≤ B) :
    v.abs (∑ i ∈ s, f i) ≤ B := by
  simpa using v.sum_le s hb h

lemma abs_sum_lt (v : Abs (some p)) {ι : Type*} (s : Finset ι) {f : ι → KB} {B : ℝ}
    (hb : 0 < B) (h : ∀ i ∈ s, v.abs (f i) < B) :
    v.abs (∑ i ∈ s, f i) < B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (v.nonarch ..).trans_lt (max_lt (h i (by simp))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

namespace FinTail

lemma const (z : KB) : FinTail (F := F) (fun _ => z) := by
  by_cases hz : z = 0
  · exact hz ▸ FinTail.zero
  filter_upwards [RP.cofinite_iff.mp (Bill.cofinite_log_abs z)] with p hp v
  rw [← exp_log (v.abs.pos hz), hp, exp_zero]

lemma of_all (hx : ∀ p (v : Abs (some p)), v.abs (x (seat F v)) ≤ 1) : FinTail x :=
  Eventually.of_forall hx

lemma mul {y : Seat F → KB} (hx : FinTail x) (hy : FinTail y) :
    FinTail (fun t => x t * y t) := by
  filter_upwards [hx,hy] with p hp hq v
  exact abs_mul_le_one v (hp v) (hq v)

lemma sub {y : Seat F → KB} (hx : FinTail x) (hy : FinTail y) :
    FinTail (fun t => x t - y t) := by
  filter_upwards [hx,hy] with p hp hq v
  rw [sub_eq_add_neg]
  exact (v.nonarch ..).trans (max_le (hp v) (by simpa using hq v))

lemma sum {ι : Type*} [Fintype ι] {f : ι → Seat F → KB}
    (hx : ∀ i, FinTail (f i)) : FinTail (fun t => ∑ i, f i t) := by
  filter_upwards [eventually_all.mpr hx] with p hp v
  exact abs_sum_le v _ zero_le_one (fun i _ => hp i v)

end FinTail
end OAI.NumberTheory.BSD.RADCOM.Curve.RowAux
