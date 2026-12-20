module
public import OAI.NumberTheory.BSD.RADCOM.KB
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Basic.Real.Basic

/-!
# Test ring for geometric sandwich

We use arcs on a two-variable power series ring. The primary order
is order in the outer variable, and the secondary is order of its
leading coefficient. By varying secondary orders one can arrange
no cancellation in sums, so primary order is exactly the minimum.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open PowerSeries

/-- Arc ring. -/
abbrev AR := KB⟦X⟧⟦X⟧

def secOrd (x : AR) : ℕ∞ := order (constantCoeff x.divXPowOrder)

variable {x y : AR}

lemma secOrd_def (x : AR) : secOrd x = order (coeff x.order.toNat x) := by
  rw [secOrd, constantCoeff_divXPowOrder]

lemma secOrd_unit (h : IsUnit x) : secOrd x = 0 := by
  simpa [secOrd_def, order_zero_of_isUnit h] using order_zero_of_isUnit (h.map constantCoeff)

lemma secOrd_mul (x y : AR) : secOrd (x*y) = secOrd x + secOrd y := by
  rw [secOrd, divXPowOrder_mul, map_mul, order_mul]; rfl

lemma secOrd_pow (x : AR) (n : ℕ) : secOrd (x^n) = n • secOrd x := by
  rw [secOrd, divXPowOrder_pow, map_pow, order_pow]; rfl

lemma secOrd_prod {ι : Type*} (x : ι → AR) (s : Finset ι) :
    secOrd (∏ i ∈ s, x i) = ∑ i ∈ s, secOrd (x i) := by
  rw [secOrd, divXPowOrder_prod, map_prod, order_prod]; rfl

lemma ord_assoc (h : Associated x y) : x.order = y.order := by
  obtain ⟨u, rfl⟩ := h; rw [order_mul, order_zero_of_isUnit u.isUnit, add_zero]

lemma sec_assoc (h : Associated x y) : secOrd x = secOrd y := by
  obtain ⟨u, rfl⟩ := h; rw [secOrd_mul, secOrd_unit u.isUnit, add_zero]

private lemma add_lt (h : x.order < y.order) :
    (x+y).order = x.order ∧ secOrd (x+y) = secOrd x := by
  have h' := (order_add_of_order_ne x y h.ne).trans (min_eq_left h.le)
  refine ⟨h', ?_⟩
  have hy : (x.order.toNat : ℕ∞) < y.order := by
    rwa [ENat.natCast_toNat (h.trans_le le_top).ne]
  rw [secOrd_def, h', map_add, coeff_of_lt_order _ hy, add_zero, secOrd_def]

lemma ord_add (ne : secOrd x ≠ secOrd y) :
    (x+y).order = min x.order y.order ∧
      (secOrd (x+y) = secOrd x ∨ secOrd (x+y) = secOrd y) := by
  rcases lt_trichotomy x.order y.order with h | h | h
  · rw [min_eq_left h.le]
    exact ⟨(add_lt h).1, Or.inl (add_lt h).2⟩
  · rw [secOrd_def, secOrd_def, ←h] at ne
    have c := order_add_of_order_ne _ _ ne
    have m : (coeff x.order.toNat) (x+y) ≠ 0 := by
      rw [map_add, Ne, ← order_eq_top, c, min_eq_top]
      exact fun h => ne (h.1.trans h.2.symm)
    have e : (x+y).order = min x.order y.order := (min_order_le_order_add x y).antisymm'
      ((order_le _ m).trans (by rw [min_eq_left h.le]; exact ENat.natCast_toNat_le_self _))
    refine ⟨e, ?_⟩
    rw [secOrd_def, e, min_eq_left h.le, map_add, c, secOrd_def, secOrd_def, ←h]
    exact (le_total _ _).imp min_eq_left min_eq_right
  · rw [min_eq_right h.le, add_comm]
    exact ⟨(add_lt h).1, Or.inr (add_lt h).2⟩

lemma ord_total {G : Type*} [AddCommMonoid G] (f : G → AR) {p : G → Prop}
    (h : ∀ a b, p a → p b → secOrd (f a) ≠ secOrd (f b) →
      p (a+b) ∧ (f (a+b)).order = min (f a).order (f b).order ∧
        (secOrd (f (a+b)) = secOrd (f a) ∨ secOrd (f (a+b)) = secOrd (f b)))
    {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    {x : ι → G} (hx : ∀ i ∈ s, p (x i)) (inj : Set.InjOn (fun i => secOrd (f (x i))) s) :
    p (∑ i ∈ s, x i) ∧ (∀ i ∈ s, (f (∑ i ∈ s, x i)).order ≤ (f (x i)).order) ∧
      ∃ i ∈ s, secOrd (f (∑ i ∈ s, x i)) = secOrd (f (x i)) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton => simpa using hx
  | cons i s hi _ ih =>
    rw [Finset.coe_cons, Set.injOn_insert (by exact hi)] at inj
    simp only [Finset.forall_mem_cons] at hx ⊢
    obtain ⟨ps, hs, j, hj, hj'⟩ := ih hx.2 inj.1
    obtain ⟨hp,e,es⟩ := h _ _ hx.1 ps (by rw [hj']; exact fun e => inj.2 ⟨j,hj,e.symm⟩)
    rw [Finset.sum_cons, e]
    refine ⟨hp, ⟨min_le_left .., fun k hk => (min_le_right ..).trans (hs k hk)⟩, ?_⟩
    rcases es with es | es
    · exact ⟨i, by simp, es⟩
    · exact ⟨j, by simp [hj], es.trans hj'⟩

lemma ord_sum_le {ι : Type*} {s : Finset ι} {x : ι → AR}
    (inj : Set.InjOn (fun i => secOrd (x i)) s) {i} (hi : i ∈ s) :
    (∑ i ∈ s, x i).order ≤ (x i).order :=
  (ord_total id (p := fun _ => True) (fun _ _ _ _ ne => ⟨trivial, ord_add ne⟩)
    ⟨_, hi⟩ (fun _ _ => trivial) inj).2.1 _ hi

/-! Real-valued bounds on primary order. -/

def High (x : AR) (r : ℝ) : Prop := ∀ n : ℕ, x.order ≤ n → r ≤ n

def Low (x : AR) (r : ℝ) : Prop := ∃ n : ℕ, x.order ≤ n ∧ (n : ℝ) ≤ r

variable {r s : ℝ}

namespace High

lemma mono (h : High x r) (e : s ≤ r) : High x s :=
  fun n hn => e.trans (h n hn)

lemma le (h : High x r) (l : Low x s) : r ≤ s := by
  obtain ⟨_,he,h'⟩ := l
  exact (h _ he).trans h'

lemma of_order_le (h : High x r) (e : x.order ≤ y.order) : High y r :=
  fun _ hn => h _ (e.trans hn)

lemma assoc (h : High x r) (e : Associated x y) : High y r :=
  h.of_order_le (ord_assoc e).le

lemma nat {n : ℕ} (h : n ≤ x.order) : High x n := by
  intro m hm; exact_mod_cast h.trans hm

lemma nonneg : High x 0 := fun n _ => Nat.cast_nonneg n

lemma zero : High 0 r := by simp [High]

lemma add (h : High x r) (h' : High y r) : High (x+y) r :=
  fun _ hn => (min_le_iff.mp ((min_order_le_order_add x y).trans hn)).elim (h _) (h' _)

lemma sum {ι : Type*} {x : ι → AR} {t : Finset ι} (h : ∀ i ∈ t, High (x i) r) :
    High (∑ i ∈ t, x i) r := by
  induction t using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | cons i t hi ih =>
    rw [Finset.sum_cons]
    rw [Finset.forall_mem_cons] at h
    exact h.1.add (ih h.2)

lemma mul (h : High x r) (h' : High y s) : High (x*y) (r+s) := by
  intro n hn
  rw [order_mul] at hn
  unfold High at h h'
  generalize x.order = a, y.order = b at *
  cases a <;> cases b <;> try simp at hn
  exact (add_le_add (h _ le_rfl) (h' _ le_rfl)).trans (by exact_mod_cast hn)

lemma mul_right (h : High x r) (y : AR) : High (x*y) r := by
  simpa using h.mul (nonneg (x := y))

lemma mul_left (h : High x r) (y : AR) : High (y*x) r := mul_comm x y ▸ h.mul_right y

lemma pow (h : High x r) (n : ℕ) : High (x^n) (n*r) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact nonneg
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma prod {ι : Type*} {x : ι → AR} {r : ι → ℝ} {t : Finset ι}
    (h : ∀ i ∈ t, High (x i) (r i)) :
    High (∏ i ∈ t, x i) (∑ i ∈ t, r i) := by
  induction t using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact nonneg
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    rw [Finset.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

end High

namespace Low

lemma mono (h : Low x r) (e : r ≤ s) : Low x s := by
  obtain ⟨_,he,h'⟩ := h
  exact ⟨_,he,h'.trans e⟩

lemma of_order_le (h : Low x r) (e : y.order ≤ x.order) : Low y r := by
  obtain ⟨_,he,h'⟩ := h
  exact ⟨_,e.trans he,h'⟩

lemma assoc (h : Low x r) (e : Associated x y) : Low y r :=
  h.of_order_le (ord_assoc e).ge

lemma nat {n : ℕ} (h : x.order ≤ n) : Low x n := ⟨_,h,le_rfl⟩

lemma unit (h : IsUnit x) : Low x 0 := ⟨0, by simp [order_zero_of_isUnit h], by simp⟩

lemma mul (h : Low x r) (h' : Low y s) : Low (x*y) (r+s) := by
  obtain ⟨i,hi,h⟩ := h
  obtain ⟨j,hj,h'⟩ := h'
  exact ⟨i+j, by rw [order_mul, ENat.natCast_add]; exact add_le_add hi hj,
    by rw [Nat.cast_add]; exact add_le_add h h'⟩

lemma pow (h : Low x r) (n : ℕ) : Low (x^n) (n*r) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; apply unit; simp
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact ih.mul h

lemma prod {ι : Type*} {x : ι → AR} {r : ι → ℝ} {t : Finset ι}
    (h : ∀ i ∈ t, Low (x i) (r i)) :
    Low (∏ i ∈ t, x i) (∑ i ∈ t, r i) := by
  induction t using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; apply unit; simp
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    rw [Finset.forall_mem_cons] at h
    exact h.1.mul (ih h.2)

end Low

lemma High.cancel (h : High (x*y) r) (l : Low x s) : High y (r-s) := by
  intro n hn
  rw [sub_le_iff_le_add']
  exact h.le (l.mul (.nat hn))

end OAI.NumberTheory.BSD.RADCOM.Sand
