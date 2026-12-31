module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Regular
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Request

/-!
# Twist tests: budgets and literal boxes

Polynomial price ledger and index bookkeeping.
The expansion premiums on twisting polynomials enable us to construct
separating tests without ever leaving the root deck.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

variable {μ : Type}

def premium (f : Poly μ) : ℝ :=
  h f + f.totalDegree * Real.log 2 + Real.log (1 + 2 * Nat.card μ)

theorem le_premium (f : Poly μ) : h f ≤ premium f :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))).trans
    (le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))

/-- Scalar price a multiset of twists accumulates. -/
def bill (price : Poly μ → ℝ) (t : Tw μ) : ℝ :=
  (t.map (fun g => g.r * price g.f)).sum

def rise (t : Tw μ) (i : μ) : ℝ := bill (fun f => width f i) t

/-- An inexpensive context pad is not enough for expanding polynomial powers
in jet certificates; pad by the premium instead. -/
def pad (t : Tw μ) : Base μ :=
  fee (bill premium t) (rise t)

/-- Context of an entire deck. -/
def root (m : Pin) (a : μ → ℝ) : Base μ :=
  (m, fun i => (a i, 0))

def Fit (m : Pin) (a : μ → ℝ) (p : Base μ) (t : Tw μ) : Prop :=
  p + pad t ≤ root m a

def lo (p : Base μ) (i : μ) : ℝ := -(p.2 i).2
def hi (p : Base μ) (i : μ) : ℝ := (p.2 i).1

def bare (u : Ultrafilter ℕ) (p : Base μ) (F : GField) : Word μ u :=
  book u F p.1 (lo p) (hi p)

def copies (n : ℕ) (r : ℚ) : ℕ :=
  ⌊(n.factorial : ℝ) * r⌋₊

/-- Twist multiplier at index n. The factorial scaling makes all the powers
exact for large n. -/
def rope (n : ℕ) (t : Tw μ) : Poly μ :=
  (t.map fun g => g.f ^ copies n g.r).prod

def twist (u : Ultrafilter ℕ) (t : Tw μ) : Raw μ u :=
  ↑(fun n => rope n t)

/-- Literal twist box. -/
def parcel (u : Ultrafilter ℕ) (p : Base μ) (t : Tw μ) (F : GField) : Word μ u :=
  times (twist u t) (bare u p F)

variable {m : Pin} {a : μ → ℝ} {p : Base μ} {t : Tw μ}
variable {u : Ultrafilter ℕ} {F : GField}

lemma bill_zero (price : Poly μ → ℝ) : bill price 0 = 0 := by simp [bill]

lemma bill_add (price : Poly μ → ℝ) (t t' : Tw μ) : bill price (t + t') = bill price t + bill price t' := by
  simp [bill]

lemma bill_cons (price : Poly μ → ℝ) (g : Factor μ) (t : Tw μ) :
    bill price (g ::ₘ t) = g.r * price g.f + bill price t := by simp [bill]

lemma bill_atom (price : Poly μ → ℝ) {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r) :
    bill price (atom f r) = r * price f := by simp [bill, atom_eq hf hr]

lemma ratio_nonneg (g : Factor μ) : (0 : ℝ) ≤ g.r := by exact_mod_cast g.nonneg

lemma bill_nonneg {price : Poly μ → ℝ} (hn : ∀ f, 0 ≤ price f) (t : Tw μ) :
    0 ≤ bill price t := by
  induction t using Multiset.induction_on with
  | empty => rw [bill_zero]
  | cons g t ih =>
    rw [bill_cons]
    exact add_nonneg (mul_nonneg (ratio_nonneg _) (hn _)) ih

lemma bill_mono {price price' : Poly μ → ℝ} (hn : price ≤ price') (t : Tw μ) :
    bill price t ≤ bill price' t := by
  induction t using Multiset.induction_on with
  | empty => rw [bill_zero, bill_zero]
  | cons g t ih =>
    rw [bill_cons, bill_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (hn _) (ratio_nonneg _)) ih

lemma rise_zero : rise (0 : Tw μ) = 0 := funext fun _ => bill_zero _

lemma pad_zero : pad (0 : Tw μ) = 0 := by rw [pad, rise_zero, bill_zero, fee_zero]

lemma cost_eq (t : Tw μ) : cost t = fee (bill h t) (rise t) := by
  induction t using Multiset.induction_on with
  | empty => rw [bill_zero, rise_zero, fee_zero]; simp [cost]
  | cons g t ih =>
    rw [show cost (g ::ₘ t) = charge g.f g.r + cost t by simp [cost]]
    rw [ih, charge, ← fee_add, bill_cons]
    exact congrArg _ (funext fun i => (bill_cons (fun f => width f i) g t).symm)

lemma cost_le_pad (t : Tw μ) : cost t ≤ pad t := by
  rw [cost_eq]
  exact fee_mono (bill_mono le_premium t) le_rfl

lemma cost_nonneg (t : Tw μ) : 0 ≤ cost t := by
  rw [cost_eq]
  exact fee_nonneg (bill_nonneg h_nonneg t) fun i => bill_nonneg (fun f => width_nonneg f i) t

lemma fit_zero : Fit m a p 0 ↔ p ≤ root m a := by rw [Fit, pad_zero, add_zero]

lemma Fit.cost (hf : Fit m a p t) : p + Twist.cost t ≤ root m a :=
  (add_le_add le_rfl (cost_le_pad t)).trans hf

lemma Fit.le (hf : Fit m a p t) : p ≤ root m a :=
  (le_add_of_nonneg_right (cost_nonneg t)).trans hf.cost

lemma Fit.lo (hf : Fit m a p t) : 0 ≤ Turn.lo p :=
  fun i => neg_nonneg_of_nonpos (hf.le.2 i).2

lemma Fit.hi (hf : Fit m a p t) : Turn.hi p + rise t ≤ a :=
  fun i => (hf.2 i).1

lemma bare_root (u : Ultrafilter ℕ) (m : Pin) (a : μ → ℝ) (F : GField) :
    bare u (root m a) F = deck u F m a := by
  rw [bare, show lo (root m a) = 0 from funext fun _ => neg_zero]
  rfl

lemma copies_cast {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ n in atTop, (copies n r : ℝ) = n.factorial * (r : ℝ) := by
  filter_upwards [eventually_ge_atTop r.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial r.den_pos hn
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have h : n.factorial * (r : ℝ) = ↑(k * r.num.toNat) := by
    rw [Rat.cast_def,hk,Nat.cast_mul,Nat.cast_mul,show (r.num.toNat:ℝ) = (r.num:ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)]
    field_simp
  rw [copies,h,Nat.floor_natCast]

def GoodIndex (n : ℕ) (t : Tw μ) : Prop :=
  ∀ g ∈ t, (copies n g.r : ℝ) = n.factorial * (g.r : ℝ)

lemma eventually_goodIndex (t : Tw μ) : ∀ᶠ n in atTop, GoodIndex n t := by
  classical
  filter_upwards [(eventually_all_finset t.toFinset).mpr (fun g _ => copies_cast g.nonneg)] with n hn g hg
  exact hn g (by simpa using hg)

lemma rope_zero (n : ℕ) : rope n (0 : Tw μ) = 1 := by simp [rope]

lemma rope_cons (n : ℕ) (g : Factor μ) (t : Tw μ) :
    rope n (g ::ₘ t) = g.f ^ copies n g.r * rope n t := by simp [rope]

lemma rope_ne (n : ℕ) (t : Tw μ) : rope n t ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty => rw [rope_zero]; exact one_ne_zero
  | cons g t ih => rw [rope_cons]; exact mul_ne_zero (pow_ne_zero _ g.good.2) ih

lemma twist_ne (u : Ultrafilter ℕ) (t : Tw μ) : twist u t ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := (Germ.coe_eq.mp h).exists
  exact rope_ne n t hn

lemma twist_zero (u : Ultrafilter ℕ) : twist u (0 : Tw μ) = 1 := by
  simp_rw [twist, rope_zero]
  rfl

lemma twist_add (u : Ultrafilter ℕ) (t t' : Tw μ) :
    twist u (t+t') = twist u t * twist u t' := by
  simp_rw [twist, rope, Multiset.map_add, Multiset.prod_add]
  rfl

lemma twist_regular [Finite μ] [RegularAPI] (hu : (u : Filter ℕ) ≤ atTop) (t : Tw μ) :
    Regular (twist u t) := by
  induction t using Multiset.induction_on with
  | empty => rw [twist_zero]; exact regular_one hu
  | cons g t ih =>
    simp_rw [twist, rope_cons]
    exact Regular.mul (regular_pow hu g.f g.good.2 (fun n => copies n g.r)
      ⟨g.r, ((copies_cast g.nonneg).filter_mono hu).mono fun n hn => by rw [hn, mul_comm]⟩) ih

lemma bare_mono {q : Base μ} (h : p ≤ q) : bare u p F ≤ bare u q F :=
  book_mono h.1 (fun i => neg_le_neg (h.2 i).2) (fun i => (h.2 i).1)

lemma parcel_mono {q : Base μ} (h : p ≤ q) : parcel u p t F ≤ parcel u q t F :=
  times_mono _ (bare_mono h)

lemma parcel_zero : parcel u p 0 F = bare u p F := by
  rw [parcel,twist_zero,times_one]

lemma parcel_inf {q : Base μ} :
    parcel u (p ⊓ q) t F = parcel u p t F ⊓ parcel u q t F := by
  simp only [parcel, ← times_inf (twist_ne u t), bare, book_inf]
  rw [show lo (p ⊓ q) = lo p ⊔ lo q from funext fun _ => neg_inf ..]
  rfl

lemma breadth_hi (hl : 0 ≤ lo p) : breadth (lo p) (hi p) = bandVol p.2 := by
  refine finprod_congr fun i => ?_
  rw [max_eq_left (show 0 ≤ lo p i from hl i)]
  simp [hi,lo]

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
