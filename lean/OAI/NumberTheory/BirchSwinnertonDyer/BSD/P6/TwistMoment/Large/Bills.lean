module
import Mathlib.NumberTheory.Harmonic.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Large.Pair

/-!
# Estimates in ℓ² and elementary sums

`Bill J v x` bounds the ℓ² norm of v on J by exp x. If the indices
are at most exp T, `Bill.collect` gives the ℓ¹ bound exp(x + T/2)
by Cauchy–Schwarz.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

namespace Large

open MeasureTheory

open scoped ComplexConjugate

def Bill (J : Finset ℕ+) (v : ℕ+ → ℂ) (x : ℝ) : Prop :=
  ∑ f ∈ J, ‖v f‖^2 ≤ rexp (2*x)

variable {J : Finset ℕ+} {v w : ℕ+ → ℂ} {x y : ℝ}

lemma exp_square (x : ℝ) : rexp (2*x) = rexp x ^ 2 := by rw [two_mul, Real.exp_add, sq]

lemma Bill.mono (h : Bill J v x) (e : x ≤ y) : Bill J v y :=
  h.trans (Real.exp_le_exp.mpr (by linarith))

lemma Bill.congr (h : Bill J v x) (e : ∀ f ∈ J, w f = v f) : Bill J w x :=
  (Finset.sum_congr rfl (fun f hf => congrArg (fun z => ‖z‖^2) (e f hf))).le.trans h

lemma Bill.dot (h : Bill J v x) (k : Bill J w y) :
    Tab (∑ f ∈ J, w f * v f) (y+x) := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul]
  rw [← sq_le_sq₀ (by positivity) (by positivity),
    Real.exp_add, mul_pow, ← exp_square, ← exp_square]
  exact (Finset.sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul k h (by positivity) (by positivity))

lemma bill (h : ∀ θ : ℕ+ → ℂ, ∀ y, Bill J θ y → Tab (∑ f ∈ J, θ f * v f) (y+x)) :
    Bill J v x := by
  let E := ∑ f ∈ J, ‖v f‖^2
  rcases le_or_gt E 0 with he|he
  · exact he.trans (by positivity)
  let y := Real.log E/2
  have e : E = rexp (2*y) := by rw [show 2*y = Real.log E by unfold y; ring, Real.exp_log he]
  have b := h (fun f => conj (v f)) y (by simpa [Bill] using e.le)
  simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum] at b
  rw [Tab, Complex.norm_of_nonneg he.le, e, Real.exp_le_exp] at b
  exact e.le.trans (Real.exp_le_exp.mpr (by linarith))

lemma Bill.add (h : Bill J v x) (k : Bill J w x) :
    Bill J (fun f => v f + w f) (Real.log 2 + x) := by
  refine bill fun θ y b => ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [add_left_comm]
  exact (h.dot b).add (k.dot b)

lemma Bill.scale (h : Bill J v x) (k : ∀ f ∈ J, Tab (w f) y) :
    Bill J (fun f => w f * v f) (y+x) := by
  rw [Bill, mul_add, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  rw [norm_mul, mul_pow, exp_square]
  gcongr
  exact k f hf

lemma Bill.subset (h : Bill J v x) {I : Finset ℕ+} (r : I ⊆ J) : Bill I v x :=
  (Finset.sum_le_sum_of_subset_of_nonneg r (fun _ _ _ => sq_nonneg _)).trans h

lemma flat (T : ℝ) (hj : ∀ f ∈ J, ht f ≤ T) (x : ℝ) (hx : ∀ f ∈ J, Tab (v f) x) :
    Bill J v (x + T/2) := by
  have c : Bill J (fun _ => 1) (T/2) := by
    rw [Bill, show 2*(T/2)=T by ring]
    simpa using card_region J id Function.injective_id.injOn hj
  simpa using c.scale hx

lemma Bill.collect (h : Bill J v x) {T : ℝ} (hj : ∀ f ∈ J, ht f ≤ T) :
    ∑ f ∈ J, ‖v f‖ ≤ rexp (T/2+x) := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun f => ‖v f‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at a
  rw [← sq_le_sq₀ (by positivity) (by positivity), Real.exp_add, mul_pow,
    ← exp_square, ← exp_square, show 2*(T/2)=T by ring]
  exact a.trans (mul_le_mul (card_region J id Function.injective_id.injOn hj)
    h (by positivity) (by positivity))

lemma bill_line {u : ℕ+ → ℂ → ℂ} {a : ℝ}
    (h : ∀ f ∈ J, Line a (u f) (v f))
    (b : ∀ z : ℂ, z.re = a → Bill J (fun f => u f z) (x - 2*wind z.im)) :
    Bill J v x := by
  refine bill fun θ y k => (Line.sum (fun f hf => (h f hf).scale (θ f))).tab _ fun z hz => ?_
  rw [add_sub_assoc]
  exact (b z hz).dot k

lemma bill_sum {α : Type*} {I : Finset α} {u : α → ℕ+ → ℂ}
    {r : α → ℝ} (h : ∑ i ∈ I, rexp (r i) ≤ rexp x)
    (c : ℝ) (b : ∀ i ∈ I, Bill J (u i) (c + r i)) :
    Bill J (fun f => ∑ i ∈ I, u i f) (c+x) := by
  refine bill fun θ y k => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Tab, ← add_assoc, Real.exp_add]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← Real.exp_add, add_assoc]
  exact (b i hi).dot k

/-! ## Elementary sums of widths -/

lemma square_tail {L : ℝ} (J : Finset ℕ+) (h : ∀ b ∈ J, L ≤ ht b) :
    ∑ b ∈ J, rexp (-2*ht b) ≤ 2 * rexp (-L) := by
  induction J using Finset.induction_on_min generalizing L with
  | empty => rw [Finset.sum_empty]; positivity
  | insert b s hb ih =>
    rw [Finset.sum_insert (fun e => lt_irrefl _ (hb _ e))]
    refine (add_le_add le_rfl (ih (L:=ht (b+1)) (fun c hc => ht_mono (hb c hc)))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (h _ (Finset.mem_insert_self ..)))) (by norm_num))
    rw [neg_mul, Real.exp_neg, two_mul (ht b), Real.exp_add, exp_ht,
      Real.exp_neg, exp_ht, Real.exp_neg, exp_ht, PNat.add_coe, Nat.cast_add]
    norm_num
    field_simp
    linarith [show 1 ≤ (b:ℝ) by exact_mod_cast b.pos]

lemma harmonic_sum {L : ℝ} (hl : 0 ≤ L) (J : Finset ℕ+) (h : ∀ b ∈ J, ht b ≤ L) :
    ∑ b ∈ J, rexp (-ht b) ≤ rexp (wind L) := by
  have g := harmonic_floor_le_one_add_log (rexp L) (Real.one_le_exp hl)
  rw [Real.log_exp, harmonic_eq_sum_Icc] at g
  push_cast at g
  rw [exp_wind, abs_of_nonneg hl]
  have p : J.image PNat.val ⊆ Finset.Icc 1 ⌊rexp L⌋₊ := by
    intro _ hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨b.pos, Nat.le_floor
      ((exp_ht b).ge.trans (Real.exp_le_exp.mpr (h b hb)))⟩
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg p
    (fun _ _ _ => by positivity)).trans g)
  rw [Finset.sum_image (show Set.InjOn PNat.val J from Subtype.val_injective.injOn)]
  simp only [Real.exp_neg, exp_ht]

/-- Part of the square-root moment bound for width b on a block
of upper log height L, omitting common factors. -/
def piece (T L : ℝ) (b : ℕ+) := (max T (L-2*ht b))/2 - ht b

def weight (T L : ℝ) := max (T/2+wind L) (L/2)

lemma gather (T : ℝ) {L : ℝ} (hl : 0 ≤ L) (J : Finset ℕ+) (h : ∀ b ∈ J, ht b ≤ L) :
    ∑ b ∈ J, rexp (piece T L b) ≤ rexp (3 + weight T L) := by
  have a (b) : rexp (piece T L b) ≤
      rexp (T/2) * rexp (-ht b) + rexp (L/2) * rexp (-2*ht b) := by
    unfold piece
    rw [← Real.exp_add, ← Real.exp_add]
    rcases max_choice T (L-2*ht b) with e|e
    · rw [e, sub_eq_add_neg]
      exact le_add_of_nonneg_right (by positivity)
    · rw [e, show (L-2*ht b)/2-ht b = L/2 + -2*ht b by ring]
      exact le_add_of_nonneg_left (by positivity)
  refine (Finset.sum_le_sum (fun b _ => a b)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (harmonic_sum hl J h) (by positivity))
    (mul_le_mul_of_nonneg_left (square_tail J (fun b _ => ht_nonneg b)) (by positivity))).trans ?_
  rw [neg_zero, Real.exp_zero, mul_one, ← Real.exp_add, Real.exp_add 3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_fee _) (by positivity))
  unfold weight
  linarith [Real.exp_le_exp.mpr (le_max_left (T/2+wind L) (L/2)),
    Real.exp_le_exp.mpr (le_max_right (T/2+wind L) (L/2))]

/-! ## Grouping by the width -/

def width (n : ℕ+) := (core_exists n).choose
def kernel (n : ℕ+) : Core := (core_exists n).choose_spec.choose

lemma peel (n : ℕ+) : n = width n ^ 2 * (kernel n).1 :=
  (core_exists n).choose_spec.choose_spec

lemma width_div {a n : ℕ+} (h : a^2 ∣ n) : a ∣ width n :=
  drop_sq (D := kernel n) (by rw [← peel]; exact h)

lemma width_ht (n : ℕ+) : 2*ht (width n) ≤ ht n := by
  have e := congrArg ht (peel n)
  simp at e
  linarith [ht_nonneg (kernel n).1]

def fiber (I : Finset ℕ+) (b : ℕ+) :=
  (I.filter (fun n => width n = b)).image fun n => (kernel n).1

lemma of_fiber {I : Finset ℕ+} {b m} (h : m ∈ fiber I b) :
    b^2*m ∈ I ∧ Squarefree m.val := by
  obtain ⟨n, h', rfl⟩ := Finset.mem_image.mp h
  obtain ⟨hn, rfl⟩ := Finset.mem_filter.mp h'
  rw [← peel]
  exact ⟨hn, (kernel n).2⟩

lemma group {M : Type*} [AddCommMonoid M] (I : Finset ℕ+) (F : ℕ+ → M) :
    ∑ n ∈ I, F n = ∑ b ∈ I.image width, ∑ m ∈ fiber I b, F (b^2*m) := by
  symm
  refine (Finset.sum_congr rfl ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem width hn) F)
  intro b _
  rw [fiber, Finset.sum_image]

  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [← (Finset.mem_filter.mp hn).2, ← peel]
  · intro x hx y hy h
    dsimp only at h
    refine (peel x).trans (Eq.trans ?_ (peel y).symm)
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, h]

end Large
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
