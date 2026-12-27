module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Mass
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

variable {C : Type*} [Category* C] [Abelian C]

/-- A finite list of nested thresholds. -/
structure Stair (n : ℕ) (X : C) where
  cut : ℕ → Subobject X
  top : cut 0 = ⊤
  bot : cut (n+1) = ⊥
  step (i : ℕ) : cut (i+1) ≤ cut i

namespace Stair

variable {n : ℕ} {X Y : C} (F : Stair n X) (T : Subobject X)

instance : CoeFun (Stair n X) (fun _ => ℕ → Subobject X) := ⟨cut⟩

attribute [simp] top bot

def start (X : C) : Stair 0 X where
  cut i := if i = 0 then ⊤ else ⊥
  top := by simp
  bot := by simp
  step i := by simp

lemma start_apply (i) : start X i = if i = 0 then ⊤ else ⊥ := rfl

variable {ι : Type} [Fintype ι]

def multi (r : Rows ι Y X) : Stair n Y where
  cut i := r.cut (F i)
  top := by simp
  bot := by simp
  step i := r.cut_mono (F.step i)

@[simp]
lemma multi_apply (r : Rows ι Y X) (i : ℕ) : F.multi r i = r.cut (F i) := rfl

lemma anti : Antitone F.cut := antitone_nat_of_succ_le F.step

lemma later {i : ℕ} (h : n < i) : F i = ⊥ :=
  le_bot_iff.mp ((F.anti h).trans_eq F.bot)

/-- Insert a test; compare with each positive threshold successively,
keeping the sum and passing the intersection along. -/
def test : Stair (n+1) X where
  cut
    | 0 => ⊤
    | i+1 => F (i+1) ⊔ (F i ⊓ T)
  top := rfl
  bot := by simp [F.later (i := n+1+1) (by omega)]
  step
    | 0 => le_top
    | i+1 => sup_le_sup (F.step _) (inf_le_inf_right _ (F.step _))

lemma test_succ (i) : F.test T (i+1) = F (i+1) ⊔ (F i ⊓ T) := rfl

lemma meet (i) : F (i+1) ⊓ (F i ⊓ T) = F (i+1) ⊓ T := by
  rw [← inf_assoc, inf_eq_left.mpr (F.step i)]

/-- Sum a statistic over positive thresholds. -/
def total (f : Subobject X → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f (F (i+1))

@[simp] lemma total_start (f : Subobject X → ℝ) : (start X).total f = 0 := by simp [total]

lemma total_multi (r : Rows ι Y X) (f : Subobject X → ℝ) (g : Subobject Y → ℝ)
    (h : ∀ A, g (r.cut A) = Fintype.card ι * f A) :
    (F.multi r).total g = Fintype.card ι * F.total f := by
  simp only [total, multi_apply, h, Finset.mul_sum]

lemma band_le (f : ℕ → ℝ) (h : ∀ A, 0 ≤ f A) {j m : ℕ}
    (hj : 0 < j) (hn : j+m ≤ n+1) :
    ∑ i ∈ Finset.range m, f (j+i) ≤ ∑ i ∈ Finset.range n, f (i+1) := by
  let g (i : ℕ) := f (i+1)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  calc
    _ ≤ ∑ i ∈ Finset.range (j+m), g i := by
      rw [Finset.sum_range_add]
      refine le_add_of_nonneg_of_le (Finset.sum_nonneg (fun _ _ => h _)) ?_
      simp only [g,Nat.succ_add]
      exact le_rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => h _)

/-- Charge with a second price for whatever cut is passed on. -/
lemma charge (f g : Subobject X → ℝ) (hg : ∀ A, f A ≤ g A)
    (d : ℝ) (h : ∀ i,
      let A := F (i+1); let B := F i ⊓ T
      g (A ⊓ B) + f (A ⊔ B) ≤ f A + g B + d) :
    (F.test T).total f ≤ F.total f + g T + n * d := by
  have he (i) : f (F.test T (i+1)) ≤
      f (F (i+1)) + (g (F i ⊓ T) - g (F (i+1) ⊓ T)) + d := by
    specialize h i
    dsimp only at h
    rw [meet] at h
    rw [test_succ]
    linarith
  unfold total
  rw [Finset.sum_range_succ, test_succ, bot, bot_sup_eq]
  refine (add_le_add (Finset.sum_le_sum (fun _ _ => he _)) (hg _)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun i => g (F i ⊓ T)), top, top_inf_eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ## Score laws -/

/-- Expectation of a payoff on `{0,...,n}` for the measure whose tails
are given by `f`. -/
def pay (f : Subobject X → ℝ) (g : ℕ → ℝ) : ℝ :=
  f ⊤ * g 0 + ∑ i ∈ Finset.range n, f (F (i+1)) * (g (i+1)-g i)

variable (f : Subobject X → ℝ)

lemma pay_start (g : ℕ → ℝ) : (start X).pay f g = f ⊤ * g 0 := by simp [pay]

lemma pay_self : F.pay f (fun i => i) = F.total f := by simp [pay, total]

lemma pay_const (c : ℝ) : F.pay f (fun _ => c) = f ⊤ * c := by simp [pay]

lemma pay_step {k : ℕ} (hk : k ≤ n) :
    F.pay f (fun i => if k ≤ i then 1 else 0) = f (F k) := by
  cases k with
  | zero => simp [pay_const]
  | succ k =>
    rw [pay, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
    · simp
    · intro i _ h
      split_ifs <;> first | omega | simp

lemma pay_add (g g' : ℕ → ℝ) :
    F.pay f (fun i => g i + g' i) = F.pay f g + F.pay f g' := by
  unfold pay
  simp only [add_sub_add_comm, mul_add, Finset.sum_add_distrib]; ring

lemma pay_sub (g g' : ℕ → ℝ) :
    F.pay f (fun i => g i - g' i) = F.pay f g - F.pay f g' := by
  rw [eq_sub_iff_add_eq, ← pay_add]; simp

lemma pay_mul (c : ℝ) (g : ℕ → ℝ) :
    F.pay f (fun i => c * g i) = c * F.pay f g := by
  rw [pay, pay, mul_add, Finset.mul_sum]; congr 1
  · ring
  · exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Summation by parts, for measures with zero bottom mass. -/
lemma pay_atoms (hz : f ⊥ = 0) (g : ℕ → ℝ) :
    F.pay f g = ∑ i ∈ Finset.range (n+1), (f (F i) - f (F (i+1))) * g i := by
  simp only [pay, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  rw [top, bot, hz]
  ring

lemma pay_mono (hz : f ⊥ = 0) (hf : Monotone f) {g g' : ℕ → ℝ} (h : ∀ i, g i ≤ g' i) :
    F.pay f g ≤ F.pay f g' := by
  rw [pay_atoms _ _ hz, pay_atoms _ _ hz]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr (hf (F.step i))))

/-- Stochastic domination. -/
lemma pay_dom (G : Stair n Y) (m : Subobject Y → ℝ) (p : ℝ)
    (h : ∀ i, f (F i) ≤ p * m (G i)) (g : ℕ → ℝ) (h0 : 0 ≤ g 0) (hg : Monotone g) :
    F.pay f g ≤ p * G.pay m g := by
  rw [pay, pay, ← F.top]
  refine (add_le_add (mul_le_mul_of_nonneg_right (h 0) h0)
    (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (h _)
      (sub_nonneg.mpr (hg (Nat.le_succ i)))))).trans_eq ?_
  simp only [top, mul_assoc, ← Finset.mul_sum, ← mul_add]

variable {m : Mass C}

lemma pay_le (hx : m.Finite X) {g g' : ℕ → ℝ} (h : ∀ i, g i ≤ g' i) :
    F.pay m.size g ≤ F.pay m.size g' :=
  F.pay_mono _ m.size_bot hx.size_mono h

lemma pay_nonneg (hx : m.Finite X) (g : ℕ → ℝ) (h : ∀ i, 0 ≤ g i) :
    0 ≤ F.pay m.size g := by
  simpa [pay_const] using F.pay_le hx h

lemma pay_multi (m : Mass C) (r : Rows ι Y X) (g : ℕ → ℝ) :
    (F.multi r).pay m.size g = Fintype.card ι * F.pay m.size g := by
  simp only [pay, m.size_top, m.rows r, multi_apply, m.size_cut, mul_assoc, ← Finset.mul_sum]
  ring

lemma mass_multi (m : Mass C) (r : Rows ι Y X) :
    (F.multi r).total m.size = Fintype.card ι * F.total m.size :=
  F.total_multi r _ _ (m.size_cut r)

/-- Score-law update. -/
lemma pay_test (hx : m.Finite X) (g : ℕ → ℝ) :
    (F.test T).pay m.size g = F.pay m.size g +
      F.pay (fun A => m.size (A ⊓ T)) (fun i => g (i+1)-g i) := by
  have e (i) : m.size (F.test T (i+1)) =
      m.size (F (i+1)) + (m.size (F i ⊓ T) - m.size (F (i+1) ⊓ T)) := by
    have := hx.size_modular (F (i+1)) (F i ⊓ T)
    rw [meet] at this
    rw [test_succ]
    linarith
  rw [pay, pay, pay_atoms _ _ (by simp)]
  simp_rw [e, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ, bot, Mass.size_bot, zero_mul]
  ring

lemma mass_test (hx : m.Finite X) :
    (F.test T).total m.size = F.total m.size + m.size T := by
  rw [← pay_self, pay_test _ _ hx, pay_self]; simp [pay_const]

variable {μ : ℝ}

/-! ## Chernoff estimates -/

open Real

/-- Subgaussian upper control at center μ. -/
def Light (m : Mass C) (μ : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 →
    F.pay m.size (fun i => exp (t*i)) ≤ m X * exp (t * (μ + t*n))

lemma light_start (m : Mass C) : (start X).Light m 0 := by
  intro t _ _
  simp [pay_start]

namespace Light

variable {F T}

lemma multi (h : F.Light m μ) (r : Rows ι Y X) : (F.multi r).Light m μ := by
  intro t ht ht'
  rw [pay_multi, m.rows r, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht ht') (by positivity)

private lemma exp_est {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    1 + (exp t - 1) * p ≤ exp (t * (p + t)) := by
  have habs : |t| ≤ 1 := by rwa [abs_of_pos ht]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_right
      (le_trans (le_abs_self _) (abs_exp_sub_one_sub_id_le habs)) hp,
    mul_le_mul_of_nonneg_left hp' (sq_nonneg t)]

lemma test (h : F.Light m μ) (hx : m.Finite X)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hi : ∀ i, m.size (F i ⊓ T) ≤ p * m.size (F i)) :
    (F.test T).Light m (μ+p) := by
  intro t ht ht'
  have e : (fun i : ℕ => exp (t * (i+1 : ℕ)) - exp (t*i)) =
      (fun i : ℕ => (exp t - 1) * exp (t*i)) := by
    ext
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, exp_add]
    ring
  rw [pay_test _ _ hx, e, pay_mul]
  have ha := F.pay_dom (fun A => m.size (A ⊓ T)) F m.size p hi (fun i => exp (t*i)) (exp_pos _).le
    (fun i j e => by dsimp; gcongr)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha
    (sub_nonneg.mpr (one_le_exp ht.le)))).trans ?_
  rw [← mul_assoc, ← one_add_mul]
  refine (mul_le_mul (exp_est hp hp' ht ht') (h t ht ht')
    (F.pay_nonneg hx _ (fun _ => (exp_pos _).le)) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_add]
  push_cast; ring_nf

lemma tilt (h : F.Light m μ) (x : ℝ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    F.pay m.size (fun i => exp (t * (i - x))) ≤
      m X * exp (t * (μ + t*n - x)) := by
  have e (y : ℝ) : exp (t * (y - x)) = exp (-(t*x)) * exp (t*y) := by
    rw [← exp_add]; ring_nf
  simp_rw [e]
  rw [pay_mul, mul_left_comm (m X)]
  exact mul_le_mul_of_nonneg_left (h t ht ht') (exp_pos _).le

end Light

variable {a : ℝ}

lemma Light.target {F : Stair n X} (h : F.Light m μ) (hx : m.Finite X)
    (ha : 0 < a) (ha' : a ≤ 1) {j : ℕ} (hj : j ≤ n) (hlo : μ + 2*a*n ≤ j) :
    m.size (F j) ≤ m X * exp (-(a^2) * n) := by
  rw [← F.pay_step m.size hj]
  refine le_trans ?_ ((h.tilt (μ+2*a*n) ha ha').trans_eq (by ring_nf))
  refine F.pay_le hx ?_
  intro i
  split_ifs with hi
  · exact one_le_exp (mul_nonneg ha.le (sub_nonneg.mpr (hlo.trans (by exact_mod_cast hi))))
  · exact (exp_pos _).le

/-! ## Addition of Bernoulli scores -/

lemma pay_bern (hx : m.Finite X) {p : ℝ}
    (hi : ∀ i, m.size (F i ⊓ T) = p * m.size (F i)) (g : ℕ → ℝ) :
    (F.test T).pay m.size g = F.pay m.size (fun i => (1-p)*g i + p*g (i+1)) := by
  have scale (k : ℕ → ℝ) :
      F.pay (fun U => m.size (U ⊓ T)) k = p * F.pay m.size k := by
    simp only [pay, ← F.top, hi, mul_assoc, ← Finset.mul_sum, ← mul_add]
  rw [pay_test _ _ hx, scale, pay_sub, pay_add, pay_mul, pay_mul]
  ring

/-- Second moment at μ at most n, up to the factor of total mass. -/
def Calm (m : Mass C) (μ : ℝ) : Prop :=
  F.pay m.size (fun i => (i-μ)^2) ≤ m X * n

lemma calm_start (m : Mass C) : (start X).Calm m 0 := by
  simp [Calm, pay_start]

namespace Calm

variable {F T}

lemma multi (h : F.Calm m μ) (r : Rows ι Y X) : (F.multi r).Calm m μ := by
  rw [Calm]
  rw [pay_multi, m.rows r, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma test (h : F.Calm m μ) (hx : m.Finite X) {p : ℝ}
  (hi : ∀ i, m.size (F i ⊓ T) = p * m.size (F i)) :
  (F.test T).Calm m (μ+p) := by
  rw [Calm]
  have e (i : ℕ) :
      (1-p)*(i-(μ+p))^2 + p*((i+1:ℕ)-(μ+p))^2 = (i-μ)^2 + (p-p^2) := by push_cast; ring
  rw [pay_bern _ _ hx hi]
  simp_rw [e, pay_add, pay_const, Mass.size_top]
  push_cast
  rw [mul_add]
  exact add_le_add h
    (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (p-1/2)]) (m.nonneg _))

lemma deviation (h : F.Calm m μ) (hx : m.Finite X) (hn : 0 < n) :
    F.pay m.size (fun i => |i-μ|) ≤ m X * √n := by
  have eq : √n ^ 2 = n := sq_sqrt (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * √n by positivity)
  rw [← pay_mul]
  calc
    _ ≤ F.pay m.size (fun i => (i-μ)^2+n) := F.pay_le hx (fun i =>
      by linarith only [sq_nonneg (|i-μ|-√n), sq_abs (i-μ), eq])
    _ ≤ m X * n + m X * n := by rw [pay_add,pay_const,Mass.size_top]; gcongr; exact h
    _ = _ := by linarith only [congrArg (m X * ·) eq]

/-- Lower-tail bound after trimming the tests, by stochastic comparison. -/
lemma source (h : F.Calm m μ) (hx : m.Finite X)
    {G : Stair n X} (hle : ∀ i, G i ≤ F i) {ε : ℝ}
    (mean : F.total m.size - G.total m.size ≤ m X * (ε*n))
    (hn : 0 < n) (ha : 0 < a) {j : ℕ} (hj : j ≤ n) (hi : j ≤ ⌈μ-a*n⌉₊) :
    m X - m.size (G j) ≤ m X * ((ε*n + √n)/(a*n)) := by
  have dom := G.pay_dom m.size F m.size 1 (fun i => by simpa using hx.size_mono (hle i))
    (fun i => |i-μ| + i) (by positivity) (by
      intro i j e
      have : (i : ℝ) ≤ j := by exact_mod_cast e
      dsimp; cases abs_cases (i-μ) <;> cases abs_cases (j-μ) <;> linarith)
  rw [pay_add,pay_add,pay_self,pay_self] at dom
  have dev : G.pay m.size (fun i => |i-μ|) ≤ m X * (ε*n + √n) := by
    linarith only [dom, h.deviation hx hn, mean]
  have c : G.pay m.size (fun _ => 1) = m X := by simp [pay_const]
  rw [← mul_div_assoc, le_div_iff₀' (by positivity)]
  refine le_trans ?_ dev
  rw [← c, ← G.pay_step m.size hj, ← pay_sub, ← pay_mul]
  refine G.pay_le hx (fun i => ?_)
  split_ifs with low
  · simp
  · have : (i : ℝ) < μ-a*n := Nat.lt_ceil.mp ((not_le.mp low).trans_le hi)
    linarith only [this, neg_le_abs (i-μ)]

end Calm
end Stair
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
