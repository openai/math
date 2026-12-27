module

public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.PNat.Prime


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

/-- Log height of a positive integer. -/
def ht (n : ℕ+) : ℝ := Real.log n

lemma ht_nonneg (n : ℕ+) : 0 ≤ ht n := by
  unfold ht
  exact Real.log_nonneg (by exact_mod_cast n.pos)

lemma exp_ht (n : ℕ+) : Real.exp (ht n) = n := Real.exp_log (by positivity)

lemma cexp_ht (n : ℕ+) : cexp (ht n) = n := by
  rw [← Complex.ofReal_exp, exp_ht, Complex.ofReal_natCast]

@[simp]
lemma ht_one : ht 1 = 0 := by simp [ht]

@[simp]
lemma ht_mul (n m : ℕ+) : ht (n * m) = ht n + ht m := by
  unfold ht
  rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

@[simp]
lemma ht_pow (n : ℕ+) (k : ℕ) : ht (n ^ k) = k * ht n := by
  rw [ht, ht, PNat.pow_coe, Nat.cast_pow, Real.log_pow]

lemma ht_mono : Monotone ht := by
  intro n m h
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h)

lemma ht_le {n m : ℕ+} (h : n ∣ m) : ht n ≤ ht m := ht_mono (PNat.le_of_dvd h)

/-- Bound by the exponential of a real number. -/
def Tab (z : ℂ) (a : ℝ) : Prop := ‖z‖ ≤ rexp a

variable {z w : ℂ} {a b : ℝ}

lemma Tab.le (h : Tab z a) : ‖z‖ ≤ rexp a := h

lemma Tab.mono (h : Tab z a) (e : a ≤ b) : Tab z b := h.le.trans (Real.exp_le_exp.mpr e)

lemma Tab.mul (hz : Tab z a) (hw : Tab w b) : Tab (z * w) (a + b) := by
  rw [Tab, norm_mul, Real.exp_add]
  exact mul_le_mul hz.le hw.le (by positivity) (by positivity)

lemma tab_zero (a : ℝ) : Tab 0 a := by simpa [Tab] using Real.exp_nonneg a

lemma tab_unit (h : ‖z‖ ≤ 1) : Tab z 0 := by simpa [Tab]

lemma tab_exp (z : ℂ) : Tab (cexp z) z.re := (Complex.norm_exp z).le

lemma tab_pnat (n : ℕ+) : Tab n (ht n) := by simp [Tab, exp_ht]

lemma Tab.neg (h : Tab z a) : Tab (-z) a := by simpa [Tab] using h

lemma Tab.add (hz : Tab z a) (hw : Tab w a) : Tab (z + w) (Real.log 2 + a) := by
  rw [Tab, Real.exp_add, Real.exp_log (by norm_num), two_mul]
  exact (norm_add_le _ _).trans (add_le_add hz.le hw.le)

lemma Tab.blend (h : Tab z a) (k : Tab z b) (p : ℝ) (hl : 0 ≤ p) (hr : p ≤ 1) :
    Tab z ((1 - p) * a + p * b) := by
  rcases le_total a b with l|l
  · apply h.mono
    nlinarith
  · apply k.mono
    nlinarith

lemma le_fee (x : ℝ) : x ≤ rexp x :=
  (show x ≤ x+1 by linarith).trans (Real.add_one_le_exp x)

lemma tab_self (z : ℂ) : Tab z ‖z‖ := le_fee _

/-- If `‖z‖ ≤ C * exp a` for a constant C. -/
lemma tab_of_mul {C : ℝ} (h : ‖z‖ ≤ C * rexp a) : Tab z (C + a) := by
  rw [Tab, Real.exp_add]
  exact h.trans (mul_le_mul_of_nonneg_right (le_fee _) (by positivity))

variable {α β : Type*}

/-- A summable exponential. -/
def Pays (f : α → ℝ) : Prop := Summable (fun i => rexp (f i))

/-- Its total mass. Often conveniently recycled as an additive constant. -/
def fee (f : α → ℝ) : ℝ := ∑' i, rexp (f i)

variable {f : α → ℝ}

lemma Pays.exp (h : Pays f) : Summable (fun i => rexp (f i)) := h

lemma Pays.mono {g : α → ℝ} (h : Pays f) (e : ∀ i, g i ≤ f i) : Pays g :=
  h.exp.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun i => Real.exp_le_exp.mpr (e i))

lemma Pays.const_add (h : Pays f) (a : ℝ) : Pays (fun i => a + f i) := by
  simp only [Pays, Real.exp_add]
  exact h.exp.mul_left _

lemma Pays.comp (h : Pays f) (e : β → α) (he : Function.Injective e) :
    Pays (fun i => f (e i)) := h.exp.comp_injective he

lemma Pays.sub (h : Pays f) (p : α → Prop) : Pays (fun i : Subtype p => f i.val) :=
  h.comp _ Subtype.val_injective

lemma Pays.prod {g : β → ℝ} (h : Pays f) (k : Pays g) :
    Pays (fun i : α × β => f i.1 + g i.2) := by
  simp only [Pays, Real.exp_add]
  exact h.exp.mul_of_nonneg k.exp (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)

lemma pays_ht (p : ℝ) (hp : p < -1) : Pays (fun n : ℕ+ => p * ht n) := by
  apply ((Real.summable_nat_rpow.mpr hp).subtype _).congr
  intro n
  change ((n : ℕ) : ℝ)^p = rexp _
  rw [Real.rpow_def_of_pos, mul_comm]; rfl
  exact_mod_cast n.property

lemma Pays.summable {g : α → ℂ} (h : Pays f) (hz : ∀ i, Tab (g i) (f i)) :
    Summable g := h.exp.of_norm_bounded hz

lemma Pays.hasSum (h : Pays f) : HasSum (fun i => rexp (f i)) (fee f) := h.exp.hasSum

lemma Pays.cost {g : α → ℂ} (h : Pays f) (a : ℝ) (hz : ∀ i, Tab (g i) (a + f i)) :
    ‖∑' i, g i‖ ≤ fee f * rexp a :=
  tsum_of_norm_bounded (h.hasSum.mul_right _) fun i => by
    simpa only [Real.exp_add, mul_comm] using (hz i).le

lemma Pays.total {g : α → ℂ} (h : Pays f) (a : ℝ) (hz : ∀ i, Tab (g i) (a + f i)) :
    Tab (∑' i, g i) (fee f + a) := tab_of_mul (h.cost a hz)

def fused (x a : ℂ) : ℂ := x * cexp a

/-- Use `simp only [fuse]` to collect exponentials in products. -/
lemma fuse :
    (∀ a : ℂ, cexp a = fused 1 a) ∧
    (∀ x y a : ℂ, fused x a * y = fused (x*y) a) ∧
    (∀ x y a : ℂ, x * fused y a = fused (x*y) a) ∧
    (∀ x a b : ℂ, fused (fused x a) b = fused x (a+b)) := by
  refine ⟨fun _ => by simp [fused], ?_, ?_, ?_⟩
  · intros; unfold fused; ring
  · intros; unfold fused; ring
  · intros; unfold fused; rw [Complex.exp_add]; ring

/-! ## Some helpers for reindexing and grouping series -/

variable {F : α → ℂ} {G : β → ℂ}

lemma little {A : Type*} [AddCommMonoid A] [TopologicalSpace A] [Finite α] {h : α → A} :
    Summable h := summable_of_hasFiniteSupport (Set.toFinite _)

/-- Sum by grouping. -/
lemma collect (hf : HasSum F z) (p : α → β)
    (h : ∀ b, HasSum (fun a : {a // p a = b} => F a) (G b)) : HasSum G z :=
  (hf.tsum_fiberwise p).congr_fun fun b => (h b).tsum_eq.symm

lemma collect_eq (hf : Summable F) (p : α → β)
    (h : ∀ b, HasSum (fun a : {a // p a = b} => F a) (G b)) :
    ∑' a, F a = ∑' b, G b :=
  (collect hf.hasSum p h).tsum_eq.symm

lemma scatter (hf : Summable F) (hg : HasSum G z) (p : α → β)
    (h : ∀ b, HasSum (fun a : {a // p a = b} => F a) (G b)) : HasSum F z := by
  rw [← (collect hf.hasSum p h).unique hg]
  exact hf.hasSum

/-- Expanding finitely many groups. -/
lemma rows [Finite β] {γ : β → Type*} {f : Sigma γ → ℂ}
    (hg : HasSum G z) (h : ∀ b, HasSum (fun a => f ⟨b, a⟩) (G b)) : HasSum f z :=
  hg.sigma_of_hasSum h (.of_norm ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun b => (h b).summable.norm, little⟩))

lemma splitRows [Finite β] (hg : HasSum G z) (p : α → β)
    (h : ∀ b, HasSum (fun a : {a // p a = b} => F a) (G b)) : HasSum F z :=
  (Equiv.sigmaFiberEquiv p).hasSum_iff.mp (rows hg h)

/-- Reindex a sum: Lean goals in order
injectivity, coverage, then summand equality. -/
lemma listVia (hf : HasSum F z) (p : α → β)
    (inj : Function.Injective p)
    (coverage : ∀ b, G b ≠ 0 → ∃ a, p a = b)
    (value : ∀ a, G (p a) = F a) : HasSum G z :=
  (inj.hasSum_iff fun b h => by_contradiction (fun e => h (coverage b e))).mp
    (hf.congr_fun value)

lemma listFrom (hf : HasSum F z) (p : β → α)
    (inj : Function.Injective p)
    (coverage : ∀ a, F a ≠ 0 → ∃ b, p b = a)
    (value : ∀ b, G b = F (p b)) : HasSum G z :=
  ((inj.hasSum_iff fun a h => by_contradiction (fun e => h (coverage a e))).mpr hf).congr_fun value

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
