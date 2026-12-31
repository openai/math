module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.LoanData
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.SelfRead
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Writes
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Loan

/-!
# Quantitative self-reading on sections

Auxiliaries for the mask part of sampling. Here we explain:

* a criterion for bounding `selfRead` using finite-stage witnesses. There are
  *two* windows: on sections and on a slot. We can get the loan on sections
  as long as our finite-stage witnesses compare **on the slot**, given
  the slot detection hypothesis.
* the error budget for those witnesses.

Ultimately the detection comes from critical widths, and we get relevant
witnesses via (unary) masks.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
open scoped _root_.OAI.Analysis.Langlands

open DC Filter Studio Scale Studio.Fabric

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

section
variable {R : Type} [Ring R] (F : Fabric R D) (c : Set D) (d : D)

def showOn (x : F.W d) : F.slot c d :=
  (F.rf c d).f ⟨x.val, x.prop.1⟩

private lemma show_eq {x y : F.W d} {f : F.Op F c 0}
    (bij : Function.Bijective (F.castH c d))
    (eq : (f.diag d).f (showOn F c d x) = showOn F c d y) :
    F.selfRead f d x = y := by
  apply bij.1
  rw [castH_selfRead bij]
  simp only [castH, LinearMap.comp_apply]
  exact congrArg _ (Subtype.ext eq)

end

variable {E : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Scale.Transfer E κ}
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (E n).R (V n)]
  {P : ∀ n, ℝ → Set (V n)}

theorem loan_selfRead {F X : Fabric T.target.R D} {c : Set D} {d : D}
    {h : Gauge E P} (W : Window (h.ball T) (X.W d))
    (e : F.W d ≃ₗ[T.target.R] T.Obj V)
    {B : Ball T.target.R (F.slot c d)} (S : Window B (X.slot c d))
    (bij : Function.Bijective (X.castH c d))
    (matchRep : ∀ l, Den l → ∀ (v : F.W d) x, W.Rep l (e v) x →
      S.Rep l (showOn F c d v) (showOn X c d x))
    (g : F.Op F c 0) {u : X.Op X c 0}
    {f : ∀ n, Module.End (E n).R (V n)}
    {l : HZ} {a : HR} (budget : Dilation E P P f l a)
    (promote : ∀ v x, S.Rep 1 v x → S.Rep l ((g.diag d).f v) ((u.diag d).f x))
    (write : ∀ (v v' : F.W d), T.lin f (e v) = e v' → g.Writes d d v.val v'.val) :
    Loan W W (X.selfRead u d) a := by
  let lift := (budget.map (T := T)).scaled W W
  have pledge : Pledge W W f l lift a := budget.pledge
  suffices X.selfRead u d = lift from this.symm ▸ pledge.loan
  ext x : 1
  apply show_eq X c d bij
  obtain ⟨v, hv⟩ := W.exists_rep 1 x
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨v', hv'⟩ := e.surjective (T.lin f (e v))
  have wr : (g.diag d).f (showOn F c d v) = showOn F c d v' :=
    (write v v' hv'.symm).eqn
  have y := promote _ _ (matchRep _ Den.one v x hv)
  rw [wr] at y
  have hy := pledge.first hv
  rw [← hv'] at hy
  exact y.unique (matchRep _ budget.dyad.den _ _ hy) budget.dyad.den

def roundReal (n : ℕ) (r : ℝ) : ℤ :=
  ⌊(q n : ℝ) * r⌋

/-- Budget for reading real scalar actions. -/
theorem scalar_dilation (receipts : Receipts E P) (r : ℝ) :
    Dilation E P P (fun n => (roundReal n r : Module.End (E n).R (V n))) Q 1 where
  qp := qp_one
  left := receipts
  right := receipts
  dyad := Dyad.q
  expense := by
    refine ⟨_, _, ?_, ?_, receipts.mono (fun n h => Expense.intCast h (roundReal n r))⟩
    · growth unfold [roundReal, q] [huge_N]
    · growth [huge_N]

/-- Intermediate individual tooth amplitude bound for errors. -/
def crumb (n : ℕ) : ℝ := Real.exp (-(Real.log n ^ 7))

/-- Permitted integer label magnitude at each tooth, including rounding slack. -/
def maxTag (n : ℕ) : ℝ := q n * crumb n + 1

lemma maxTag_one (n) : 1 ≤ maxTag n :=
  le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)

lemma round_crumb {n r} (hr : |r| ≤ crumb n) :
    |(roundReal n r : ℝ)| ≤ maxTag n := by
  have q0 : 0 ≤ (q n : ℝ) := Nat.cast_nonneg _
  have bound : |(q n : ℝ)*r| ≤ (q n : ℝ)*crumb n := by
    rw [abs_mul, abs_of_nonneg q0]
    exact mul_le_mul_of_nonneg_left hr q0
  exact abs_le.mpr ⟨by
    rw [maxTag, neg_add_rev, add_comm, ← sub_eq_add_neg]
    exact (sub_le_sub (abs_le.mp bound).1 le_rfl).trans (Int.sub_one_lt_floor _).le,
    (Int.floor_le _).trans ((abs_le.mp bound).2.trans (le_add_of_nonneg_right zero_le_one))⟩

/-- Entropy-loss clearance parameter. -/
def headroom (n : ℕ) : ℝ := Real.exp (Real.log n ^ 2)

lemma headroom_eventually : ∀ᶠ n in uf.f, 2 ≤ headroom n := by
  growth unfold [headroom] [huge_N]

/-- Target tiny allowance for sampling error maps. -/
def allowance : HR := (-(N.log ^ 6)).exp

lemma allowance_qp : QP allowance := by growth unfold [allowance] [huge_N]

private lemma price_radius (C : ℝ) :
    (uf.cls fun n => headroom n ^ C * (4 * maxTag n)) ≼ₙ allowance * Q.intReal := by
  growth unfold [allowance, headroom, maxTag, crumb, q] [huge_N]

/-- Budget from unary grid patching costs at critical width. -/
theorem error_dilation (receipts : Receipts E P) {mass : ℕ → ℝ}
    (mass_small : POL' mass) (C : ℝ)
    {f : ∀ n, Module.End (E n).R (V n)}
    (hf : ∀ᶠ n in uf.f, Expense (E n) (P n) (P n) (f n)
      (headroom n ^ C * (4 * maxTag n)) (C * mass n / headroom n)) :
    Dilation E P P f Q allowance where
  qp := allowance_qp
  left := receipts
  right := receipts
  dyad := Dyad.q
  expense := by
    refine ⟨_, _, price_radius C, ?_, hf⟩
    growth unfold [headroom] [huge_N, mass_small]

variable {Y : Type} [AddCommGroup Y] [Module T.target.R Y]
  {h : Gauge E P} {W : Window (h.ball T) Y}

theorem product_error {f f' g g' : Module.End T.target.R Y}
    (hf : Loan W W (f - f') allowance)
    (hg : Loan W W (g - g') allowance)
    (hf' : Loan W W f' 1)
    (hg' : Loan W W g' 1) :
    Loan W W (f*g - f'*g') allowance := by
  have lb : allowance ≼ₙ 1 := by growth unfold [allowance] [huge_N]
  have bg : Loan W W g 1 := by
    simpa using (hg.mono lb qp_one).add hg'
  have l : Loan W W ((f-f')*g) allowance := (mul_one allowance) ▸ hf.comp bg
  have r : Loan W W (f'*(g-g')) allowance := (one_mul allowance) ▸ hf'.comp hg
  rw [sub_mul] at l
  rw [mul_sub] at r
  simpa only [sub_add_sub_cancel] using l.add r

private lemma scalar_bound {r t x y δ : ℝ}
    (ht : |t| ≤ δ) (hx : |x - y| ≤ δ)
    (h : |r| * δ ≤ 1) :
    |Real.exp (r*t) * x - y| ≤ 2 * (|r| * δ) * (δ + |y|) + δ := by
  have l : |r*t| ≤ |r| * δ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg r)
  have e := (Real.abs_exp_sub_one_le (l.trans h)).trans
    (mul_le_mul_of_nonneg_left l (by norm_num))
  have xx : |x| ≤ δ + |y| := by
    simpa using (abs_add_le (x-y) y).trans (add_le_add hx (le_refl _))
  apply (abs_sub_le _ x _).trans
  rw [← sub_one_mul, abs_mul]
  exact add_le_add (mul_le_mul e xx (abs_nonneg _) ((abs_nonneg _).trans e)) hx

/-- Cell sampling precision suffices to apply the error budget. -/
lemma to_crumb (r y : ℝ) :
    ∀ᶠ n : ℕ in uf.f, ∀ t x : ℝ,
      |t| ≤ Real.exp (-(Real.log n ^ 8)) →
      |x - y| ≤ Real.exp (-(Real.log n ^ 8)) →
      |Real.exp (r*t) * x - y| ≤ crumb n := by
  let δ (n : ℕ) := Real.exp (-(Real.log n ^ 8))
  have h : ∀ᶠ n in uf.f, |r| * δ n ≤ 1 := by growth [huge_N]
  have h' : ∀ᶠ n in uf.f, 2 * (|r| * δ n) * (δ n + |y|) + δ n ≤ crumb n := by
    growth unfold [crumb] [huge_N]
  filter_upwards [h, h'] with _ h h' _ _ ht hx using (scalar_bound ht hx h).trans h'

end OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Maskswork
