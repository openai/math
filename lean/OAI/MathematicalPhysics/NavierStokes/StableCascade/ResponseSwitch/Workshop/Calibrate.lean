module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseInvariance.Proof


open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ResponseSwitch.Workshop

open PacketExpression LocalizedVorticity SDK
open Dim

variable {m : Dim} {p : Phase}

section

/-! ## Gains -/

/-- Package the fixed parameters of the raw-script theorem. -/
structure Setup (m : Dim) extends Frame m, Budget where
  ready : Ready m toBudget

abbrev Scene (s : Setup m) (p : Phase) := Wind s.toFrame p

/-!
A public gain, expected leading value 1. We place an index n
(accounting for compounding errors; n ≤ 40 allowing a lot of slack).
`join` for serial paths, with index max+1.
-/

namespace Setup

variable (s : Setup m)

include s in
lemma large : (10000 : ℝ) ≤ m.K := by
  have := s.ready.digits
  exact_mod_cast show 10000 ≤ m.K by omega

/-- Gain tolerance (public paths). -/
def fee (n : ℕ) : ℝ := 10 ^ (n + 1) * m.K * s.δ

lemma fee_mono : Monotone s.fee := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ h)) (by positivity))
    s.ready.pos.le

lemma fee_delta : 2 * s.δ ≤ s.fee 0 := by
  simp only [fee, zero_add, pow_one]
  exact mul_le_mul_of_nonneg_right (by linarith only [s.large]) s.ready.pos.le

lemma fee_pos (n : ℕ) : 0 < s.fee n :=
  lt_of_lt_of_le (by linarith only [s.fee_delta, s.ready.pos])
    (s.fee_mono (Nat.zero_le n))

lemma fee_succ (n : ℕ) : s.fee (n + 1) = s.fee n * 10 := by
  simp only [fee]
  rw [pow_succ]
  ring

lemma fee_small : s.fee 40 ≤ s.ε / 1000 := by
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = s.fee 43 := by rw [s.fee_succ 42, s.fee_succ 41, s.fee_succ 40]; ring
    _ ≤ s.fee 199 := s.fee_mono (by decide)
    _ ≤ s.ε := s.ready.room

lemma ε_pos : 0 < s.ε := by
  linarith only [s.fee_small, s.fee_pos 40]

lemma fee_tiny {n : ℕ} (h : n ≤ 40) : s.fee n ≤ 1 / 1000 :=
  (s.fee_mono h).trans <| s.fee_small.trans (by linarith only [s.ready.small])

end Setup

/-- Public gain on a path. -/
structure Gain (s : Setup m) (p : Phase) (n : ℕ) where
  val : Scene s p → ℂ
  same {w w' : Scene s p} : w.Same w' → val w = val w'
  test {mode : Mode} {w : ℂ → Scene s p} :
    TestWind mode w → Test mode (fun z => val (w z))
  close {w : Scene s p} {σ} : n ≤ 40 → w.Safe s.toBudget σ → ‖val w - 1‖ ≤ s.fee n

variable {s : Setup m} {n n' : ℕ}

instance : CoeFun (Gain s p n) (fun _ => Scene s p → ℂ) := ⟨Gain.val⟩

namespace Gain

def one : Gain s p n where
  val _ := 1
  same _ := rfl
  test _ := Test.one
  close _ _ := by simpa using (s.fee_pos n).le

def pad (g : Gain s p n) (h : n ≤ n') : Gain s p n' where
  val := g.val
  same := g.same
  test := g.test
  close hn hw := (g.close (h.trans hn) hw).trans (s.fee_mono h)

def join (g : Gain s p n) (h : Gain s p n') : Gain s p (max n n' + 1) where
  val w := g w * h w
  same hw := congrArg₂ _ (g.same hw) (h.same hw)
  test hw := (g.test hw).mul (h.test hw)
  close hn hw := by
    have hn' : max n n' ≤ 40 := (Nat.le_succ _).trans hn
    have hg := (g.pad (le_max_left _ _)).close hn' hw
    have hh := (h.pad (le_max_right _ _)).close hn' hw
    rw [s.fee_succ]
    exact (near_mul hg hh ((s.fee_tiny hn').trans (by norm_num))).trans
      (by linarith only [s.fee_pos (max n n')])

lemma pad_val (g : Gain s p n) (h : n ≤ n') (w : Scene s p) :
    g.pad h w = g w := rfl

lemma join_val (g : Gain s p n) (h : Gain s p n') (w : Scene s p) :
    g.join h w = g w * h w := rfl

end Gain

/-! ## Digit sums -/

def weight (k : m.Depth) : ℝ := ratio ^ k.val

/-- We use this evaluation twice: on knobs (inner digits) and to
aggregate switches (outer digits). -/
def collect {m : Dim} (d : m.Depth → ℂ) : ℂ :=
  ∑ k, weight k * d k

lemma collect_mul (d : m.Depth → ℂ) (x : ℂ) :
    collect d * x = collect (fun k => d k * x) := by
  simp only [collect, Finset.sum_mul, mul_assoc]

lemma collect_congr {d d' : m.Depth → ℂ} (h : ∀ k, d k = d' k) :
    collect d = collect d' :=
  congrArg collect (funext h)

/-- Private digit on a row at an inner depth. Only this depth's
private sheet pair figures in the gain, even if the digit multiplies
a signal that has used *other* private sheets. -/
structure Digit (s : Setup m) (r : m.Row p) (k : m.Depth) where
  val : Scene s p → ℂ
  twin {w w' : Scene s p} :
    w.Same w' → (∀ b : m.Book p, b.sheet.1 = k → w.Twin w' b) → val w = val w'
  test {mode : Mode} {w : ℂ → Scene s p} :
    TestWind mode w → Test mode (fun z => val (w z))
  close {w : Scene s p} {σ} : w.Safe s.toBudget σ →
    ‖val w - corr (σ (k, false)) (σ (k, true)) r‖ ≤ 1 / 20

/-- One programmable multiplier, summing the inner digits. -/
structure Knob (s : Setup m) (r : m.Row p) where
  digit (k : m.Depth) : Digit s r k

def Knob.val {r : m.Row p} (a : Knob s r) (w : Scene s p) : ℂ :=
  collect fun k => (a.digit k).val w

/-! ## Switch -/

def X : Role := .inl ()
def Y (i : Bool) : Role := .inr (.inl i)
def Z (i : Bool) : Role := .inr (.inr i)

/-- Switch at one outer depth `k`. -/
structure Switch (s : Setup m) (e : m.Entry p) (k : m.Depth) (n : ℕ) where
  C : Gain s p n
  D : Bool → Gain s p n
  A : Bool → Gain s p n
  knob (r : Role) : Knob s (e, k, r)

variable {e : m.Entry p} {k : m.Depth}

namespace Switch

variable (a : Switch s e k n) (w : Scene s p)

def dial (r : Role) : ℂ := (a.knob r).val w

def arm (i : Bool) : ℂ :=
  (a.D i w * a.dial w X - sign i * a.A i w) * a.dial w (Y i) * a.dial w (Z i)

/-- Literal coefficient, as the circuit runs it. -/
def lit : ℂ := a.C w * a.dial w X + ∑ i, a.arm w i

def root (i : Bool) : ℂ := sign i * (a.A i w / a.D i w)
def oracle (i : Bool) : ℂ := a.C w * a.root w i

def target (i : Bool) : Role → ℂ
  | .inl _ => a.root w i
  | .inr (.inl j) => if j = i then 1 else 0
  | .inr (.inr j) => if j = i then -(a.C w / a.D i w) else 0

def pad (h : n ≤ n') : Switch s e k n' where
  C := a.C.pad h
  D i := (a.D i).pad h
  A i := (a.A i).pad h
  knob := a.knob

/-- Charge a further public path. -/
def scale (g : Gain s p n') : Switch s e k (max n n' + 1) where
  C := a.C.join g
  D i := (a.D i).join g
  A i := (a.A i).join g
  knob := a.knob

lemma scale_lit (g : Gain s p n') : (a.scale g).lit w = a.lit w * g w := by
  rw [lit, lit, add_mul, Finset.sum_mul]
  simp only [scale, arm, dial, Gain.join_val]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> ring

end Switch

/-! ## From switches to receipt -/

/-- Programmable coefficient with the outer digits. -/
structure Seal (s : Setup m) (e : m.Entry p) (n : ℕ) where
  part (k : m.Depth) : Switch s e k n

namespace Seal

variable (a : Seal s e n) (w : Scene s p)

def lit : ℂ := collect fun k => (a.part k).lit w

def table (j : m.Menu) : ℂ :=
  collect fun k => (a.part k).oracle w (m.menuDigits j k)

def pad (h : n ≤ n') : Seal s e n' where
  part k := (a.part k).pad h

def scale (g : Gain s p n') : Seal s e (max n n' + 1) where
  part k := (a.part k).scale g

lemma pad_lit (h : n ≤ n') : (a.pad h).lit w = a.lit w := rfl

lemma scale_lit (g : Gain s p n') : (a.scale g).lit w = a.lit w * g w := by
  rw [lit, lit, collect_mul]
  exact collect_congr fun k => (a.part k).scale_lit ..

end Seal

/-- Literal formulas for a whole panel and all the data needed for calibration. -/
structure Receipt (s : Setup m) (p : Phase) where
  stamp (e : m.Entry p) : Seal s e 40
  dr : m.Y → Gain s p 40
  dv : m.U → Gain s p 40

def Receipt.bill (a : Receipt s p) (w : Scene s p) : Bill m p where
  table e := (a.stamp e).table w
  target r j := ((a.stamp r.1).part r.2.1).target w (m.menuDigits j r.2.1) r.2.2
  dr i := a.dr i w
  dv i := a.dv i w
  lit e := (a.stamp e).lit w
  knob r := ((a.stamp r.1).part r.2.1).dial w r.2.2

end

/-!
# Calibration of circuit receipts

The GS dial/oracle calculation. Bounds, dependency and analyticity;
the key quadratic estimate of a switch's discrepancy from its
public oracle (criticality); then the full deck property even though
in each private sheet the errors can depend on all of that sheet's
settings.
-/

variable {s : Setup m} {w : Scene s p} {σ : m.Setting p}

/-! ## Geometric digits -/

private lemma collect_re (d : m.Depth → ℂ) :
    (collect d).re = ∑ k, weight k * (d k).re := by
  simp only [collect, Complex.re_sum, Complex.re_ofReal_mul]

private lemma collect_test {mode : Mode} {d : ℂ → m.Depth → ℂ}
    (h : ∀ k, Test mode (fun z => d z k)) :
    Test mode (fun z => collect (d z)) :=
  Test.sum _ fun k _ => (Test.real _).mul (h k)

private lemma weight_sum : (∑ k : m.Depth, weight k) ≤ 10 / 3 := by
  unfold weight ratio
  rw [Fin.sum_univ_eq_sum_range (fun i => (7 / 10 : ℝ) ^ i)]
  have h := hasSum_geometric_of_lt_one (r := 7 / 10) (by norm_num) (by norm_num)
  exact (sum_le_hasSum _ (by intros; positivity) h).trans (by norm_num)

private lemma collect_bound {d : m.Depth → ℂ} {b : ℝ} (h : ∀ k, ‖d k‖ ≤ b) :
    ‖collect d‖ ≤ 10 / 3 * b := by
  calc
    _ ≤ ∑ k : m.Depth, weight k * b := norm_sum_le_of_le _ fun k _ => by
      have hk : 0 ≤ weight k := by unfold weight ratio; positivity
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (h k) hk
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right weight_sum ((norm_nonneg _).trans (h 0))

private lemma collect_error {d d' : m.Depth → ℂ} {b : ℝ}
    (h : ∀ k, ‖d k - d' k‖ ≤ b) :
    ‖collect d - collect d'‖ ≤ 10 / 3 * b := by
  simpa only [collect, mul_sub, Finset.sum_sub_distrib] using collect_bound h

private lemma greedy {x : ℝ} (hx : |x| ≤ 2) {d : m.Depth → Bool → ℝ}
    (h : ∀ k i, |d k i - sign i| ≤ 1 / 4) :
    ∃ j, |(∑ k, weight k * d k (m.menuDigits j k)) - x| ≤ m.tail := by
  obtain ⟨f, -, hf⟩ := ResponseInvariance.greedy (fun _ _ => True) (fun k i (_ : Unit) => d k i)
    (fun k z => ⟨z (), trivial, fun _ => h ..⟩)
    (x := fun _ => x) (fun _ => hx.trans (by norm_num))
  refine ⟨m.menuDigits.symm f, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact hf ()

private lemma anchor_spec {x : ℝ} (hx : |x| ≤ 1) :
    ‖(collect fun k => sign (m.menuDigits (m.anchor x) k)) - x‖ ≤ m.tail := by
  have h := greedy (m := m) (hx.trans (by norm_num)) (d := fun _ => sign)
    (by intros; norm_num)
  have hh : |(∑ k, weight k * sign (m.menuDigits (m.anchor x) k)) - x| ≤ m.tail :=
    Classical.epsilon_spec h
  rw [collect]
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using hh

/-! ## Knob bounds -/

private lemma corr_bound (u v : m.Bits p) (r : m.Row p) :
    ‖(corr u v r : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, corr, norm_div, Real.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))), one_mul]
  refine (norm_sum_le_of_le _ (n := fun _ => 1) (fun _ _ => ?_)).trans (by simp)
  rw [norm_mul, sign_norm_real, sign_norm_real, one_mul]

private lemma Knob.bound {r : m.Row p} (a : Knob s r) (h : w.Safe s.toBudget σ) :
    ‖a.val w‖ ≤ 4 :=
  (collect_bound fun k => norm_close ((a.digit k).close h) (corr_bound ..)).trans
    (by norm_num)

/-! ## Switch calculation -/

variable {e : m.Entry p} {k : m.Depth}

namespace Gain

variable (a b : Gain s p 40) (h : w.Safe s.toBudget σ)

include h

private lemma fine : ‖a w - 1‖ ≤ s.ε / 1000 :=
  (a.close le_rfl h).trans s.fee_small

private lemma bound : ‖a w‖ ≤ 2 :=
  (norm_close (a.fine h) norm_one.le).trans (by linarith only [s.ready.small])

private lemma lower : 1 / 2 ≤ ‖a w‖ := by
  have := norm_le_norm_sub_add (1 : ℂ) (a w)
  rw [norm_one, norm_sub_rev] at this
  linarith only [this, a.fine h, s.ready.small]

private lemma ne : a w ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (a.lower h))

private lemma div_fine : ‖a w / b w - 1‖ ≤ s.ε / 100 := by
  rw [div_sub_one (b.ne h), norm_div, div_le_iff₀ (norm_pos_iff.mpr (b.ne h))]
  calc
    _ ≤ ‖a w - 1‖ + ‖1 - b w‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ s.ε / 100 * (1 / 2) := by
      rw [norm_sub_rev 1]
      linarith only [a.fine h, b.fine h, s.ε_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left (b.lower h) (div_nonneg s.ε_pos.le (by norm_num))

private lemma div_bound : ‖a w / b w‖ ≤ 2 :=
  (norm_close (a.div_fine b h) norm_one.le).trans (by linarith only [s.ready.small])

end Gain

namespace Switch

variable (a : Switch s e k 40)

section

variable (h : w.Safe s.toBudget σ)
include h

private lemma bound_target (i : Bool) (r : Role) : ‖a.target w i r‖ ≤ 2 := by
  rcases r with _ | (j | j)
  · rw [target, root, norm_mul, sign_norm, one_mul]
    exact Gain.div_bound _ _ h
  · rw [target]
    split <;> norm_num
  · rw [target]
    split
    · rw [norm_neg]
      exact Gain.div_bound _ _ h
    · norm_num

private lemma oracle_fine (i : Bool) : ‖a.oracle w i - sign i‖ ≤ s.ε / 10 := by
  rw [oracle, root, mul_left_comm, ← mul_sub_one, norm_mul, sign_norm, one_mul]
  apply (near_mul (a.C.fine h) (Gain.div_fine _ _ h) _).trans
  · linarith only [s.ε_pos]
  · linarith only [s.ready.small]

private lemma bound_dial (r : Role) : ‖a.dial w r‖ ≤ 4 := (a.knob r).bound h

private lemma bound_arm (i : Bool) {y z : ℝ} (hy : ‖a.dial w (Y i)‖ ≤ y)
    (hz : ‖a.dial w (Z i)‖ ≤ z) :
    ‖a.arm w i‖ ≤ (2 * 4 + 1 * 2) * y * z :=
  norm_mul_le_of_le (norm_mul_le_of_le (norm_sub_le_of_le
    (norm_mul_le_of_le ((a.D i).bound h) (a.bound_dial h _))
    (norm_mul_le_of_le (sign_norm i).le ((a.A i).bound h))) hy) hz

private lemma bound_lit : ‖a.lit w‖ ≤ 400 := by
  rw [lit, Fintype.sum_bool]
  have g i := a.bound_arm h i (a.bound_dial h _) (a.bound_dial h _)
  exact (norm_add_le_of_le
    (norm_mul_le_of_le (a.C.bound h) (a.bound_dial h _))
    (norm_add_le_of_le (g _) (g _))).trans (by norm_num)

/-- Critical factorization. In the selected arm, the two vanishing
factors are dial-displacement in X and product-displacement in YZ.
In the other arm, they are Y and Z themselves. -/
private lemma critical (i : Bool) :
    a.lit w - a.oracle w i =
      (a.dial w X - a.root w i) * a.D i w *
      (a.dial w (Y i) * a.dial w (Z i) - -(a.C w / a.D i w)) +
      a.arm w (!i) := by
  have split : ∑ j, a.arm w j = a.arm w i + a.arm w (!i) := by
    cases i <;> simp [add_comm]
  rw [lit, split, oracle, ← add_assoc, add_sub_right_comm]
  congr 1
  rw [arm, root]
  field_simp [(a.D i).ne h]
  ring

private lemma critical_bound (i : Bool) {b : ℝ}
    (hit : ∀ r, ‖a.dial w r - a.target w i r‖ ≤ b) :
    ‖a.lit w - a.oracle w i‖ ≤ 22 * b ^ 2 := by
  have hy := hit (Y (!i))
  have hz := hit (Z (!i))
  simp only [Y, Z, target, Bool.not_eq_self, ite_false, sub_zero] at hy hz
  have hx : ‖a.dial w X - a.root w i‖ ≤ b := hit X
  have hp := mul_err (hit (Y i)) (hit (Z i)) (a.bound_dial h _) (a.bound_target h i _)
  simp only [Y, Z, target, ite_true, one_mul] at hp
  rw [a.critical h]
  exact (norm_add_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le hx ((a.D i).bound h)) hp)
    (a.bound_arm h (!i) hy hz)).trans_eq (by ring)

end

/-! Dependency. -/

section

variable {w' : Scene s p} (hw : w.Same w')
include hw

private lemma same_target (i : Bool) (r : Role) : a.target w i r = a.target w' i r := by
  rcases r with _ | (j | j) <;>
    simp only [target, root, Gain.same _ hw]

private lemma same_oracle (i : Bool) : a.oracle w i = a.oracle w' i := by
  simp only [oracle, root, Gain.same _ hw]

variable (t : ∀ b, w.Twin w' b)
include t

private lemma twin_dial (r : Role) : a.dial w r = a.dial w' r :=
  collect_congr fun k => ((a.knob r).digit k).twin hw fun b _ => t b

private lemma twin_lit : a.lit w = a.lit w' := by
  simp only [lit, arm, Gain.same _ hw, twin_dial a hw t]

end

/-! Analytic-test. -/

section

variable {mode : Mode} {w : ℂ → Scene s p} (hw : TestWind mode w)
include hw

private lemma test_dial (r : Role) : Test mode (fun z => a.dial (w z) r) :=
  collect_test fun k => ((a.knob r).digit k).test hw

private lemma test_lit : Test mode (fun z => a.lit (w z)) :=
  ((a.C.test hw).mul (a.test_dial hw X)).add <| Test.sum _ fun i _ =>
    ((((a.D i).test hw).mul (a.test_dial hw X)).sub
      ((Test.real _).mul ((a.A i).test hw)) |>.mul (a.test_dial hw (Y i))).mul
      (a.test_dial hw (Z i))

variable (h : ∀ z ∈ disk, ∃ σ, (w z).Safe s.toBudget σ)
include h

private lemma test_ratio (i : Bool) (g : Gain s p 40) :
    Test mode (fun z => g (w z) / a.D i (w z)) :=
  (g.test hw).div ((a.D i).test hw) fun z hz => (a.D i).ne (h z hz).choose_spec

private lemma test_target (i : Bool) (r : Role) :
    Test mode (fun z => a.target (w z) i r) := by
  rcases r with _ | (j | j)
  · exact (Test.real _).mul (a.test_ratio hw h i _)
  · simp only [target]
    split
    · exact Test.one
    · exact Test.zero
  · simp only [target]
    split
    · exact (a.test_ratio hw h i _).neg
    · exact Test.zero

private lemma test_oracle (i : Bool) : Test mode (fun z => a.oracle (w z) i) :=
  (a.C.test hw).mul (a.test_target hw h i X)

end
end Switch

/-! ## Seal estimates -/

namespace Seal

variable (a : Seal s e 40) (h : w.Safe s.toBudget σ)
include h

private lemma bound_table (j : m.Menu) : ‖a.table w j‖ ≤ 4 :=
  (collect_bound fun k => norm_close ((a.part k).oracle_fine h _) (sign_norm _).le).trans
    (by linarith only [s.ready.small])

private lemma anchor {c : ℝ} (hc : |c| ≤ 1) : ‖a.table w (m.anchor c) - c‖ ≤ s.ε := by
  apply (norm_sub_le_norm_sub_add_norm_sub ..).trans
  exact (add_le_add
    (collect_error fun k => (a.part k).oracle_fine h _) (anchor_spec hc)).trans
      (by linarith only [s.ready.tail, s.ε_pos])

private lemma reach {c : ℝ} (hc : |c| ≤ 2) : ∃ j, |(a.table w j).re - c| ≤ m.tail := by
  simp only [table, collect_re]
  refine greedy hc (d := fun k i => ((a.part k).oracle w i).re) fun k i => ?_
  exact (Complex.abs_re_le_norm ((a.part k).oracle w i - sign i)).trans
    (((a.part k).oracle_fine h _).trans (by linarith only [s.ready.small]))

private lemma critical (j : m.Menu) {b : ℝ}
    (hit : ∀ k r, ‖(a.part k).dial w r -
      (a.part k).target w (m.menuDigits j k) r‖ ≤ b) :
    ‖a.lit w - a.table w j‖ ≤ 10 ^ 8 * b ^ 2 :=
  (collect_error fun k => (a.part k).critical_bound h _ (hit k)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end Seal

/-! ## Complete calibration -/

namespace Receipt

variable (a : Receipt s p)

private lemma bounds (h : w.Safe s.toBudget σ) : (a.bill w).Bounds s.toBudget where
  table e := (a.stamp e).bound_table h
  target r _ := ((a.stamp r.1).part r.2.1).bound_target h _ _
  dr i := ((a.dr i).fine h).trans (by linarith only [s.ε_pos])
  dv i := ((a.dv i).fine h).trans (by linarith only [s.ε_pos])
  lit e := (collect_bound fun k => ((a.stamp e).part k).bound_lit h).trans (by norm_num)
  knob r := ((a.stamp r.1).part r.2.1).bound_dial h _
  anchor _ hc e := (a.stamp e).anchor h hc

private lemma same {w' : Scene s p} (hw : w.Same w') :
    (a.bill w).toPublic = (a.bill w').toPublic := by
  dsimp only [bill]
  congr 1
  · funext e j
    exact collect_congr fun k => ((a.stamp e).part k).same_oracle hw _
  · funext r j
    exact Switch.same_target _ hw _ _
  · exact funext fun i => (a.dr i).same hw
  · exact funext fun i => (a.dv i).same hw

private lemma twin {w' : Scene s p} (hw : w.Same w') (t : ∀ b, w.Twin w' b) :
    a.bill w = a.bill w' := by
  unfold bill
  congr 1
  · exact a.same hw
  · funext e
    exact collect_congr fun k => ((a.stamp e).part k).twin_lit hw t
  · funext r
    exact Switch.twin_dial _ hw t _

private lemma test {mode : Mode} {w : ℂ → Scene s p}
    (hw : TestWind mode w) (h : ∀ z ∈ disk, ∃ σ, (w z).Safe s.toBudget σ) :
    TestBill mode (fun z => a.bill (w z)) where
  table e _ := collect_test fun k => ((a.stamp e).part k).test_oracle hw h _
  target _ _ := Switch.test_target _ hw h _ _
  dr i := (a.dr i).test hw
  dv i := (a.dv i).test hw
  lit e := collect_test fun k => ((a.stamp e).part k).test_lit hw
  knob _ := Switch.test_dial _ hw _

/-! Simultaneous decks. First, single-bill quadratic on real parts. -/

private lemma quadratic (h : w.Safe s.toBudget σ) (R : (a.bill w).RealBits)
    (j : m.Entry p → m.Menu) :
    ‖(fun e => ((a.bill w).lit e).re) - (fun e => ((a.bill w).table e (j e)).re)‖ ≤
      10 ^ 8 * ‖(fun r => ((a.bill w).knob r).re) -
        (fun r => ((a.bill w).target r (j r.1)).re)‖ ^ 2 := by
  let f (r : m.Row p) := ((a.bill w).knob r).re - ((a.bill w).target r (j r.1)).re
  have hit (r) : ‖(a.bill w).knob r - (a.bill w).target r (j r.1)‖ ≤ ‖f‖ := by
    have eq : (a.bill w).knob r - (a.bill w).target r (j r.1) = f r :=
      Complex.ext rfl (by rw [Complex.sub_im, R.knob, R.target, sub_self,
        Complex.ofReal_im])
    rw [eq, Complex.norm_real]
    exact norm_le_pi_norm f r
  refine (pi_norm_le_iff_of_nonempty _).mpr fun e => ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans ((a.stamp e).critical h _ fun k r => hit (e, k, r))

/-- Setting used for a single digit, reading just a sheet pair.
We fill all the other slots by these too; no need to pass in a digit
index. -/
private def pair (u v : m.Bits p) : m.Setting p
  | (_, false) => u
  | (_, true) => v

private def slot (k : m.Depth) (r : m.Row p) : Digit s r k :=
  (((a.stamp r.1).part r.2.1).knob r.2.2).digit k

private lemma at_pair {w : m.Setting p → Scene s p}
    (h : Wind.Ensemble s.toBudget w) (k : m.Depth) (r : m.Row p) :
    (a.slot k r).val (w σ) =
      (a.slot k r).val (w (pair (σ (k, false)) (σ (k, true)))) := by
  refine (a.slot k r).twin (h.same ..) fun b hb => h.twin _ _ b ?_
  rw [← hb]
  rcases b.sheet with ⟨_, _|_⟩ <;> rfl

theorem calibrated : Calibrated s.toBudget a.bill where
  bounds := a.bounds
  same := a.same
  twin := a.twin
  test := a.test
  deck := by
    intro w h R σ₀
    have b := a.bounds (h.safe σ₀)
    exact {
      boundGoal := fun r j => (Complex.abs_re_le_norm _).trans (b.target r j)
      anchor := fun c hc e => (Complex.abs_re_le_norm
        ((a.bill (w σ₀)).table e (m.anchor c) - c)).trans
          ((b.anchor c hc e).trans s.ready.small)
      reach := fun _ hc e => (a.stamp e).reach (h.safe σ₀) hc
      quadratic := by
        intro σ j
        rw [a.same (h.same σ₀ σ)]
        exact a.quadratic (h.safe σ) (R σ) j
      dials := by
        refine ⟨fun k u v r => ((a.slot k r).val (w (pair u v))).re, ?_, ?_⟩
        · intro k u v r
          have hd := (a.slot k r).close (h.safe (pair u v))
          have hd' := (Complex.abs_re_le_norm _).trans hd
          rw [Complex.sub_re, Complex.ofReal_re] at hd'
          exact hd'
        · intro σ r
          refine (collect_re (fun k => (a.slot k r).val (w σ))).trans ?_
          exact Finset.sum_congr rfl fun k _ => by rw [a.at_pair h]; rfl }

end Receipt

end StableCascade.ResponseSwitch.Workshop

end

end OAI.MathematicalPhysics.NavierStokes
