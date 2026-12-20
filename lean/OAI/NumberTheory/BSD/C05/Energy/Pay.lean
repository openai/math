module

public import OAI.NumberTheory.BSD.C05.Energy.Channel
public import OAI.NumberTheory.BSD.C05.Energy.Hypograph

/-!
# Evaluation and pay on requests

For nonnegative request, `eval` on regular flags is the corresponding
channel's spread (proved in a subsequent file). Here we study its
algebra with `pay`. These are linear and (respectively) bilinear in
requests; no positivity or regularity needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Paints

-- Cache a few instances. Improves unification when rewriting scalar
-- multiplication identities backwards in requests, e.g. add_smul.
scoped instance {ι : Type*} : AddCommMonoid (ι →₀ ℝ) := inferInstance
scoped instance {ι : Type*} : AddCommGroup (ι →₀ ℝ) := inferInstance
scoped instance {ι : Type*} : Module ℝ (ι →₀ ℝ) := inferInstance

namespace MatrixDegree
open HeckeWeil.AR

variable {P : Paint} {L : Type*} [RankLat L] (D : MatrixDegree P L)

/-- Evaluation of a request on a flag. -/
def eval (q : Request P L) (F : ShaFiniteness.F L) : ℝ :=
  q.1 ⬝ₘ D.spread F + q.toll F

/-- Objective for the variational principle (use at regular flags). -/
def obj (q : Request P L) (F : ShaFiniteness.F L) : ℝ :=
  D.eval q F - size F ^ 2 / 2

/-- Charged Euler payment in the energy inequality. -/
def pay (e : P.Euler) (q r : Request P L) : ℝ :=
  e q.1 r.1 +
    q.tally (fun F => r.1 ⬝ₘ D.spread F) +
    r.tally (fun F => q.1 ⬝ₘ D.spread F) +
    q.tally r.toll

/-- Quadratic tax on a mixed request. -/
def tax (q : Request P L) : ℝ := D.pay 0 q q

variable (e : P.Euler) (q r s : Request P L)
variable (X Y : P.Swatch) (F G : ShaFiniteness.F L) (a : ℝ)
variable {ι κ : Type*}

/-! ## Evaluation -/

@[simp] theorem eval_at_zero : D.eval q 0 = 0 := by simp [eval]
@[simp] theorem obj_at_zero : D.obj q 0 = 0 := by simp [obj]
@[simp] theorem eval_bare : D.eval (bare X) F = X ⬝ₘ D.spread F := by simp [eval]
@[simp] theorem eval_atom : D.eval (atom F a) G = a * pair F G := by simp [eval]
@[simp] theorem eval_zero : D.eval 0 F = 0 := by simp [eval]

@[simp] theorem eval_add : D.eval (q+r) F = D.eval q F + D.eval r F := by
  rw [eval, Prod.fst_add, Paint.dot_add_left, Request.add_toll]
  exact add_add_add_comm ..

@[simp] theorem eval_smul : D.eval (a • q) F = a * D.eval q F := by
  rw [eval, Prod.smul_fst, Paint.dot_smul_left, Request.smul_toll, ← mul_add]
  rfl

def evalLinear (F : ShaFiniteness.F L) : Request P L →ₗ[ℝ] ℝ where
  toFun q := D.eval q F
  map_add' _ _ := D.eval_add ..
  map_smul' _ _ := D.eval_smul ..

@[simp] theorem evalLinear_apply : D.evalLinear F q = D.eval q F := rfl
@[simp] theorem eval_neg : D.eval (-q) F = -D.eval q F := map_neg (D.evalLinear F) q

@[simp] theorem eval_sub : D.eval (q-r) F = D.eval q F - D.eval r F :=
  map_sub (D.evalLinear F) q r

theorem eval_sum (u : Finset ι) (p : ι → Request P L) :
    D.eval (∑ i ∈ u, p i) F = ∑ i ∈ u, D.eval (p i) F :=
  map_sum (D.evalLinear F) p u

theorem obj_add : D.obj (q+r) F = D.obj q F + D.eval r F := by
  rw [obj, eval_add, obj, add_sub_right_comm]

/-! ## Pay -/

theorem pay_comm {e : P.Euler} (h : ∀ X Y, e X Y = e Y X) (q r : Request P L) :
    D.pay e q r = D.pay e r q := by
  rw [pay, pay, h, add_right_comm (e _ _), Request.tally_toll_comm]

theorem pay_zeroEuler_comm : D.pay 0 q r = D.pay 0 r q :=
  D.pay_comm (fun _ _ => rfl) q r

theorem pay_eq_left :
    D.pay e q r =
      e q.1 r.1 + r.tally (fun F => q.1 ⬝ₘ D.spread F) + q.tally (D.eval r) := by
  rw [pay, add_right_comm (e _ _), add_assoc, ← Request.tally_add]
  rfl

theorem pay_eq_right :
    D.pay e q r =
      e q.1 r.1 + q.tally (fun F => r.1 ⬝ₘ D.spread F) + r.tally (D.eval q) := by
  rw [pay, add_assoc, Request.tally_toll_comm, ← Request.tally_add]
  rfl

theorem pay_euler :
    D.pay e q r = e q.1 r.1 + D.pay 0 q r := by
  rw [pay_eq_left, D.pay_eq_left 0, Biform.zero_apply, zero_add, add_assoc]

@[simp] theorem pay_atom_left : D.pay e (atom F a) q = a * D.eval q F := by
  simp [pay_eq_left]

@[simp] theorem pay_atom_right : D.pay e q (atom F a) = a * D.eval q F := by
  simp [pay_eq_right]

theorem pay_bare_left : D.pay e (bare X) q =
    e X q.1 + q.tally (fun F => X ⬝ₘ D.spread F) := by simp [pay_eq_left]

theorem pay_bare_right : D.pay e q (bare Y) =
    e q.1 Y + q.tally (fun F => Y ⬝ₘ D.spread F) := by simp [pay_eq_right]

@[simp] theorem pay_bare_bare :
    D.pay e (bare X) (bare Y) = e X Y := by simp [pay_bare_right]

@[simp] theorem pay_zero_left : D.pay e 0 q = 0 := by simp [pay_eq_left]
@[simp] theorem pay_zero_right : D.pay e q 0 = 0 := by simp [pay_eq_right]

@[simp] theorem pay_add_left :
    D.pay e (q+r) s = D.pay e q s + D.pay e r s := by
  simp only [pay_eq_left, Prod.fst_add, Biform.add_left, Paint.dot_add_left,
    Request.tally_add, Request.add_tally]
  rw [add_add_add_comm (e _ _), add_add_add_comm (_ + _)]

@[simp] theorem pay_add_right :
    D.pay e q (r+s) = D.pay e q r + D.pay e q s := by
  simp only [pay_eq_right, Prod.fst_add, Biform.add_right, Paint.dot_add_left,
    Request.tally_add, Request.add_tally]
  rw [add_add_add_comm (e _ _), add_add_add_comm (_ + _)]

@[simp] theorem pay_smul_left :
    D.pay e (a • q) r = a * D.pay e q r := by
  simp only [pay_eq_left, Prod.smul_fst, Biform.smul_left, Paint.dot_smul_left,
    Request.tally_mul, Request.smul_tally, mul_add]

@[simp] theorem pay_smul_right :
    D.pay e q (a • r) = a * D.pay e q r := by
  simp only [pay_eq_right, Prod.smul_fst, Biform.smul_right, Paint.dot_smul_left,
    Request.tally_mul, Request.smul_tally, mul_add]

def payLeft : Request P L →ₗ[ℝ] ℝ where
  toFun q := D.pay e q r
  map_add' _ _ := D.pay_add_left ..
  map_smul' _ _ := D.pay_smul_left ..

def payRight : Request P L →ₗ[ℝ] ℝ where
  toFun r := D.pay e q r
  map_add' _ _ := D.pay_add_right ..
  map_smul' _ _ := D.pay_smul_right ..

@[simp] theorem payLeft_apply : D.payLeft e r q = D.pay e q r := rfl
@[simp] theorem payRight_apply : D.payRight e q r = D.pay e q r := rfl

@[simp] theorem pay_neg_left : D.pay e (-q) r = -D.pay e q r :=
  map_neg (D.payLeft e r) q

@[simp] theorem pay_neg_right : D.pay e q (-r) = -D.pay e q r :=
  map_neg (D.payRight e q) r

@[simp] theorem pay_sub_left : D.pay e (q-r) s = D.pay e q s - D.pay e r s :=
  map_sub (D.payLeft e s) q r

@[simp] theorem pay_sub_right : D.pay e q (r-s) = D.pay e q r - D.pay e q s :=
  map_sub (D.payRight e q) r s

theorem pay_sum_left (u : Finset ι) (p : ι → Request P L) :
    D.pay e (∑ i ∈ u, p i) r = ∑ i ∈ u, D.pay e (p i) r :=
  map_sum (D.payLeft e r) p u

theorem pay_sum_right (u : Finset ι) (p : ι → Request P L) :
    D.pay e q (∑ i ∈ u, p i) = ∑ i ∈ u, D.pay e q (p i) :=
  map_sum (D.payRight e q) p u

/-! ## Tax -/

@[simp] theorem tax_zero : D.tax 0 = 0 := D.pay_zero_left ..
@[simp] theorem tax_bare : D.tax (bare X) = 0 := D.pay_bare_bare ..
@[simp] theorem tax_neg : D.tax (-q) = D.tax q := by simp [tax]

theorem tax_smul : D.tax (a • q) = a^2 * D.tax q := by
  simp [tax, pow_two, mul_assoc]

theorem tax_add : D.tax (q+r) = D.tax q + 2 * D.pay 0 q r + D.tax r := by
  rw [tax, pay_add_left, pay_add_right, pay_add_right, D.pay_zeroEuler_comm r q,
    two_mul, tax, tax, add_assoc, add_assoc, add_assoc]

theorem tax_atom : D.tax (atom F a) = a^2 * size F ^ 2 := by
  rw [tax, pay_atom_left, eval_atom, pair_self, pow_two a, mul_assoc]

/-! ## Formulas for indexed charges -/

variable [Fintype ι] [Fintype κ]

theorem eval_ask (U : ι → ShaFiniteness.F L) (a : ι → ℝ) (F : ShaFiniteness.F L) :
    D.eval (ask X U a) F = X ⬝ₘ D.spread F + ∑ i, a i * pair (U i) F := by
  rw [eval, ask_fst, Request.ask_toll]

theorem eval_bid (U : ι → L) (a : ι → ℝ) (F : ShaFiniteness.F L) :
    D.eval (bid X U a) F = X ⬝ₘ D.spread F + ∑ i, a i * pair (ShaFiniteness.indic (U i)) F :=
  D.eval_ask ..

theorem pay_ask (U : ι → ShaFiniteness.F L) (V : κ → ShaFiniteness.F L) (a : ι → ℝ) (b : κ → ℝ) :
    D.pay e (ask X U a) (ask Y V b) =
      e X Y +
      (∑ i, a i * (Y ⬝ₘ D.spread (U i))) +
      (∑ j, b j * (X ⬝ₘ D.spread (V j))) +
      (∑ i, ∑ j, a i * b j * pair (U i) (V j)) := by
  simp only [pay, ask_fst, Request.ask_tally, Request.ask_toll, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [pair_comm, mul_assoc])

theorem pay_bid (U : ι → L) (V : κ → L) (a : ι → ℝ) (b : κ → ℝ) :
    D.pay e (bid X U a) (bid Y V b) =
      e X Y +
      (∑ i, a i * (Y ⬝ₘ D.d (U i))) +
      (∑ j, b j * (X ⬝ₘ D.d (V j))) +
      (∑ i, ∑ j, a i * b j * len (U i ⊓ V j)) := by
  have h (x y : L) : pair (ShaFiniteness.indic x) (ShaFiniteness.indic y) = len (x ⊓ y) :=
    pair_ind (X := ShaFiniteness.F L) x y
  simp only [bid, pay_ask, spread_indic, h]

theorem tax_ask (U : ι → ShaFiniteness.F L) (a : ι → ℝ) :
    D.tax (ask X U a) =
      2 * (∑ i, a i * (X ⬝ₘ D.spread (U i))) +
      ∑ i, ∑ j, a i * a j * pair (U i) (U j) := by
  rw [tax, pay_ask, Biform.zero_apply, zero_add, two_mul]

theorem tax_bid (U : ι → L) (a : ι → ℝ) :
    D.tax (bid X U a) =
      2 * (∑ i, a i * (X ⬝ₘ D.d (U i))) +
      ∑ i, ∑ j, a i * a j * len (U i ⊓ U j) := by
  rw [tax, pay_bid, Biform.zero_apply, zero_add, two_mul]

end MatrixDegree
end OAI.NumberTheory.BSD.Paints
