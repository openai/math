module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Bleach
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.TPAPI
import OAI.NumberTheory.Langlands.ED.Diagonal

/-!
# Displacement leakage from coordinate bleaching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar Matrix
open Matrix
variable {d : Type} [Fintype d]

open Classical in
def step (m : ℕ) (i : d) : Vect d := Pi.single i m

lemma twice_corner (m : ℕ) :
    ss d m + ss d m = ∑ i : d, twice (step m i) := by
  classical
  apply Subtype.ext
  ext i j : 1
  simp [ss, twice, Width.diag_val, Matrix.diagonal_apply, step, Rat.smul_def,
    Matrix.sum_apply, Pi.single_apply]
  split <;> simp [sq, two_mul]

def deltaV (v : Vect d) : Vect (d ⊕ d) := plusV (-v) v

lemma delta_twice (v : Vect d) :
    (twice v).pull (minus d) = twice (deltaV v) := by
  classical
  rw [twice, Width.smul_pull, Width.sq_pull]
  have : v ᵥ* minus d = deltaV v := by
    funext i
    cases i <;> simp [vecMul, dotProduct, minus, deltaV, plusV]
  rw [this]
  rfl

lemma delta_dot (v : Vect d) (x) :
    deltaV v ⬝ᵥ x = v ⬝ᵥ (x ∘ Sum.inr - x ∘ Sum.inl) := by
  rw [deltaV, plusV_dot, neg_dotProduct, dotProduct_sub]
  abel

variable [Division] [TorsionData]

def stripe (m : ℕ) (g : d → P → K0) : Fun d := ∏ i, pull (step m i) (g i)

/-- Bookkeeping count of factors in a Künneth expansion. -/
inductive Coupons (m : ℕ) : Fun d → ℕ → Prop
| term (c : K0) (g) (h : ∀ i, g i ∈ unary 2) :
    Coupons m (c • stripe m g) (Fintype.card d)
| add {f g i j} : Coupons m f i → Coupons m g j → Coupons m (f+g) (i+j)

variable [TorsionLaws]

lemma coupons [Division.Laws] {m} (hm : 0 < m) {f : Fun d}
    (hf : f ∈ gamma (ss d m + ss d m)) : ∃ n, Coupons m f n := by
  classical
  let M (a : P) : Matrix d d P := diagonal (fun _ => a)
  have w : ss d m + ss d m = (Width.diag (fun _ => 2)).pull (M m) := by
    apply Subtype.ext
    ext i j : 1
    simp [ss, M, Width.diag_val, Width.pull_val, diagonal_apply]
    split <;> ring
  rw [w] at hf
  have hn : (m : P) ≠ 0 := by exact_mod_cast hm.ne'
  have ab : M m * M (m:P)⁻¹ = 1 := by
    simp [M, hn, diagonal_mul_diagonal]
  refine gamma_diag_induction _ _ ab (mul_eq_one_comm.mp ab) _ hf
    (motive := fun f => ∃ n, Coupons m f n) ?_ ?_
  · intro g hg c
    have : (fun x => c * ∏ i, g i ((M m *ᵥ x) i)) = c • stripe m g := by
      funext x
      simp [M, stripe, pull, step, dotProduct, Pi.single_apply]
    rw [this]
    exact ⟨_, .term c g hg⟩
  · rintro _ _ ⟨_, h⟩ ⟨_, k⟩
    exact ⟨_, .add h k⟩

variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C] {D : C}

namespace Still
variable [OpenSea C]

lemma prod_unit (z : Still d D) {I : Type} (w : I → Width d)
    (r : I → z.Rˣ) (s : Finset I) :
    ∃ u : z.Rˣ, ∀ f : I → Fun d, (∀ i, f i ∈ gamma (w i)) →
      ↑u * z.val 0 (∑ i ∈ s, w i) (∏ i ∈ s, f i) = ∏ i ∈ s, ↑(r i) * z.val 0 (w i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => by simp [z.one]⟩
  | @insert i s hi ih =>
    obtain ⟨u, e⟩ := ih
    obtain ⟨v, h⟩ := z.shift_aux (w i) 0 (∑ j ∈ s, w j)
    rw [zero_add, sub_zero, add_comm _ (w i)] at h
    refine ⟨v⁻¹ * (r i * u), fun f hf => ?_⟩
    have p : ∏ j ∈ s, f j ∈ gamma (∑ j ∈ s, w j) := by
      rw [show ∏ j ∈ s, f j = _ from funext fun x => Finset.prod_apply x s f]
      exact gamma_prod s (fun j _ => hf j)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ← e _ hf]
    rw [z.mul (V := w i), h _ p, Units.val_mul, Units.val_mul]
    · rw [mul_left_comm (z.val 0 _ _), mul_assoc, mul_left_comm _ (v : z.R),
        Units.inv_mul_cancel_left]
      ring
    · simpa using hf i
    · simpa

variable (z : Still (d ⊕ d) D)

section
omit [OpenSea C]

def displacement (W : Width d) (u : z.Rˣ) : Fun d →ₗ[K0] z.R where
  toFun f := ↑u * z.val 0 (W.pull (minus d)) (fun x => f (x ∘ Sum.inr - x ∘ Sum.inl))
  map_add' f g := by
    change ↑u * z.val _ _ ((fun x => f _) + (fun x => g _)) = _
    rw [map_add, mul_add]
  map_smul' c f := by
    change ↑u * z.val _ _ (c • (fun x => f _)) = _
    rw [map_smul, mul_smul_comm]; rfl

end

lemma displacement_stripe (m) (r : d → z.Rˣ) :
    ∃ u : z.Rˣ, ∀ g : d → P → K0, (∀ i, g i ∈ unary 2) →
      z.displacement (ss d m + ss d m) u (stripe m g) =
        ∏ i, ↑(r i) * z.mono (deltaV (step m i)) (g i) := by
  obtain ⟨u, h⟩ := z.prod_unit (fun i : d => twice (deltaV (step m i))) r Finset.univ
  refine ⟨u, fun g hg => ?_⟩
  have e : (ss d m + ss d m).pull (minus d) = ∑ i, twice (deltaV (step m i)) := by
    rw [twice_corner, ← Width.pullLinear_apply (R:=ℚ), map_sum]
    simp [Width.pullLinear_apply, delta_twice]
  change ↑u * z.val _ _ _ = _
  rw [e]
  have a : (fun x => stripe m g (x ∘ Sum.inr - x ∘ Sum.inl)) =
      ∏ i, pull (deltaV (step m i)) (g i) := by
    funext x
    simp [stripe, pull, delta_dot]
  rw [a]
  exact h _ (fun i => gamma_of_unary (hg i) _)

end Still
variable [Abel C] [Measured C]

namespace Tide
variable (z : Tide D) (A : Sb D)
omit [Division] [TorsionData] [TorsionLaws]

def loss (a : z.R) := gap ((z.op a).push A) A

lemma loss_one : z.loss A 1 = 0 := by simp [loss, Mor.one_def]

lemma loss_mul (a b) : z.loss A (a*b) ≤ z.loss A a + z.loss A b := by
  unfold loss
  rw [map_mul, Mor.mul_def, Mor.seq_push, add_comm]
  exact (gap_triangle _ _ _).trans (add_le_add_left ((z.op a).gap_push _ _) _)

lemma loss_add (a b) : z.loss A (a+b) ≤ z.loss A a + z.loss A b := by
  simp only [loss, Mor.gap_push_eq_rk, map_add, Mor.add_seq, Mor.seq_add]
  exact Length.rk_add_le ..

lemma loss_smul (c : K0) (a) : z.loss A (c • a) ≤ z.loss A a := by
  rw [← algebraMap_smul (k C), Algebra.smul_def]
  refine (z.loss_mul ..).trans ?_
  rw [add_le_iff_nonpos_left, loss, z.op.commutes]
  unfold gap
  rw [inf_eq_left.mpr (Mor.push_le_iff.mpr (k_send _ _)), sub_self]

lemma loss_prod {I : Type} (f : I → z.R) (s : Finset I) :
    z.loss A (∏ i ∈ s, f i) ≤ ∑ i ∈ s, z.loss A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [loss_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (z.loss_mul ..).trans (add_le_add le_rfl ih)

end Tide

lemma Still.displacement_bound [OpenSea C] (z : Still (d ⊕ d) D) (m : ℕ) :
    ∃ u : z.Rˣ, ∀ A ε, (∀ i, z.Billed (step m i) A ε) →
      ∀ f n, Coupons m f n →
      z.loss A (z.displacement (ss d m + ss d m) u f) ≤ n * ε := by
  choose r h using fun i : d => z.bleach_bound (step m i)
  obtain ⟨u, hu⟩ := z.displacement_stripe m r
  refine ⟨u, fun A ε b f n hc => ?_⟩
  induction hc with
  | add _ _ ih jh =>
    rw [map_add, Nat.cast_add, add_mul]
    exact (z.loss_add ..).trans (add_le_add ih jh)
  | term c g hg =>
    rw [map_smul, hu g hg]
    refine (z.loss_smul ..).trans ((z.loss_prod ..).trans ?_)
    apply le_trans (b := ∑ _ : d, ε) (Finset.sum_le_sum (fun i _ => h i A ε (b i) _ (hg i)))
    simp

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
