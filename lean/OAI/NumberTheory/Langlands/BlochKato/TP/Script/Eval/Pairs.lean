module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Ray
public import OAI.NumberTheory.Langlands.ED.Row
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pattern.LensMix

/-!
# Unary and mixed sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion
variable {d e : Type} [Fintype d] [Fintype e]

abbrev Vect (d : Type) := d → P

def pull (v : Vect d) (f : P → K0) : Fun d :=
  fun x => f (v ⬝ᵥ x)

def crossFn (f : Fun d) (g : Fun e) : Fun (d ⊕ e) :=
  fun x => f (x ∘ Sum.inl) * g (x ∘ Sum.inr)

def plusV (v : Vect d) (w : Vect e) : Vect (d ⊕ e) := Sum.elim v w
def minusV (v : Vect d) (w : Vect e) : Vect (d ⊕ e) := plusV v (-w)

def mixFn (v : Vect d) (w : Vect e) (f g : P → K0) : Fun (d ⊕ e) :=
  pull (plusV v w) f * pull (minusV v w) g

def rot (v : Vect d) : Vect d := (1 + GaussRat.I) • v
def quad (v : Vect d) : Width d := (4 : ℚ) • Width.sq v

variable (v : Vect d) (w : Vect e)

lemma plusV_dot (x) :
    plusV v w ⬝ᵥ x = v ⬝ᵥ (x ∘ Sum.inl) + w ⬝ᵥ (x ∘ Sum.inr) := by
  rw [dotProduct, Fintype.sum_sum_type]
  rfl

lemma minusV_dot (x) :
    minusV v w ⬝ᵥ x = v ⬝ᵥ (x ∘ Sum.inl) - w ⬝ᵥ (x ∘ Sum.inr) := by
  rw [minusV, plusV_dot, neg_dotProduct, sub_eq_add_neg]

lemma rot_dot (x) : rot v ⬝ᵥ x = (1 + GaussRat.I) * (v ⬝ᵥ x) :=
  smul_dotProduct ..

section
omit [Fintype d] [Fintype e]

lemma twice_rot : twice (rot v) = quad v := by
  apply Subtype.ext
  ext i j : 1
  have e : (1 + star GaussRat.I) * (1 + GaussRat.I) = 2 := by
    rw [← one_add_one_eq_two]
    have h : (1 : P).re = 1 := rfl
    have i : (1 : P).im = 0 := rfl
    ext <;> simp [GaussRat.I, h, i]
  simp [twice, rot, quad, Rat.smul_def]
  linear_combination 2 * star (v i) * v j * e

lemma quad_neg : quad (-v) = quad v := by simp [quad]

lemma mix_sq :
    twice (plusV v w) + twice (minusV v w) = (quad v).sum (quad w) := by
  apply Subtype.ext
  ext (i|i) (j|j) : 1 <;>
    simp [twice, minusV, plusV, quad, Rat.smul_def] <;> ring

end

variable [Division] [TorsionData]

def rowPair (v : Vect d) (i : Bool) := pull v (Pattern.col i)

variable [TorsionLaws]

lemma col_mem (i) : Pattern.col i ∈ unary 2 := by
  cases i
  · simpa [Pattern.col, pow_two, one_add_one_eq_two] using unary_mul unary_theta unary_theta
  · exact unary_thetaX

lemma row_mem (i) : Pattern.row i ∈ unary 2 := by
  cases i
  · exact neg_mem (col_mem true)
  · exact col_mem false

lemma rowPair_mem (i) : rowPair v i ∈ gamma (twice v) :=
  gamma_of_unary (col_mem i) v

lemma mixFn_mem {f g} (hf : f ∈ unary 2) (hg : g ∈ unary 2) :
    mixFn v w f g ∈ gamma ((quad v).sum (quad w)) := by
  rw [← mix_sq]
  exact gamma_mul (gamma_of_unary hf _) (gamma_of_unary hg _)

lemma emit_rowPair_false (W) :
    emit W (W + twice v) (rowPair v false) = Division.sqS W v := by
  apply TorsionLaws.injective
  rw [eval_emit, Division.sqS, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
    TorsionLaws.eval_id, mul_one]
  · funext x
    rw [TorsionLaws.eval_pull, TorsionLaws.eval_s]
    rfl
  · rw [add_sub_cancel_left]
    exact rowPair_mem ..

lemma emit_rowPair_true (W) :
    emit W (W + twice v) (rowPair v true) = Division.sqT W v := by
  apply TorsionLaws.injective
  rw [eval_emit, Division.sqT, Division.sqArrow, arEval_castArrow, TorsionLaws.eval_tensor,
    TorsionLaws.eval_id, mul_one]
  · funext x
    rw [TorsionLaws.eval_pull, TorsionLaws.eval_t]
    rfl
  · rw [add_sub_cancel_left]
    exact rowPair_mem ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
