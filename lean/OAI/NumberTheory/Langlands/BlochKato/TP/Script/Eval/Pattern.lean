module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Paired
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Chip

/-!
# Expansions for translated mixed matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ED.Code
variable {d : Type} [Fintype d] [Division] [TorsionData] [Phases]

variable [PhaseLaws]

omit [Division] [TorsionData] in
lemma shift_mixFn (v z : Vect d) (p q c) :
    shift ((quad v).sum (quad z)) c (mixFn v z p q) =
      mixFn v z (ushift 2 (plusV v z ⬝ᵥ c) p) (ushift 2 (minusV v z ⬝ᵥ c) q) := by
  rw [mixFn, ← mix_sq, shift_mul, twice, twice, shift_pull_eq, shift_pull_eq]
  rfl

variable [TorsionLaws] [UnaryLaws]
  {l r : Lens (Vect d)} {m : Pattern l r} {neg : Bool}

lemma expand_chip (hm : m.Expands neg) (c c' : Vect d) :
    ∃ p q : Bool → P → K0, (∀ j, p j ∈ unary 2) ∧ (∀ i, q i ∈ unary 2) ∧
      ∀ i j, mixFn l.v (if neg then -r.v else r.v) (p j) (q i) =
        ∑ k, crossFn (chip l c (m.left j k)) (chip r c' (m.right i k)) := by
  let z := if neg then -r.v else r.v
  let b := plusV c c'
  refine ⟨fun j => ushift 2 (plusV l.v z ⬝ᵥ b) (Pattern.row j),
    fun i => ushift 2 (minusV l.v z ⬝ᵥ b) (Pattern.col i),
    fun j => unary_shift (row_mem j) _, fun i => unary_shift (col_mem i) _, fun i j => ?_⟩
  rw [← shift_mixFn]
  have e : mixFn l.v z (Pattern.row j) (Pattern.col i) =
      ∑ k, crossFn (pull l.v (l.theta (m.left j k))) (pull r.v (r.theta (m.right i k))) := by
    funext x
    simp only [mixFn, Pi.mul_apply, pull, plusV_dot, minusV_dot, Finset.sum_apply, crossFn]
    rw [hm.sum_eq]
    cases neg <;> simp [z, neg_dotProduct]
  have wl : quad l.v = band l := by simp [band, Lens.width, hm.left, quad]
  have wr : quad z = band r := by
    unfold z
    split <;> simp [quad_neg, band, Lens.width, hm.right] <;> rfl
  rw [e, wl, wr, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => shift_sum ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
