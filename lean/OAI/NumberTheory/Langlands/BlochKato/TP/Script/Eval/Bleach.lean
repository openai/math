module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Still
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Bleaching: split prices control displacement leakage

One framed block, two d-tuples of marks and unary sections of width 2.
`mix` evaluates a product: a displacement (positive combination y−x) times
a complementary (negative combination −x−y), i.e. a split section.
`bleach`: mix against a scalar combination of two complementary sections.
Choose the coefficient to turn this into reading displacement up to unit;
`bleach_bound` shows that controlling the lengths of joint images suffices
to control leakages after unit normalization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar

variable [Division] {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable {d e : Type} [Fintype d] [Fintype e] {D E : C}

variable [TorsionData] [TorsionLaws]

namespace Still
section

variable (z : Still (d ⊕ d) D)

def mix (v : Vect d) (f g : P → K0) :=
  z.look ((quad (-v)).sum (quad v)) (mixFn (-v) v f g)

def bleach (v : Vect d) (c : k C) (f : P → K0) :=
  z.mix v f (Pattern.col false) + c • z.mix v f (Pattern.col true)

/-- Images of a small batch through the scalar mixture cost at most ε
more than one copy of the input A. -/
def Billed [Abel C] [Measured C] (v : Vect d) (A : Sb D) (ε : ℝ) : Prop :=
  ∀ c f, f ∈ unary 2 → ∃ S : Sb D, rk S ≤ rk A + ε ∧
    (z.bleach v c f).Sends A S ∧
    ∀ i, (z.bleach v c (Pattern.col i)).Sends A S

end
section

variable (x : Still d D)

def mono (w : Vect d) (f : P → K0) :=
  x.val 0 (twice w) (pull w f)

def bleachPivot (w : Vect d) (c : k C) :=
  x.mono w (Pattern.col false) + c • x.mono w (Pattern.col true)

lemma exists_pivot [OpenSea C] (w) : ∃ c, IsUnit (x.bleachPivot w c) := by
  by_contra! h
  exact Set.not_countable_univ ((OpenSea.pivot _ (x.pair w (zero_add _).symm)).mono
    (fun c _ => h c))

end
variable (z : Still (d ⊕ d) D) [OpenSea C]

lemma bleach_bridge (v : Vect d) :
    ∃ (c : k C) (r : z.Rˣ), ∀ f ∈ unary 2,
      z.bleach v c f = z.op (↑r * z.mono (plusV (-v) v) f) := by
  let p := plusV (-v) v
  let n := minusV (-v) v
  obtain ⟨c, t, ht⟩ := z.exists_pivot n
  obtain ⟨u, hu⟩ := z.shift_aux (twice p) 0 (twice n)
  rw [zero_add, add_comm (twice n), sub_zero] at hu
  refine ⟨c, u*t, fun f hf => ?_⟩
  have a : pull p f ∈ gamma (twice p) := gamma_of_unary hf p
  have eq (i) :
      z.mix v f (Pattern.col i) = z.op
        (z.mono p f * (↑u * z.mono n (Pattern.col i))) := by
    rw [mix, ← mix_sq]
    change z.op (z.val _ _ (pull p f * rowPair n i)) = _
    rw [z.mul (V := twice p), hu _ (rowPair_mem n i)]
    · rfl
    · rwa [sub_zero]
    · simpa [p, n] using rowPair_mem n i
  rw [bleach, eq, eq, Units.val_mul, ht, ← map_smul, ← map_add]
  congr 1
  unfold bleachPivot
  conv_rhs => rw [mul_comm, mul_add, mul_add, mul_smul_comm, mul_smul_comm]

end Still

variable [Abel C]

omit [Division] [TorsionData] [TorsionLaws] in
lemma k_send (c : k C) (A : Sb D) :
    (algebraMap (k C) (Mor D D) c).Sends A A := by
  change (Sea.act D c).Sends A A
  intro x hx
  obtain ⟨y, rfl⟩ := Sb.mem_iff.mp hx
  rw [← Mor.seq_apply, ← Sea.natural, Mor.seq_apply]
  exact A.incl_mem _

namespace Still
variable [Measured C] [OpenSea C] (z : Still (d ⊕ d) D)

lemma bleach_bound (v : Vect d) :
    ∃ r : z.Rˣ, ∀ A ε, z.Billed v A ε → ∀ f ∈ unary 2,
      gap ((z.op (↑r * z.mono (plusV (-v) v) f)).push A) A ≤ ε := by
  let p := plusV (-v) v
  obtain ⟨a, u, hu⟩ := z.exists_pivot p
  obtain ⟨c, r, h⟩ := z.bleach_bridge v
  refine ⟨u⁻¹, fun A ε b f hf => ?_⟩
  obtain ⟨S, price, s, t⟩ := b c _ hf
  let scale := z.op (u⁻¹ * (↑r⁻¹ : z.R))
  have sent : (z.op (↑r * ↑u)).Sends A S := by
    rw [hu, bleachPivot, mul_add, mul_smul_comm, map_add, map_smul]
    rw [← h _ (col_mem _), ← h _ (col_mem _), Algebra.smul_def]
    intro x hx
    rw [Mor.add_apply, Mor.mul_apply]
    exact S.add_mem (t _ hx) (k_send _ S (t _ hx))
  have key (x) (hx : (z.op (↑r * x)).Sends A S) :
      (z.op (↑u⁻¹ * x)).push A ≤ scale.push S := by
    have g : z.op (↑r * x) ≫ₐ scale = z.op (↑u⁻¹ * x) := by
      unfold scale
      rw [← Mor.mul_def, ← map_mul, mul_assoc, Units.inv_mul_cancel_left]
    rw [← g, Mor.seq_push]
    exact scale.push_mono (Mor.push_le_iff.mpr hx)
  have pa := key _ sent
  rw [Units.inv_mul, map_one, Mor.one_def, Mor.aid_push] at pa
  have ps : rk (scale.push S) ≤ rk S := by simpa [gap] using scale.gap_push S ⊥
  rw [gap_eq, sub_le_iff_le_add']
  rw [h _ hf] at s
  exact (rk_mono (sup_le (key _ s) pa)).trans (ps.trans price)

end Still

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
