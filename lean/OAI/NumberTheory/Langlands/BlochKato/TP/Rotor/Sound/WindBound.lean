module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Bounds on winds

Trace and recurrence coefficients grow at most exponentially in the
log norm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.Sound

open TimeGroup Matrix

private def growth {S : Type} (n : S → ℝ) (hn : ∀ x, 2 ≤ n x) :
    Subring (S → ℝ) where
  carrier := {f | ∃ c : ℕ, ∀ x, |f x| ≤ n x ^ c}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro f ⟨c,hc⟩
    exact ⟨c, by simpa⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b + 1, fun x => (abs_add_le _ _).trans ?_⟩
    have h1 : 1 ≤ n x := le_trans (by norm_num) (hn x)
    calc
      _ ≤ n x ^ max a b + n x ^ max a b := add_le_add
        ((ha x).trans (pow_le_pow_right₀ h1 (le_max_left ..)))
        ((hb x).trans (pow_le_pow_right₀ h1 (le_max_right ..)))
      _ ≤ _ := by
        rw [pow_succ, ← mul_two]
        exact mul_le_mul_of_nonneg_left (hn _) (pow_nonneg (by linarith) _)
  mul_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b, fun x => ?_⟩
    rw [Pi.mul_apply, abs_mul, pow_add]
    gcongr
    · exact le_trans (abs_nonneg _) (ha x)
    · exact ha x
    · exact hb x

variable {K : Type} [Group K] [TopologicalSpace K] {p : ℕ} [Fact p.Prime]
  {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] [CompactSpace K]
  {R : Rotor K p (D × I)}

theorem growth_bound (h : R.Sound) :
    ∃ C : ℕ, ∀ (z : TimeGroup K) (d : ℝ), 2 ≤ d → 1 ≤ scale z → scale z ≤ d →
      (∀ i j : I, |sumDiag (R.X z) i j| ≤ d ^ C) ∧
      (∀ i : Fin (Fintype.card (D × I)),
        let P := (R.X z).charpoly
        |P.coeff 0 * P.coeff (i.val + 1)| ≤ d ^ C) := by
  let S := {x : TimeGroup K × ℝ // 2 ≤ x.2 ∧ 1 ≤ scale x.1 ∧ scale x.1 ≤ x.2}
  let n (x : S) := x.val.2
  let G := growth n (fun x => x.property.1)
  have ent (i j) : (fun x : S => R.X x.val.1 i j) ∈ G := by
    obtain ⟨c, -, hc⟩ := h.X_bound
    obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨b,hb⟩ := exists_nat_gt R.rate
    refine ⟨a+b, ?_⟩
    rintro ⟨⟨z,d⟩,hd,h1,h2⟩
    change 2 ≤ d at hd
    refine (hc z i j).trans ?_
    show _ ≤ d ^ _
    rw [pow_add]
    refine mul_le_mul (ha.le.trans (pow_le_pow_left₀ (by norm_num) hd _)) ?_
      (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    apply le_trans _ (pow_le_pow_left₀ (scale_pos z).le h2 b)
    unfold scale
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_right hb.le (Real.exp_le_exp.mp ?_)
    rw [Real.exp_zero]
    exact h1
  let A : Matrix (D × I) (D × I) G := of fun i j => ⟨_, ent i j⟩
  let Test := I × I ⊕ Fin (Fintype.card (D × I))
  let f : Test → G
    | .inl (i,j) => sumDiag A i j
    | .inr i => A.charpoly.coeff 0 * A.charpoly.coeff (i.val+1)
  have bf (t : Test) : ∃ c : ℕ, ∀ x : S, |(f t).val x| ≤ n x ^ c := (f t).property
  choose c hc using bf
  refine ⟨Finset.univ.sup c, fun z d hd h1 h2 => ?_⟩
  let x : S := ⟨(z,d), hd,h1,h2⟩
  let π : G →+* ℝ := (Pi.evalRingHom _ x).comp G.subtype
  have ap : A.map π = R.X z := rfl
  have b t : |π (f t)| ≤ d ^ Finset.univ.sup c :=
    (hc t x).trans (pow_le_pow_right₀ (show 1 ≤ d by linarith)
      (Finset.le_sup (Finset.mem_univ t)))
  rw [← ap]
  constructor
  · intro i j
    simp only [sumDiag, of_apply, map_apply, ← map_sum]
    exact b (.inl (i,j))
  · intro i
    dsimp only
    rw [charpoly_map, Polynomial.coeff_map, Polynomial.coeff_map, ← map_mul]
    exact b (.inr i)

end OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.Sound
