module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Geometry.Geometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open BSD.Common Abelian

variable (A : AV ℚ)

private theorem entries (i j : A.MarkIdx) :
    ∃ b : Branch, b.integral = A.perG i j := by
  have h : A.G.expOver ℝ (A.markLog j) ∈ (A.G.extend ℚ ℝ).range := by
    cases j with
    | inl j =>
        rw [A.markLog_inl, (A.G.mem_realLattice _).mp (A.realBasisG j).property]
        exact zero_mem _
    | inr j =>
        rw [A.markLog_inr, A.exp_logP]
        exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := Geometry.log (A.basisG.coord i) _ h
  exact ⟨b, hb.trans (LinearMap.congr_fun (A.G.lieBasisBC_coord _ _ _) _).symm⟩

-- Reproduced from OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Rat
private theorem rational_multiple_abs : ∃ q : ℚ, A.B = q * |A.perG.det| := by
  have hd : (((2 : ℝ) * A.blochMult) ^ A.rank) ≠ 0 := by
    have := A.blochMult_pos
    positivity
  have h : A.period * A.regulator =
      (A.realComponents * |A.perG.det|) / (2 * (A.blochMult : ℝ)) ^ A.rank := by
    rw [eq_div_iff hd, A.component_mul_det]
    ring
  refine ⟨((((A.realComponents : ℚ) / (2 * (A.blochMult : ℚ)) ^ A.rank) *
    Nat.card A.Sha) / ((A.torsCount : ℚ) * A.dual.torsCount))
      * ((∏ᶠ v, A.tamagawa v : ℕ) : ℚ), ?_⟩
  rw [AV.B, h]
  simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_pow, Rat.cast_div]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem determinant :
    ∃ e : Expression, e.2.length = A.dim + A.rank ∧ e.value = A.B := by
  choose b hb using entries A
  obtain ⟨q,hq⟩ := rational_multiple_abs A
  have qp : 0 < q := by
    by_contra! h
    apply A.B_pos.not_ge
    rw [hq]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) (abs_nonneg _)
  let σ : Fin (A.dim + A.rank) ≃ A.MarkIdx := finSumFinEquiv.symm
  let e : Expression := (q, List.ofFn fun i => List.ofFn fun j => b (σ i) (σ j))
  have hn : e.2.length = A.dim + A.rank := List.length_ofFn
  refine ⟨e, hn, ?_⟩
  let τ := (finCongr hn).trans σ
  have hm : e.matrix = A.perG.submatrix τ τ := by
    ext i j
    rw [Expression.matrix, Matrix.of_apply, Matrix.submatrix_apply]
    have hi : e.2[i] = List.ofFn (fun j => b (τ i) (σ j)) := List.getElem_ofFn _
    rw [hi]
    rw [List.getElem?_eq_getElem, List.getElem_ofFn]
    · rw [Option.getD_some, hb]
      rw [show τ j = σ ⟨j.val,(finCongr hn j).isLt⟩ from rfl]
    · simp only [List.length_ofFn]
      exact (finCongr hn j).isLt
  have hf : e.factor = q := ite_eq_left qp
  rw [Expression.value, hf, hm, Matrix.det_submatrix_equiv_self, ← hq]

public theorem period (T : Target) :
    0 < T.X.B ∧ ∃ e : Expression, e.2.length = T.g + T.A.rank ∧ e.value = T.X.B := by
  let A := T.av.av
  rw [Arithmetic.B_eq A T.X, ← (lieBasis_iff A T.g).mp ⟨T.X.b⟩]
  exact ⟨A.B_pos, determinant A⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
