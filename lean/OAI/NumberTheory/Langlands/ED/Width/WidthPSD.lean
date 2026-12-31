module

public import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import Mathlib.Analysis.Matrix.PosDef

/-!
# Decomposition into squares

PSD widths are generated as a monoid by rational row-squares.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Width

open Matrix
open scoped ComplexOrder

variable {d : Type} {W : Width d}

lemma Nonneg.exists_pos_diag [Finite d] (h : W.Nonneg) (hw : W ≠ 0) :
    ∃ (i : d) (q : ℚ), 0 < q ∧ W.val i i = q := by
  classical
  let := Fintype.ofFinite d
  obtain ⟨i, hi⟩ : ∃ i, W.val i i ≠ 0 := by
    by_contra! hall
    apply hw
    apply complex_injective
    rw [complex_zero]
    refine Subtype.ext ((PosSemidef.trace_eq_zero_iff h).mp ?_)
    simp [trace, hall]
  let q := (W.val i i).re
  have e : W.val i i = q := by
    have := congrArg QuadraticAlgebra.im (W.hermitian.apply i i)
    ext <;> simp [q] at this ⊢
    linarith
  have hp : 0 < W.complex.val i i := by
    refine lt_of_le_of_ne (PosSemidef.diag_nonneg h) ?_
    exact ((map_ne_zero GaussRat.toComplex).mpr hi).symm
  refine ⟨i, q, ?_, e⟩
  simpa [Complex.pos_iff, e] using hp

private lemma pivot [Fintype d] (h : W.Nonneg) {i : d} {q : ℚ} (hq : q ≠ 0)
    (e : W.val i i = q) :
    let V := W - q⁻¹ • sq (W.val i)
    V.Nonneg ∧ V.val i = 0 := by
  classical
  intro V
  have q0 : (q : GaussRat) ≠ 0 := by simpa
  have z : V.val i = 0 := by
    funext j
    simp [V, e, Rat.smul_def, q0]
  refine ⟨?_, z⟩
  let T := 1 - q⁻¹ • vecMulVec (Pi.single i 1) (W.val i)
  have col (U : Width d) : U.val.col i = star (U.val i) := by
    funext j
    exact (U.hermitian.apply j i).symm
  have wt : W.val * T = V.val := by
    simp [T, Matrix.mul_sub, mul_vecMulVec, col, V, sq_val]
  have vt : V.val * T = V.val := by
    simp [T, Matrix.mul_sub, mul_vecMulVec, col, z]
  have hp : W.pull T = V := by
    apply Subtype.ext
    rw [pull_val, Matrix.mul_assoc, wt]
    have := congrArg conjTranspose vt
    rwa [conjTranspose_mul, V.hermitian.eq] at this
  rw [← hp]
  exact h.pull T

lemma smul_sq_eq_nsmul_sq {q : ℚ} (hq : 0 < q) (x : d → GaussRat) :
    ∃ (n : ℕ) (y : d → GaussRat), 0 < n ∧ q • sq x = n • sq y := by
  have hp : 0 < q.num := Rat.num_pos.mpr hq
  have : 0 < q.num.toNat := by omega
  refine ⟨q.den * q.num.toNat, (q.den : ℚ)⁻¹ • x, by positivity, ?_⟩
  have e : ((q.num.toNat : ℕ) : ℚ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [sq_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, e,
    ← Rat.den_mul_eq_num q]
  congr 1
  have : (q.den : ℚ) ≠ 0 := by positivity
  field_simp

lemma Nonneg.mem_of_sq_mem [Finite d] (h : W.Nonneg) (S : AddSubmonoid (Width d))
    (hs : ∀ x, sq x ∈ S) : W ∈ S := by
  classical
  let := Fintype.ofFinite d
  suffices ∀ t : Finset d, (∀ j ∉ t, W.val j = 0) → W ∈ S from this .univ (by simp)
  intro t
  induction t using Finset.strongInductionOn generalizing W with
  | _ t ih =>
    intro ht
    by_cases hw : W = 0
    · exact hw ▸ zero_mem S
    obtain ⟨i, q, hq, e⟩ := h.exists_pos_diag hw
    have hi : i ∈ t := by
      by_contra hn
      have q0 : (q : GaussRat) ≠ 0 := by simpa using hq.ne'
      exact q0 (e.symm.trans (congrFun (ht i hn) i))
    let V := W - q⁻¹ • sq (W.val i)
    obtain ⟨hv, hz⟩ := pivot h hq.ne' e
    have hv' : V ∈ S := by
      refine ih (t.erase i) (Finset.erase_ssubset hi) hv fun j hj => ?_
      by_cases hj' : j = i
      · exact hj'.symm ▸ hz
      have h0 : W.val j = 0 := ht j (fun h => hj (Finset.mem_erase.mpr ⟨hj', h⟩))
      funext k
      simp [V, h0, W.hermitian.apply]
    have eqn : W = V + q⁻¹ • sq (W.val i) := (sub_add_cancel ..).symm
    obtain ⟨n, y, _, ey⟩ := smul_sq_eq_nsmul_sq (inv_pos.mpr hq) (W.val i)
    rw [eqn, ey]
    exact add_mem hv' (nsmul_mem (hs y) n)

lemma Nonneg.exists_sum_sq [Finite d] (h : W.Nonneg) :
    ∃ (n : ℕ) (x : Fin n → d → GaussRat), W = ∑ i, sq (x i) := by
  let S : AddSubmonoid (Width d) :=
    { carrier := {W | ∃ (n : ℕ) (x : Fin n → d → GaussRat), W = ∑ i, sq (x i)}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨n, x, rfl⟩ ⟨m, y, rfl⟩
        refine ⟨n + m, Fin.append x y, ?_⟩
        rw [Fin.sum_univ_add]
        simp }
  exact h.mem_of_sq_mem S fun x => ⟨1, fun _ => x, by simp⟩

end OAI.NumberTheory.Langlands.ED.Width
