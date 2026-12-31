module

public import OAI.NumberTheory.Langlands.Bose.Columns.Book
import OAI.NumberTheory.Langlands.Bose.Forest.ForestLimit
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Interval

/-!
# Inserting a column

Express its observable via each old basis (Cramer's rule). Back up the
observable at the intersection for each such path (`Forest.insert`).
Pointwise: the interval of levels charged, from the best path value to
the new column value, has length at most the gain in maximum basis
weight. Indeed take a maximizing old basis, swap in the new column
at the lowest step of its path.

So price gain is bounded by gain of the proposed formula.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Columns.Book

open _root_.MeasureTheory Tensor

variable {E K I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Field K] [Fintype I] [DecidableEq I] [Fintype J] (B : Book E K I J)

variable (s : Finset J) (j : J)

section
variable (D : B.lists s)

private def ratio : I → K :=
  (matrix B.L D.val).det⁻¹ • (matrix B.L D.val).cramer (B.L j)

private theorem expansion :
    ∑ i, B.ratio s j D i • B.vec (D.val i) = B.L j := by
  let M := matrix B.L D.val
  have e : M.mulVec (B.ratio s j D) = B.L j := by
    rw [ratio, Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀]
    exact (B.lists_iff.mp D.property).1
  refine Eq.trans ?_ e
  ext k
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ (M k i)

private theorem exchange (i : I) (h : B.ratio s j D i ≠ 0) :
    (matrix B.L (Function.update D.val i (.inr j))).det ≠ 0 ∧
      B.σ.τ.charge (B.ratio s j D i) ≤ 0 := by
  let D' := Function.update D.val i (.inr j)
  have e : (matrix B.L D.val).updateCol i (B.L j) = matrix B.L D' := by
    ext k l
    by_cases q : l = i <;> simp [q, matrix, D']
  rw [ratio, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, e] at h ⊢
  have nz := right_ne_zero_of_mul h
  have u d (hd : (matrix B.L d).det ≠ 0) : B.σ.τ.abv (matrix B.L d).det = 1 := by
    rw [← B.σ.τ.abs_eq_abv]; exact B.units d ((mem_bases _).mpr hd)
  refine ⟨nz, ?_⟩
  rw [Tariff.charge_le_iff, Tariff.size_zero, Tariff.abs_eq_abv,
    map_mul, map_inv₀, u D' nz, u D.val (B.lists_iff.mp D.property).1, inv_one, mul_one]

end

section
variable (hj : B.L j ≠ 0)

open Classical in
private def path (hj : B.L j ≠ 0) (D : B.lists s) : Fan E :=
  have : Nonempty {i // B.ratio s j D i ≠ 0} := by
    rw [← B.expansion s j D] at hj
    obtain ⟨i,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact ⟨⟨i, fun e => h (by rw [e, zero_smul])⟩⟩
  ⟨{i // B.ratio s j D i ≠ 0}, fun i => B.pt (D.val i)⟩

private theorem paths (D : B.lists s) :
    Forest.Path (B.path s j hj D) B.σ B.R.q B.back (B.probe s) (form (B.L j)) := by
  classical
  refine ⟨fun i => form (B.ratio s j D i.val • B.vec (D.val i.val)), ?_,
    fun _ => B.hidden _, fun i => ?_⟩
  · rw [← map_sum]
    apply congrArg form
    refine Eq.trans ?_ (B.expansion s j D)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => B.ratio s j D i ≠ 0)]
    exact (add_eq_left.mpr (Finset.sum_eq_zero fun i _ => by
      rw [not_ne_iff.mp i.property, zero_smul])).symm
  · change {i // B.ratio s j D i ≠ 0} at i
    dsimp only
    rw [map_smul]
    have t := B.taps s ((B.lists_iff.mp D.property).2 i.val)
    change Taps _ _ _ _ (B.pt (D.val i.val))
    simpa using t.smul (c := B.ratio s j D i.val) (d := 0)
      (by simpa using (B.exchange s j D i.val i.property).2)

private theorem room (hq : B.R.q = 0) :
    (Fan.single (B.a j)).prof 0 < Forest.profile (B.path s j hj) 0 := by
  let D : B.lists s := ⟨_, B.inl⟩
  have e : B.ratio s j D = B.L j := by
    simp [ratio, D, matrix_inl, Matrix.cramer_one]
  refine lt_of_lt_of_le ?_ (Forest.le_profile _ D 0)
  obtain ⟨i,he⟩ := Forest.bottleneck (B.path s j hj D) 0
  rw [he, Fan.prof_single, aff_zero, aff_zero]
  exact B.gap hq j i.val (by rw [← e]; exact i.property)

private theorem gain [DecidableEq J] (z) :
    delta (Fan.single (B.a j)).prof (Forest.profile (B.path s j hj)) z ≤
      B.potential (insert j s) z - B.potential s z := by
  have st := Finset.subset_insert j s
  rw [delta, Fan.prof_single, sub_le_iff_le_add]
  refine max_le ?_ (le_add_of_nonneg_left (sub_nonneg.mpr (B.mono st z)))
  obtain ⟨d,hd,e⟩ := B.best s z
  let D : B.lists s := ⟨d,hd⟩
  refine le_trans ?_ (add_le_add le_rfl (Forest.le_profile _ D z))
  obtain ⟨k,hk⟩ := Forest.bottleneck (B.path s j hj D) z
  let i := k.val
  have hf : Function.update d i (.inr j) ∈ B.lists (insert j s) := by
    refine B.lists_iff.mpr ⟨(B.exchange s j D i k.property).1, fun l => ?_⟩
    by_cases h : l = i
    · rw [h, Function.update_self]
      exact Finset.mem_insert_self ..
    rw [Function.update_of_ne h]
    exact enable st ((B.lists_iff.mp hd).2 l)
  rw [e, hk]
  refine le_trans ?_ (add_le_add (sub_le_sub (B.upper hf z) le_rfl) le_rfl)
  rw [weight, weight, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun l _ h => by
      rw [Function.update_of_ne h, sub_self]), Function.update_self]
  exact (sub_add_cancel ..).ge

end

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private theorem step [DecidableEq J] :
    Pays B.σ.p B.back (B.probe s) (tap B.σ.b (B.a j) (form (B.L j)))
      (B.value (insert j s) - B.value s) := by
  rw [value, value]
  rcases eq_or_ne (B.L j) 0 with e|hj
  · rw [e, map_zero]
    refine Pays.mono (pays_zero.mpr Taps.zero) ?_
    exact sub_nonneg.mpr (integral_mono (B.integrable _) (B.integrable _)
      (B.mono (Finset.subset_insert _ _)))
  rw [← integral_sub (B.integrable _) (B.integrable _), ← Fan.sheet_single]
  refine (Forest.insert B.cut B.euc (B.paths s j hj) (B.room s j hj)).mono ?_
  exact integral_mono
    (integrable_delta B.σ.pos (Fan.pl _) (Forest.pl _) (B.room s j hj))
    ((B.integrable _).sub' (B.integrable _)) (B.gain s j hj)

public theorem sweep : Antitone fun s => B.cost s + ↑(-B.value s) := by
  classical
  refine Finset.antitone_iff_forall_insert_le.mpr fun s j h => ?_
  rw [cost, probe, Finset.prod_insert h, mul_comm]
  refine (add_le_add (B.step s j).le le_rfl).trans ?_
  rw [add_assoc, ← EReal.coe_add,
    show B.value (insert j s) - B.value s + -B.value (insert j s) = -B.value s by ring]
  exact le_rfl

end OAI.NumberTheory.Langlands.Bose.Columns.Book
