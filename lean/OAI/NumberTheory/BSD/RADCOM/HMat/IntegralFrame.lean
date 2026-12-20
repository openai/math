module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Primitive
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.RatReal
import OAI.NumberTheory.BSD.RADCOM.HMat.LDLDet
import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Inv
import OAI.NumberTheory.BSD.RADCOM.HMat.Complex

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion
variable {ι κ : Type}

namespace QMat

lemma EntriesIn.of_qInt {X : QMat ι κ} (hx : X.EntriesIn qInt) : X.EntriesIn qRat :=
  fun i j => qInt_subset_qRat (hx i j)

variable [Finite ι] {X : QMat ι ι}

lemma EntriesIn.exists_scaled_inv (hx : X.EntriesIn qRat) (hu : IsUnit X) :
    ∃ d : ℕ, 0 < d ∧ ∃ J : QMat ι ι, IsUnit J ∧ J.EntriesIn qInt ∧
      J * X = d • (1 : QMat ι ι) ∧ X * J = d • (1 : QMat ι ι) := by
  obtain ⟨d, hd, hJ⟩ := hx.inv.exists_nat_smul_qInt
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hJ
  refine ⟨d, hd, (d : ℝ) • X⁻¹, ?_, hJ, ?_, ?_⟩
  · rw [← gdet_pos, gdet_smul]
    exact mul_pos (by positivity) (gdet_pos.mpr (isUnit_inv hu))
  · rw [smul_mul, inv_mul hu, Nat.cast_smul_eq_nsmul]
  · rw [mul_smul, mul_inv hu, Nat.cast_smul_eq_nsmul]

lemma EntriesIn.vol_nat (hx : X.EntriesIn qInt) :
    ∃ b : ℕ, X.vol = (b : ℝ) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨M, rfl⟩ := (exists_ofInt_iff X).mpr (fun i j => mem_qInt.mp (hx i j))
  refine ⟨M.det.natAbs ^ 2, ?_⟩
  rw [vol_ofInt]
  simp

end QMat

lemma ratReal_iff_mem_qRat {x : ℝ} : RatReal x ↔ (x : ℍ) ∈ qRat := by
  rw [mem_qRat]
  simp [RatReal, ← qcoe_ratCast]

namespace HMat

open QMat

lemma EntriesIn.coe_quad_mem {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ]
    {R : S} {A : HMat ι} {x : QCol ι} (ha : A.EntriesIn R) (hx : x.EntriesIn R) :
    (A.quad x : ℍ) ∈ R := by
  have h := (hx.adj.mul ha.mat).mul hx
  rwa [quad_mat, ← QMat.scalar_real, QMat.entriesIn_scalar] at h

variable {A : HMat ι} {v : QRow ι}

-- First cut off the maximal multiple of the prescribed rank-one matrix.
private lemma exists_slice [Finite ι] (hpd : A.PosDef) (hr : A.EntriesIn qRat)
    (hv : v.EntriesIn qRat) (hne : v ≠ 0) :
    ∃ (B : HMat ι) (t : ℝ), RatReal t ∧ 0 ≤ B ∧ ¬ B.PosDef ∧ B.EntriesIn qRat ∧
      B + t • v.sq = A := by
  let t := (A⁻¹.quad v.adj)⁻¹
  have hne' : v.adj ≠ 0 := fun e => hne (by rw [← adj_adj v, e, adj_zero])
  have hpos : 0 < A⁻¹.quad v.adj := hpd.inv hne'
  have he : 1 + -t * A⁻¹.quad v.adj = 0 := by
    rw [_root_.neg_mul, show t * A⁻¹.quad v.adj = 1 from inv_mul_cancel₀ hpos.ne', add_neg_cancel]
  have ht : RatReal t :=
    (ratReal_iff_mem_qRat.mpr (hr.inv.coe_quad_mem hv.adj)).inv
  refine ⟨A + (-t) • v.adj.cov, t, ht, (nonneg_update_iff hpd).mpr he.ge,
    mt (posDef_update_iff hpd).mp (not_lt.mpr he.le), ?_, ?_⟩
  · exact hr.add (hv.adj.cov.smul (ratReal_iff_mem_qRat.mp ht.neg))
  · simp

/-- Complete any integral row as an orthogonal frame for a rational form:
a square matrix of integral rows, in which the form is positive rational diagonal. -/
lemma PosDef.exists_integral_frame [Finite ι] (hpd : A.PosDef) (hr : A.EntriesIn qRat)
    (hv : v.EntriesIn qInt) (hne : v ≠ 0) :
    ∃ (i : ι) (X : QMat ι ι), IsUnit X ∧ X.EntriesIn qInt ∧ unitRow i * X = v ∧
      ∃ a : ι → ℝ, (∀ j, 0 < a j ∧ RatReal (a j)) ∧ (diag a).pull X = A := by
  classical
  cases nonempty_fintype ι
  -- Cut off rank one; decompose remainder over ℚ.
  obtain ⟨B, t, ht, hB, hB', hrB, e⟩ := exists_slice hpd hr hv.of_qInt hne
  obtain ⟨d, M, hd, hd0, hiff, hM, _, he⟩ := hrB.exists_eq_pull_diag hB
  -- We can use a vacant index for the prescribed row.
  obtain ⟨i, hi⟩ := not_forall.mp (mt hiff.mpr hB')
  have hz : d i = 0 := (not_lt.mp hi).antisymm (hd0 i)
  have h (j) : ∃ (r : QRow ι) (c : ℝ), r.EntriesIn qInt ∧ (j = i → r = v) ∧ RatReal c ∧
      c • r.sq = d j • (unitRow j * M).sq + if j = i then t • v.sq else 0 := by
    by_cases hj : j = i
    · exact ⟨v, t, hv, fun _ => rfl, ht, by simp [hj, hz]⟩
    -- Clear denominators on each remaining row.
    obtain ⟨n, hn, hrow⟩ := ((entriesIn_unitRow _ j).mul hM).exists_nat_smul_qInt
    rw [← Nat.cast_smul_eq_nsmul ℝ] at hrow
    refine ⟨_, d j / (n : ℝ)^2, hrow, fun e => (hj e).elim,
      (ratReal_iff_mem_qRat.mpr (hd j)).div ((RatReal.natCast n).pow _), ?_⟩
    rw [ite_eq_right hj, add_zero, sq_smul, smul_smul, div_mul_cancel₀ _ (by positivity)]
  choose r a hint hv' ha heq using h
  -- Verify identity on stacking scaled rows; PD now forces invertibility
  -- and strict positivity on every axis.
  let X := stackRows Finset.univ r
  have hX (j) : unitRow j * X = r j := unitRow_mul_stackRows _ (Finset.mem_univ j)
  have hpull : (diag a).pull X = A := by
    rw [diag_pull, ← e, he, diag_pull]
    simp_rw [hX, heq, Finset.sum_add_distrib]
    simp
  rw [← hpull, posDef_pull_iff_of_card rfl, posDef_diag, ← isUnit_iff_isFullCol] at hpd
  exact ⟨i, X, hpd.2, entriesIn_stackRows (fun j _ => hint j), (hX i).trans (hv' i rfl),
    a, fun j => ⟨hpd.1 j, ha j⟩, hpull⟩

end HMat

/-! ### Complement for an integral square

For the grid and for interpolation it is useful to express any
integral sum of squares as part of an integral decomposition
of a scalar polarization.
-/

namespace QMat

variable [Finite κ]

-- The monoid of integral squares modulo subtracting scalars.
private def stable : AddSubmonoid (HMat κ) where
  carrier := {A | ∃ (c : ℕ) (T : Type), Finite T ∧ ∃ X : QMat T κ,
    X.EntriesIn qInt ∧ A + c • (1 : HMat κ) = X.sq}
  zero_mem' := ⟨0, Unit, inferInstance, 0, entriesIn_zero _, by simp⟩
  add_mem' := by
    rintro A B ⟨c, T, hT, X, hx, e⟩ ⟨d, S, hS, Y, hy, f⟩
    refine ⟨c+d, T ⊕ S, inferInstance, X.vcat Y, entriesIn_vcat.mpr ⟨hx, hy⟩, ?_⟩
    rw [add_smul, add_add_add_comm, e, f]
    exact HMat.ext (by rw [HMat.mat_sq, adj_vcat, hcat_mul_vcat]; rfl)

private lemma row_stable {v : QRow κ} (hv : v.EntriesIn qInt) :
    v.sq ∈ stable :=
  ⟨0, Unit, inferInstance, v, hv, by simp⟩

private lemma neg_one_stable : (-1 : HMat κ) ∈ stable :=
  ⟨1, Unit, inferInstance, 0, entriesIn_zero _, by simp⟩

-- Rows admitting a complement form an additive group, by the parallelogram law.
private def fits : AddSubgroup (QRow κ) where
  carrier := {v | v.EntriesIn qInt ∧ -v.sq ∈ stable}
  zero_mem' := ⟨entriesIn_zero _, by simp⟩
  neg_mem' := by rintro v ⟨h1, h2⟩; exact ⟨h1.neg, by rwa [sq_neg]⟩
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨hu.add hv, ?_⟩
    have e : -(u + v).sq = (-u.sq + -u.sq) + (-v.sq + -v.sq) + (u - v).sq := by
      apply HMat.ext
      simp only [HMat.mat_neg, HMat.mat_sq, HMat.mat_add, adj_add, adj_sub,
        add_mul, sub_mul, mul_add, mul_sub]
      abel
    rw [e]
    exact add_mem (add_mem (add_mem hu' hu') (add_mem hv' hv')) (row_stable (hu.sub hv))

private lemma unit_fits (j : κ) : unitRow j ∈ fits := by
  classical
  cases nonempty_fintype κ
  refine ⟨entriesIn_unitRow _ _, ?_⟩
  have e : ∑ i : κ, (unitRow i).sq = 1 := by
    rw [show (1 : HMat κ) = (1 : QMat κ κ).sq from HMat.ext (by simp)]
    simpa using (rows_univ (1 : QMat κ κ)).sum_sq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
  have e' : -(unitRow j).sq = -1 + ∑ i ∈ Finset.univ.erase j, (unitRow i).sq := by
    rw [← e]
    abel
  rw [e']
  exact add_mem neg_one_stable (sum_mem fun i _ => row_stable (entriesIn_unitRow _ i))

private lemma integral_fits {v : QRow κ} (hv : v.EntriesIn qInt) : v ∈ fits := by
  classical
  cases nonempty_fintype κ
  choose z hz using (fun i => mem_qInt.mp (hv () i))
  have e : ∑ i, z i • unitRow i = v := by
    apply QMat.ext
    rintro ⟨⟩ j
    simp [unitRow_apply, zsmul_eq_mul, hz]
  rw [← e]
  exact sum_mem fun i _ => zsmul_mem (unit_fits i) _

/-- A given integral square plus some integral square is a scalar. -/
lemma EntriesIn.exists_complement [Finite ι] {X : QMat ι κ} (hx : X.EntriesIn qInt) :
    ∃ (c n : ℕ) (U : QMat (Fin n) κ), U.EntriesIn qInt ∧ 0 < c ∧
      X.sq + U.sq = c • (1 : HMat κ) := by
  cases nonempty_fintype ι
  have hm : -X.sq ∈ stable := by
    rw [← (rows_univ X).sum_sq, ← Finset.sum_neg_distrib]
    exact sum_mem fun i _ => (integral_fits ((entriesIn_unitRow _ i).mul hx)).2
  have hone : (1 : HMat κ) ∈ stable :=
    ⟨0, κ, inferInstance, 1, entriesIn_one _, HMat.ext (by simp)⟩
  obtain ⟨c, T, hT, Y, hy, e⟩ := add_mem hm hone
  cases nonempty_fintype T
  let f := (Fintype.equivFin T).symm
  have he : (select f).adj * select f = 1 := by
    rw [adj_mul_select (t := Finset.univ) f.injective (by simp), diagId_univ]
  have hs : (select f * Y).sq = Y.sq :=
    HMat.ext (by
      rw [HMat.mat_sq, adj_mul, mul_assoc, ← mul_assoc (select f).adj, he, one_mul]
      rfl)
  refine ⟨1+c, Fintype.card T, select f * Y, (entriesIn_select _ _).mul hy, by omega, ?_⟩
  rw [hs, ← e, add_smul, one_smul]
  abel

end QMat
end OAI.NumberTheory.BSD.RADCOM
