module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Elimination
public import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Matrices for the two-pair vanishing calculation

For each signed pair (i,j), a family `D b n` of widths. Here `b` is the
spectator width (all axes except i), `n` is the span of the signed
pair. We exhibit these via an integral shear from diagonal `plain b n`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SecondDiff

open HMat

structure Pair (s : Finset ℕ) where
  i : ℕ
  j : ℕ
  sign : ℤ
  hi : i ∈ s
  hj : j ∈ s
  ne : i ≠ j
  color_eq : color i = color j
  hs : sign = 1 ∨ sign = -1

namespace Pair
variable {s : Finset ℕ} (p : Pair s) {b n : ℚ}

def v := p.sign • QMat.unitRow p.j

def row := QMat.unitRow p.i + p.v

def shear := QMat.shear s p.i p.v

def plain (b n : ℚ) := n • diagId {p.i} + b • diagId (s.erase p.i)

def D (b n : ℚ) := n • p.row.sq + b • diagId (s.erase p.i)

def rev : Pair s :=
  { p with sign := -p.sign, hs := by rcases p.hs with h|h <;> omega }

lemma vi : p.v () p.i = 0 := by simp [v, QMat.unitRow_apply, p.ne]

lemma rowi : p.row () p.i = 1 := by simp [row, QMat.unitRow_apply, p.vi]

lemma row_ne : p.row ≠ 0 := by
  intro h
  simpa [h] using p.rowi

lemma cols_v : p.v.Cols s :=
  by rw [v, ← Int.cast_smul_eq_zsmul ℝ]; exact (QMat.cols_unitRow p.hj).smul _

lemma cols : p.row.Cols s :=
  (QMat.cols_unitRow p.hi).add p.cols_v

lemma graded_v {S : Type} [SetLike S (Quaternion ℝ)] [SubringClass S (Quaternion ℝ)]
    (K : Color → S) :
    p.v.Graded K (fun _ => color p.i) color := by
  rw [p.color_eq]
  exact (QMat.Graded.unitRow _).zsmul _

lemma integral : p.row.Integral True (fun _ => color p.i) color :=
  (QMat.Graded.unitRow _).add (p.graded_v _)

lemma integral_shear : p.shear.Integral True color color := (p.graded_v _).shear s

lemma entries_shear : p.shear.EntriesIn qRat :=
  fun i j => ((p.graded_v (fun _ => qRat)).shear s).mem i j

lemma on_shear : p.shear.On s := QMat.on_shear p.hi p.cols_v

lemma rev_v : p.rev.v = -p.v := neg_smul ..

lemma shear_rev : p.shear * p.rev.shear = QMat.diagId s :=
  QMat.shear_mul_eq p.hi p.cols_v (by simp [p.rev_v, p.vi])

lemma rev_rev : p.rev.rev = p := by simp [rev]

lemma rev_shear : p.rev.shear * p.shear = QMat.diagId s := by
  simpa only [p.rev_rev] using p.rev.shear_rev

lemma shear_row : QMat.unitRow p.i * p.shear = p.row :=
  QMat.unitRow_mul_shear p.hi p.v

lemma pull_i : (diagId {p.i}).pull p.shear = p.row.sq := by
  rw [← QMat.sq_unitRow, ← QMat.sq_mul, p.shear_row]


lemma pull_spectator :
    (diagId (s.erase p.i)).pull p.shear = diagId (s.erase p.i) := by
  have h := on_diagId (s.erase p.i)
  have hnot : p.i ∉ s.erase p.i := by simp
  have l (j) : diagId (s.erase p.i) p.i j = 0 := not_ne_iff.mp fun hn => hnot (h.1 hn)
  have r (j) : diagId (s.erase p.i) j p.i = 0 := not_ne_iff.mp fun hn => hnot (h.2 hn)
  ext j k : 2
  rw [shear, (h.mono (Finset.erase_subset ..)).pull_shear, r, l, l]
  simp only [zero_mul, add_zero, mul_zero]

lemma pull_plain (b n) : (p.plain b n).pull p.shear = p.D b n := by
  rw [plain, add_pull, D]
  simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_pull, p.pull_i, p.pull_spectator]

lemma singleton_union : {p.i} ∪ s.erase p.i = s := by simp [p.hi]

lemma dp (hb : 0 < b) (hn : 0 < n) : (p.plain b n).DP s := by
  simpa only [plain, p.singleton_union] using
    ((DP.diagId {p.i}).rat_smul hn).add_union ((DP.diagId (s.erase p.i)).rat_smul hb)

lemma plain_diagonal (b n) : (p.plain b n).diagonal p.i = n := by
  simp [plain, diagonal_add, diagonal_rat_smul, diagonal_diagId]

lemma pull_D (hb : 0 < b) (hn : 0 < n) :
    (p.D b n).pull p.rev.shear = p.plain b n := by
  rw [← p.pull_plain, ← pull_mul, p.shear_rev, (p.dp hb hn).on.pull_diagId]

-- Positivity by shear and its inverse; compare `OAI.NumberTheory.BSD.RADCOM/Mix/Shear.lean`.
lemma pull_pd {A : HMat ℕ} (ha : A.PD s) : (A.pull p.shear).PD s := by
  refine ⟨⟨ha.allowed.pull p.integral_shear.coeff, on_pull _ p.on_shear.2⟩, ?_⟩
  intro x hx hx0
  rw [pull_quad]
  apply ha.pd (p.on_shear.1.mul _)
  intro e
  apply hx0
  rw [← hx.diagId_mul, ← p.rev_shear, QMat.mul_assoc, e, QMat.mul_zero]

lemma wall (hb : 0 < b) (hn : 0 < n) : (p.D b n).WallPD s := by
  rw [← p.pull_plain]
  have h := (p.dp hb hn).wallPD
  exact ⟨p.pull_pd h.toPD, h.rat.pull p.entries_shear⟩

lemma D_add (b n a) : p.D b (n + a) = p.D b n + a • p.row.sq := by
  unfold D
  rw [add_smul, add_right_comm]

lemma D_sub (b n a) : p.D b (n - a) = p.D b n - a • p.row.sq := by
  rw [sub_eq_add_neg, p.D_add, neg_smul, sub_eq_add_neg]

lemma span_D (hb : 0 < b) (hn : 0 < n) : (p.D b n).span s p.row = n := by
  have h := p.wall hb hn
  have e : p.D b n - n • p.row.sq = b • diagId (s.erase p.i) := by
    rw [D, add_sub_cancel_left]
  refine le_antisymm (le_of_not_gt ?_) ?_
  · intro hh
    have ha := (h.pd.posDefOn_sub_rat_iff p.cols p.row_ne).mpr hh
    rw [e] at ha
    simpa [diagonal_rat_smul, diagonal_diagId] using ha.diagonal_pos p.hi
  · rw [← h.pd.nonneg_sub_rat_iff h.on p.cols p.row_ne, e]
    exact ((DP.diagId _).rat_smul hb).wallPD.nonneg

lemma detP_D (hb : 0 < b) (hn : 0 < n) :
    ((p.D b n).restr s).detP = ((p.D b 1).restr s).detP * n := by
  have h := (p.wall hb zero_lt_one).pd.detP_restr_sub_rat p.row (1-n)
  rw [← p.D_sub, sub_sub_cancel, p.span_D hb zero_lt_one, Rat.cast_one, div_one,
    Rat.cast_sub, Rat.cast_one, sub_sub_cancel] at h
  rw [h, max_eq_left (by exact_mod_cast hn.le)]

lemma D_diag (b) : p.D b b = b • p.D 1 1 := by
  unfold D
  rw [one_smul, one_smul, smul_add]

lemma ray : p.row.Ray (color p.i) := p.integral.coeff

lemma width : p.row.sq.Width s := ⟨p.ray.sq, p.cols.sq⟩

lemma step : p.row.sq.Step := ⟨_, _, 1, p.ray, zero_lt_one, (one_smul _ _).symm⟩

end Pair
end OAI.NumberTheory.BSD.RADCOM.SecondDiff
