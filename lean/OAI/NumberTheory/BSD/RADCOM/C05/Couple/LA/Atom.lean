module

public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Response
public import OAI.NumberTheory.BSD.RADCOM.Region.Theory
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Spectral
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.SlotBasic
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PairsBasic

/-!
# Geometry of atomic slots and rotation
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple

open Filter Topology
open scoped Classical

namespace AtomPair

variable {k : Kinds} (a : AtomPair k)

@[expose] public def row : Bool → QRow ℕ
  | false => a.x
  | true => a.y

abbrev Axis (k : Kinds) (c : Bool) (r : QRow ℕ) :=
  r.Graded (fun _ => qRat) (fun _ => c) k

variable {r : QRow ℕ} {c : Bool}

theorem support {d : Bool} {s : QRow ℕ} (hr : Axis k c r) (hs : Axis k d s)
    {i j : ℕ} (h : (r.adj * s) i j ≠ 0) : k i = c ∧ k j = d := by
  rw [QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply] at h
  exact ⟨(hr.color (star_ne_zero.mp (left_ne_zero_of_mul h))).symm,
    (hs.color (right_ne_zero_of_mul h)).symm⟩

theorem cut (hr : Axis k c r) (d : Bool) :
    HMat.onSet (k ⁻¹' {d}) r.sq = if c = d then r.sq else 0 := by
  apply HMat.ext_apply
  intro i j
  rw [HMat.onSet_apply]
  by_cases hz : r.sq i j = 0
  · split_ifs <;> first | rfl | exact hz | exact hz.symm
  · obtain ⟨hi, hj⟩ := support hr hr hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hi, hj, and_self]
    split <;> simp

theorem cut_pair (d : Bool) : HMat.onSet (k ⁻¹' {d}) a.pair = 0 := by
  apply HMat.ext_apply
  intro i j
  rw [HMat.onSet_apply]
  split
  · next h =>
      have hij : k i = k j := (show k i = d from h.1).trans (show k j = d from h.2).symm
      have hz {c e} {r s} (hr : Axis k c r) (hs : Axis k e s) (hne : c ≠ e) :
          (r.adj * s) i j = 0 := by
        by_contra h
        obtain ⟨hi, hj⟩ := support hr hs h
        exact hne (hi.symm.trans (hij.trans hj))
      rw [mat_pair, QMat.add_apply,
        hz a.x_graded a.y_graded (by decide), hz a.y_graded a.x_graded (by decide), zero_add]
      rfl
  · rfl

theorem grade_nn {d : ℚ} (hd : 0 ≤ d) : 0 ≤ a.grade d := by
  rw [grade, ← Rat.cast_smul_eq_qsmul ℝ]
  exact smul_nonneg (by positivity) a.y.sq_nonneg

theorem good (t : ℚ) :
    (a.slot t).width = a.width (if 0 < t then t else 1) ∧
    (a.slot t).pair = a.pair ∧ (a.slot t).size = 2 ∧
    ∀ c, (a.row c).RowLE (a.slot t).width.mat := by
  let u := if 0 < t then t else 1
  have hu : 0 < u := by unfold u; split <;> positivity
  have hx := a.x.sq_nonneg
  have hy := a.grade_nn hu.le
  let s : Shape k := ⟨a.width u, add_nonneg hx hy, HMat.Graded.add a.x_graded.sq
    (a.y_graded.sq.rat_smul u)⟩
  have hyle : a.y.sq.mat.RowLE (a.grade u).mat := by
    apply HMat.rowLE_of_le_smul a.y.sq_nonneg (c := (u : ℝ)⁻¹)
    rw [grade, ← Rat.cast_smul_eq_qsmul ℝ, inv_smul_smul₀ (by positivity)]
  have hx' : a.x.RowLE s.I.mat := (QMat.rowLE_gram.mpr (.refl _)).trans
    (HMat.rowLE_add_left hx hy)
  have hy' : a.y.RowLE s.I.mat := (QMat.rowLE_gram.mpr (.refl _)).trans
    (hyle.trans (HMat.rowLE_add_right hx hy))
  have hp : s.Pairing a.pair := ⟨(hy'.mul_left _).add (hx'.mul_left _), a.cut_pair⟩
  have hd : s.dim ≤ 2 := by
    apply (QMat.rank_add_le a.x.sq.mat (a.grade u).mat).trans
    rw [grade, ← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_smul, QMat.rank_smul (by positivity),
      HMat.mat_sq, HMat.mat_sq, QMat.rank_adj_mul_self, QMat.rank_adj_mul_self]
    exact add_le_add (QMat.rank_row_le_one _) (QMat.rank_row_le_one _)
  obtain ⟨hs, hsp, hsd⟩ := Slot.pick_good hp hd
  have he : (a.slot t).width = s.I := congrArg Shape.I hs
  refine ⟨he, hsp, hsd, fun c => ?_⟩
  rw [he]
  cases c
  · exact hx'
  · exact hy'

theorem width_eq {t : ℚ} (ht : 0 < t) : (a.slot t).width = a.width t := by
  rw [(good a t).1, ite_eq_left ht]

public theorem le_row (t : ℚ) (c : Bool) : (a.row c).RowLE (a.slot t).width.mat :=
  (a.good t).2.2.2 c

public theorem fits (t : ℚ) {s : Shape k}
    (h : ∀ c, (a.row c).RowLE s.I.mat) : (a.slot t).shape.Fits s := by
  change (a.slot t).width.mat.RowLE s.I.mat
  rw [(a.good t).1, width, ← Rat.cast_smul_eq_qsmul ℝ]
  exact ((h false).mul_left a.x.adj).add (((h true).mul_left a.y.adj).smul _)

public theorem part_width (c : Bool) : ((a.slot 1).shape.part c).I = (a.row c).sq := by
  rw [Shape.I_part]
  change HMat.onSet _ (a.slot 1).width = _
  rw [a.width_eq one_pos, width, one_smul, HMat.onSet_add, cut a.x_graded,
    cut a.y_graded]
  cases c <;> simp [row]

theorem allows (t d : ℚ) : (a.slot t).shape.Allows (a.grade d) := by
  have hy : k.Width false a.y.sq := a.y_graded.sq
  have hm : k.Mark a.y.sq :=
    ⟨hy.entries, fun _ _ h => (support a.y_graded a.y_graded h).2⟩
  refine ⟨?_, hm.rat_smul d⟩
  rw [grade, ← Rat.cast_smul_eq_qsmul ℝ]
  exact ((a.le_row t true).mul_left a.y.adj).smul _

theorem area_one [HMat.RegionTheory] (ha : (a.slot 1).Independent) {t : ℚ} (ht : 0 < t) :
    (a.slot 1).width.relDelta (a.slot t).width = t := by
  rw [a.width_eq one_pos, a.width_eq ht]
  have hr : (a.width 1).mat.rank = 2 := by
    rw [← a.width_eq one_pos]
    exact ha.dim.trans (a.good 1).2.2.1
  simpa [max_eq_left (show 0 ≤ (t : ℝ) by positivity)] using
    Density.atom_delta a hr t 0

theorem run {p : Pairs} {pool} (hp : p.Valid k pool) (n : ℕ) :
    (p.run k 0 n).shape = k.coord (p.axes n) ∧
    (p.run k 0 n).pair = p.form n ∧ (p.run k 0 n).Independent := by
  have hu (c : Bool) (i : Fin n) :
      QMat.unitRow (p.axis c i) = QMat.unitRow i * p.proj c n := by
    ext j k : 1
    simp [Pairs.proj_apply, QMat.unitRow_apply, eq_comm]
  have hx (i : Fin n) :
      (p.atom k i).x = QMat.unitRow i * p.proj false n :=
    (axes_x (hp.kind_axis _ _) _).trans (hu false i)
  have hy (i : Fin n) :
      (p.atom k i).y = QMat.unitRow i * p.proj true n :=
    (axes_y _ (hp.kind_axis _ _)).trans (hu true i)
  have hs : (p.run k 0 n).shape = k.coord (p.axes n) := by
    apply Shape.ext
    change (p.run k 0 n).width = HMat.diagId (p.axes n)
    apply HMat.ext
    simp only [Pairs.run_fin, Slot.width_sum, zero_add, width_eq _ one_pos, width, one_smul,
      HMat.mat_sum, HMat.mat_add, HMat.mat_sq, hx, hy, Finset.sum_add_distrib,
      Density.cross, hp.adj_mul_proj, HMat.mat_diagId, hp.diagId_axes]
  refine ⟨hs, ?_, ?_⟩
  · have he (a : AtomPair k) := (a.good 1).2.1
    apply HMat.ext
    simp only [Pairs.run_fin, Slot.pair_sum, zero_add, he, HMat.mat_sum, mat_pair,
      hx, hy, Finset.sum_add_distrib, Density.cross, Pairs.mat_form]
    simp [Pairs.pairing]
  · have he (a : AtomPair k) := (a.good 1).2.2.1
    rw [Slot.Independent, hs, Kinds.dim_coord, hp.card_axes, Pairs.run_fin]
    simp [he, Nat.mul_comm]

/-! Rotation with coefficients 4/5 and 3/5. -/

variable (b : AtomPair k)

def z : AtomPair k :=
  ⟨(4/5 : ℚ) • a.x + (3/5 : ℚ) • b.x, (4/5 : ℚ) • a.y + (3/5 : ℚ) • b.y,
    (a.x_graded.rat_smul _).add (b.x_graded.rat_smul _),
    (a.y_graded.rat_smul _).add (b.y_graded.rat_smul _)⟩

def w : AtomPair k :=
  ⟨(-3/5 : ℚ) • a.x + (4/5 : ℚ) • b.x, (-3/5 : ℚ) • a.y + (4/5 : ℚ) • b.y,
    (a.x_graded.rat_smul _).add (b.x_graded.rat_smul _),
    (a.y_graded.rat_smul _).add (b.y_graded.rat_smul _)⟩

theorem cross (u v x y : QRow ℕ) :
    u.adj * x + v.adj * y =
      ((4/5 : ℚ) • u + (3/5 : ℚ) • v).adj * ((4/5 : ℚ) • x + (3/5 : ℚ) • y) +
      ((-3/5 : ℚ) • u + (4/5 : ℚ) • v).adj * ((-3/5 : ℚ) • x + (4/5 : ℚ) • y) := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, QMat.adj_add, QMat.adj_smul,
    QMat.add_mul, QMat.mul_add, QMat.smul_mul, QMat.mul_smul]
  push_cast
  module

theorem rot_width (t : ℚ) :
    a.width t + b.width t = (z a b).width t + (w a b).width t := by
  have hx : a.x.sq + b.x.sq = (z a b).x.sq + (w a b).x.sq := HMat.ext (cross ..)
  have hy : a.y.sq + b.y.sq = (z a b).y.sq + (w a b).y.sq := HMat.ext (cross ..)
  unfold width
  rw [add_add_add_comm, ← smul_add, hx, hy, smul_add, add_add_add_comm]

theorem rot_pair : a.pair + b.pair = (z a b).pair + (w a b).pair := by
  apply HMat.ext
  simp only [HMat.mat_add, mat_pair]
  rw [add_add_add_comm, cross a.x, cross a.y, add_add_add_comm]
  rfl

theorem high_z (d : ℚ) :
    (z a b).grade (5*d) + b.grade (27/5*d) - (12/5 : ℝ) • a.grade d =
      ((d : ℝ) / 5) • ((2 : ℝ) • a.y + (6 : ℝ) • b.y).sq := by
  apply HMat.ext
  simp only [z, grade, ← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_sub, HMat.mat_add,
    HMat.mat_smul, HMat.mat_sq, QMat.adj_add, QMat.adj_smul, QMat.add_mul,
    QMat.mul_add, QMat.smul_mul, QMat.mul_smul]
  push_cast
  module

theorem high_y (d : ℚ) :
    b.grade (40*d) + (w a b).grade (1024/5*d) - (64/25 : ℝ) • (z a b).grade (5*d) =
      (8 / 125 * (d : ℝ)) • ((-32 : ℝ) • a.y + (51 : ℝ) • b.y).sq := by
  apply HMat.ext
  simp only [z, w, grade, ← Rat.cast_smul_eq_qsmul ℝ, HMat.mat_sub, HMat.mat_add,
    HMat.mat_smul, HMat.mat_sq, QMat.adj_add, QMat.adj_smul, QMat.add_mul,
    QMat.mul_add, QMat.smul_mul, QMat.mul_smul]
  push_cast
  module

theorem rot : Rotation a b (z a b) (w a b) where
  same := by
    have hp (a : AtomPair k) := (a.good 1).2.1
    have hs (a : AtomPair k) := (a.good 1).2.2.1
    refine ⟨.of_eq (Slot.width_eq_iff.mp ?_), ?_, ?_⟩
    · simpa only [Slot.width_add, width_eq _ one_pos] using rot_width a b 1
    · simpa only [Slot.pair_add, hp] using rot_pair a b
    · simp only [Slot.size_add, hs]
  width := rot_width a b
  high_z {d} hd := by
    refine ⟨27/5*d, by positivity, 12/5, by norm_num, ?_⟩
    rw [← sub_nonneg, high_z]
    exact smul_nonneg (by positivity) (QMat.sq_nonneg _)
  high_y {d} hd := by
    refine ⟨1024/5*d, by positivity, 64/25, by norm_num, ?_⟩
    rw [← sub_nonneg, high_y]
    exact smul_nonneg (by positivity) (QMat.sq_nonneg _)

end AtomPair

public theorem atomAPI [HMat.RegionTheory] : AtomAPI where
  slot_pair a t := (a.good t).2.1
  slot_size a t := (a.good t).2.2.1
  same a s t :=
    ⟨⟨a.fits _ (a.le_row _), a.fits _ (a.le_row _)⟩,
      (a.good s).2.1.trans (a.good t).2.1.symm,
      (a.good s).2.2.1.trans (a.good t).2.2.1.symm⟩
  slot_width a := a.width_eq
  y_rowLE a := a.le_row 1 true
  grade_allows := AtomPair.allows
  grade_nonneg := AtomPair.grade_nn
  area a := a.area_one
  rotation a b _ := ⟨_, _, AtomPair.rot a b⟩
  run_shape hp n := (AtomPair.run hp n).1
  run_pair hp n := (AtomPair.run hp n).2.1
  run_independent hp n := (AtomPair.run hp n).2.2

end OAI.NumberTheory.BSD.RADCOM.C05.Couple
