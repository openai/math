module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Reading
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Mixed
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Chamber width changes

Expanding widths is an allowed substitution. We present diagonal
widths in normalized split form `A+C`; the physical widths are
then `k.s • A + k.c • C`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired
open SF HMat

/-- A fit diagonal, presented as y width plus z width. -/
structure Split (p : Finset Pos) (A C : HMat ℕ) : Prop where
  y : A.DP (yAxes p)
  z : C.DP (zAxes p)
  fit : Fit p (A+C)

def volY (p : Finset Pos) (A : HMat ℕ) : ℝ := ∏ x ∈ p, A.diagonal x.b
def volZ (p : Finset Pos) (C : HMat ℕ) : ℝ := ∏ x ∈ p, C.diagonal x.a

variable {p : Finset Pos} {A C D : HMat ℕ} {k : Chamber} {x : Pos}

lemma Fit.split (h : Fit p D) : ∃ A C, Split p A C ∧ D = A+C := by
  obtain ⟨A,C,y,z,e⟩ := (marks_eq p ▸ h.toDP).split (axes_disjoint ..)
  exact ⟨A,C,⟨y,z,e ▸ h⟩,e⟩

lemma volY_pos (h : A.DP (yAxes p)) : 0 < volY p A :=
  Finset.prod_pos fun _ hx => h.pos (b_mem_yAxes.mpr hx)

lemma volZ_pos (h : C.DP (zAxes p)) : 0 < volZ p C :=
  Finset.prod_pos fun _ hx => h.pos (a_mem_zAxes.mpr hx)

lemma volY_rat_smul (p A) (r : ℚ) :
    volY p (r • A) = (r : ℝ)^p.card * volY p A := by
  simp only [volY, diagonal_rat_smul, Finset.prod_mul_distrib, Finset.prod_const]

lemma volZ_rat_smul (p C) (r : ℚ) :
    volZ p (r • C) = (r : ℝ)^p.card * volZ p C := by
  simp only [volZ, diagonal_rat_smul, Finset.prod_mul_distrib, Finset.prod_const]

lemma det_dp {s : Finset ℕ} (h : A.DP s) :
    (A.restr s).det = ∏ i ∈ s, A.diagonal i := by
  nth_rw 1 [h.diag.eq_diagOn h.on]
  rw [restr_diagOn, det_diag]
  refine Eq.trans ?_ (s.prod_attach A.diagonal)
  exact Finset.prod_congr rfl fun i _ => abs_of_pos (h.pos i.property)

lemma det_y (h : A.DP (yAxes p)) : (A.restr (yAxes p)).det = volY p A := by
  rw [det_dp h, yAxes, Finset.prod_image Pos.b_injective.injOn]
  rfl

lemma det_z (h : C.DP (zAxes p)) : (C.restr (zAxes p)).det = volZ p C := by
  rw [det_dp h, zAxes, Finset.prod_image Pos.a_injective.injOn]
  rfl

namespace Split

lemma y_scaled (f : Split p A C) (g : k.Good) :
    (k.s • A).DP (yAxes p) := f.y.rat_smul g.s_pos

lemma z_scaled (f : Split p A C) (g : k.Good) :
    (k.c • C).DP (zAxes p) := f.z.rat_smul g.c_pos

lemma diag_y (f : Split p A C) (x : Pos) :
    (A+C).diagonal x.b = A.diagonal x.b := by
  rw [diagonal_add, f.z.on.diagonal_eq_zero b_notMem_zAxes, add_zero]

lemma diag_z (f : Split p A C) (x : Pos) :
    (A+C).diagonal x.a = C.diagonal x.a := by
  rw [diagonal_add, f.y.on.diagonal_eq_zero a_notMem_yAxes, zero_add]

lemma balance (f : Split p A C) (hx : x ∈ p) :
    Balance (A.diagonal x.b) (C.diagonal x.a) :=
  ⟨f.y.pos (b_mem_yAxes.mpr hx), f.z.pos (a_mem_zAxes.mpr hx),
    by simpa only [f.diag_y, f.diag_z] using f.fit.bal x hx⟩

lemma volume_eq (f : Split p A C) :
    volume p (A+C) = volY p A * volZ p C := by
  simp only [volume, f.diag_y, f.diag_z, Finset.prod_mul_distrib, volY, volZ]

end Split

lemma Fit.volume_pos (f : Fit p D) : 0 < volume p D := by
  obtain ⟨A,C,s,rfl⟩ := f.split
  rw [s.volume_eq]
  exact mul_pos (volY_pos s.y) (volZ_pos s.z)

namespace Chamber

lemma Good.unit_pos (g : k.Good) (p) : 0 < k.unit p :=
  mul_pos (mul_pos g.mass_pos (pow_pos g.s_pos' _)) (pow_pos g.c_pos' _)

variable (k)

lemma frame_allowed (p) : (k.frame p).Allowed :=
  (band_width p k.ry k.rz).allowed.mat

lemma frame_cols (p) : (k.frame p).Cols (marks p) :=
  (band_width p k.ry k.rz).on.cols

lemma expand_width (h : D.Width (marks p)) : (k.expand p D).Width (marks p) :=
  h.allowed.pull_width (k.frame_allowed _) (k.frame_cols _)

lemma expand_zero (p) : k.expand p 0 = 0 :=
  zero_pull _

lemma expand_add (p A C) : k.expand p (A+C) = k.expand p A + k.expand p C :=
  add_pull ..

lemma expand_smul (p A) (r : ℚ) : k.expand p (r • A) = r • k.expand p A := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ, expand, smul_pull]

lemma expand_mono (p) : Monotone (k.expand p) :=
  pull_mono _

lemma expand_ray (h : Ray (marks p) D) : Ray (marks p) (k.expand p D) :=
  ⟨on_pull _ (k.frame_cols _), h.step.pull (k.frame_allowed _)⟩

private lemma pull_double {y z : Finset ℕ} (h : A.On y) (disj : Disjoint y z)
    (a b : ℚ) : A.pull (a • QMat.diagId y + b • QMat.diagId z) = a^2 • A := by
  conv_lhs => rw [← h.pull_diagId, ← pull_mul]
  simp only [← Rat.cast_smul_eq_qsmul ℝ]
  rw [QMat.mul_add, QMat.mul_smul, QMat.mul_smul, QMat.diagId_mul_diagId,
    QMat.diagId_mul_diagId, Finset.disjoint_iff_inter_eq_empty.mp disj,
    QMat.diagId_empty, smul_zero, add_zero, Finset.inter_self]
  apply HMat.ext
  rw [mat_pull, QMat.adj_smul, QMat.mul_smul, QMat.smul_mul, QMat.smul_mul,
    ← mat_pull, h.pull_diagId, smul_smul, mat_smul, Rat.cast_pow, sq]

lemma expand_y (h : A.On (yAxes p)) : k.expand p A = k.s • A :=
  pull_double h (axes_disjoint p p) k.ry k.rz

lemma expand_z (h : C.On (zAxes p)) : k.expand p C = k.c • C := by
  rw [expand, frame, band, add_comm]
  exact pull_double h (axes_disjoint p p).symm k.rz k.ry

lemma expand_split (ha : A.On (yAxes p)) (hc : C.On (zAxes p)) :
    k.expand p (A+C) = k.s • A + k.c • C := by
  rw [expand_add, expand_y k ha, expand_z k hc]

lemma expand_vy (σ : Pin p) (r) : k.expand p (σ.vy r) = k.s • σ.vy r :=
  k.expand_y (on_step (b_mem_yAxes.mpr σ.x_mem) (b_mem_yAxes.mpr σ.y_mem) _)

lemma expand_vz (σ : Pin p) (r) : k.expand p (σ.vz r) = k.c • σ.vz r :=
  k.expand_z (on_step (a_mem_zAxes.mpr σ.x_mem) (a_mem_zAxes.mpr σ.y_mem) _)

end Chamber

lemma Split.expand (f : Split p A C) (k) :
    Chamber.expand k p (A+C) = k.s • A + k.c • C :=
  k.expand_split f.y.on f.z.on

lemma Chamber.Good.expand_dp (g : k.Good) (f : Fit p D) :
    (k.expand p D).DP (yAxes p ∪ zAxes p) := by
  obtain ⟨A,C,s,rfl⟩ := f.split
  rw [s.expand]
  exact (s.y_scaled g).add_union (s.z_scaled g)

end OAI.NumberTheory.BSD.RADCOM.Paired
