module
public import OAI.NumberTheory.BSD.RADCOM.C04.Index
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C04.Raster

open QMat
open scoped Quaternion
variable {g : ℕ}

/-- First g axes into ambient. -/
def inc (g : ℕ) : QMat (Fin g) ℕ := select Fin.val

@[simp] lemma entriesIn_inc {S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    (s : S) (g) : (inc g).EntriesIn s :=
  entriesIn_select s _

@[simp] lemma inc_cols (g) : (inc g).Cols (Finset.range g) :=
  cols_select fun i => Finset.mem_range.mpr i.isLt

@[simp] lemma inc_adj (g) : inc g * (inc g).adj = 1 :=
  select_mul_adj Fin.val_injective

@[simp] lemma adj_inc (g) : (inc g).adj * inc g = diagId (Finset.range g) :=
  adj_mul_select Fin.val_injective (by ext; simp)

@[simp] lemma unitRow_inc (i : Fin g) : unitRow i * inc g = unitRow i.val := by
  apply QMat.ext
  intro _ _
  simp [inc, select_apply, unitRow_apply, eq_comm]

/-- Restriction of wall or query row to the finite axes. -/
def prj (g : ℕ) (v : QRow ℕ) : QRow (Fin g) := v * (inc g).adj

@[simp] lemma prj_apply (v : QRow ℕ) (i) (j : Fin g) :
    prj g v i j = v i j.val := by simp [prj, inc]

@[simp] lemma prj_unitRow (i : Fin g) : prj g (unitRow i.val) = unitRow i := by
  rw [prj, ← unitRow_inc, QMat.mul_assoc, inc_adj, QMat.mul_one]

@[simp] lemma prj_add (v v' : QRow ℕ) : prj g (v + v') = prj g v + prj g v' :=
  QMat.add_mul ..

@[simp] lemma prj_sub (v v' : QRow ℕ) : prj g (v - v') = prj g v - prj g v' :=
  QMat.sub_mul ..

lemma prj_inc {v : QRow ℕ} (hv : v.Cols (Finset.range g)) : prj g v * inc g = v := by
  rw [prj, QMat.mul_assoc, adj_inc, hv.mul_diagId]

/-- Admissible wall direction at arity `g`. -/
structure Ray (g : ℕ) (v : QRow ℕ) : Prop extends v.Normed where
  cols : v.Cols (Finset.range g)

lemma ray_unit (i : Fin g) : Ray g (unitRow i.val) :=
  ⟨normed_unitRow _, cols_unitRow (Finset.mem_range.mpr i.isLt)⟩

lemma ray_add {i j : Fin g} (h : i ≠ j) : Ray g (unitRow i.val + unitRow j.val) :=
  ⟨normed_unitRow_add (fun e => h (Fin.ext e)), (ray_unit i).cols.add (ray_unit j).cols⟩

lemma ray_sub {i j : Fin g} (h : i < j) : Ray g (unitRow i.val - unitRow j.val) :=
  ⟨normed_unitRow_sub h, (ray_unit i).cols.sub (ray_unit j).cols⟩

lemma Ray.normed_prj {v : QRow ℕ} (hv : Ray g v) : (prj g v).Normed := by
  constructor
  · obtain ⟨w, hw, e⟩ := hv.exists_section
    refine ⟨hv.int.mul (entriesIn_inc _ _).adj, inc g * w, (entriesIn_inc _ _).mul hw, ?_⟩
    rw [← QMat.mul_assoc, prj_inc hv.cols, e]
  · obtain ⟨i, hi, hz⟩ := hv.first_pos
    have hir := hv.cols (by intro e; simp [e] at hi : v () i ≠ 0)
    refine ⟨⟨i, Finset.mem_range.mp hir⟩, by simpa, fun j hj => ?_⟩
    rw [prj_apply]
    exact hz j hj

lemma ray_wall {w : WI} (hw : WI.Legal (Finset.range g) w)
    {l} (hl : l ∈ w.support) : Ray g l.1 :=
  ⟨(hw.valid (Finsupp.mem_support_iff.mp hl)).1,
   (hw.valid (Finsupp.mem_support_iff.mp hl)).2⟩

/-- Residual frame data. Elliptic matrix `φ`, slot ages `a`, multiplicity `b`. -/
structure Frame (g : ℕ) where
  φ : QMat (Fin g) (Fin g)
  a : Fin g → ℝ
  b : ℕ

namespace Frame

/-- Row on expanded axes. -/
def row (r : Frame g) (i : Fin g) : QRow ℕ := unitRow i * r.φ * inc g

@[simp] lemma prj_row (r : Frame g) (i) : prj g (r.row i) = unitRow i * r.φ := by
  rw [prj, row, QMat.mul_assoc, inc_adj, QMat.mul_one]

lemma row_cols (r : Frame g) (i) : (r.row i).Cols (Finset.range g) :=
  (inc_cols g).mul _

lemma row_id {r : Frame g} (hr : r.φ = 1) (i) : r.row i = unitRow i.val := by
  simp [row, hr]

/-- Frame width in finite axes. -/
def width (r : Frame g) : HMat (Fin g) := (HMat.diag r.a).pull r.φ

/-- Validity (independently of wall list). -/
structure Valid (r : Frame g) : Prop where
  int : r.φ.EntriesIn qInt
  apos (i) : 0 < r.a i
  arat (i) : RatReal (r.a i)
  bpos : 0 < r.b
  vol : r.φ.vol = (r.b : ℝ)

lemma Valid.unit {r : Frame g} (hr : r.Valid) : IsUnit r.φ := by
  have h : 0 < r.φ.vol := hr.vol.symm ▸ Nat.cast_pos.mpr hr.bpos
  rw [QMat.vol, HMat.det, HMat.mat_sq, QMat.gdet_mul] at h
  by_contra hn
  simp [QMat.gdet_eq_zero.mpr hn] at h

/-- Diagonal frame with axes `a`. -/
def diag (a : Fin g → ℝ) : Frame g := ⟨1, a, 1⟩

@[simp] lemma diag_phi (a : Fin g → ℝ) : (diag a).φ = 1 := rfl
@[simp] lemma diag_a (a : Fin g → ℝ) : (diag a).a = a := rfl
@[simp] lemma diag_b (a : Fin g → ℝ) : (diag a).b = 1 := rfl

@[simp] lemma diag_row (a : Fin g → ℝ) (i) : (diag a).row i = unitRow i.val :=
  row_id rfl i

@[simp] lemma diag_width (a : Fin g → ℝ) : (diag a).width = HMat.diag a := by
  apply HMat.ext
  simp [width]

lemma valid_diag {a : Fin g → ℝ} (ha : ∀ i, 0 < a i) (hr : ∀ i, RatReal (a i)) :
    (diag a).Valid :=
  ⟨entriesIn_one _, ha, hr, Nat.zero_lt_one, by simp [QMat.vol, HMat.det]⟩

end Frame

/-- Ready to project: residual frame at a wall-list, in the coordinates
used by the elliptic geometry. -/
structure Ready (R : ℕ) (w : WI) (r : Frame g) : Prop extends r.Valid where
  gpos : 0 < g
  Rpos : 0 < R
  legal : WI.Legal (Finset.range g) w
  balance :
    r.width + (∑ l ∈ w.support, w l • (prj g l.1).sq)
      = (R : ℝ) • (1 : HMat (Fin g))

end OAI.NumberTheory.BSD.RADCOM.C04.Raster
