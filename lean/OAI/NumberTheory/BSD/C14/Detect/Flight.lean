module

public import OAI.NumberTheory.BSD.C14.Detect.Scales
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeMore
public import OAI.NumberTheory.BSD.C15.Mixed.Energy
import OAI.NumberTheory.BSD.AG.Widths.Scale

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Detect
open Mixed FMat

variable {ι : Type} [Fintype ι]

/-- A transfer problem. -/
structure Flight (ι : Type) [Fintype ι] where
  /-- Interpolation constants. -/
  s : Sizes
  /-- Each bit width. -/
  A : ℚ
  /-- Packet depth per bit. -/
  chip : ℚ
  /-- Output width. -/
  w : ℚ
  /-- Output packet depth. -/
  d : ℚ
  /-- Signed word. -/
  e : ι → ℤ
  /-- Input centers. -/
  b : ι → ℚ
  /-- Output center. -/
  c : ℚ
  /-- Bit slots. -/
  p : ι → Pair
  /-- Interpolation slot. -/
  y : Pair
  /-- Output slot. -/
  z : Pair
  /-- Product page; varies to match definitional choices. -/
  Zat : ℚ → Shape
  Z_eq (a : ℚ) : Zat a = ∑ i, (p i).line (b i) a
  A_pos : 0 < A
  chip_pos : 0 < chip
  chip_lt : chip < A
  d_lt : d < w
  large : Fintype.card ι * (8*w*s.M^2) ≤ A
  deep : s.r + s.h + Fintype.card ι * chip ≤ d
  signs (i : ι) : |e i| ≤ 1
  center : c = s.M * ∑ i, (e i : ℚ) * b i
  pv (i : ι) : (p i).Valid
  yv : y.Valid
  zv : z.Valid
  apart : Pairwise fun i j => (p i).Apart (p j)
  py (i : ι) : (p i).Apart y
  pz (i : ι) : (p i).Apart z
  yz : y.Apart z

namespace Flight
variable (f : Flight ι)

abbrev U : ℚ := f.s.wide f.w

/-- Spectators at starting width. -/
abbrev Z : Shape := f.Zat f.A

abbrev Y : Shape := f.y.line 0 f.U

abbrev extra : Shape := f.z.line 0 f.U

/-- Source shape. -/
def src : Shape := f.Z + f.Y + f.extra

/-- Spectators and Y at half width. -/
def rest : Shape := f.Zat (f.A/2) + f.y.line 0 (f.U/2)

/-- Desired unary factor. -/
abbrev out : Shape := f.z.line f.c f.w

def coeff (i : ι) : ℤ := f.s.M * f.e i

def tor : MarkRow := f.s.M • f.y.z.row

/-- Terms to add to z for a subset. -/
def offset (I : Finset ι) : MarkRow :=
  f.tor + ∑ i ∈ I, f.coeff i • (f.p i).z.row

/-- Sheared coordinate for a subset. -/
def coord (I : Finset ι) : MarkRow :=
  f.offset I + f.z.z.row

abbrev ξ : MarkRow := f.coord Finset.univ

/-- Corresponding translated form as needed for polarization. -/
def translated : MarkRow := f.ξ - f.c • f.z.u.row

/-- Difference using multiple auxiliary copies. -/
def residual : MarkRow :=
  ∑ i, ((f.coeff i : ℚ) * f.b i) • ((f.p i).u.row - f.z.u.row)

/-- Target shape (sheared rest+out). -/
def target : Shape :=
  { f.src with w := f.rest.w + f.w • outer f.translated }

/-- Auxiliary correction to comparison. -/
def correction : Width := (4*f.w) • outer f.residual

/-- Depth when bits in I have been folded in. -/
def depth (I : Finset ι) : ℚ := f.s.r + f.s.h + I.card * f.chip

def SameLabel (X : Case) : Prop := ∀ i, label X (f.p i).u = label X f.z.u

lemma coeff_bound (i : ι) : |f.coeff i| ≤ f.s.M := by
  rw [coeff, abs_mul, Int.abs_natCast]
  exact mul_le_of_le_one_right (Int.natCast_nonneg _) (f.signs i)

lemma center_eq : f.c = ∑ i, (f.coeff i : ℚ) * f.b i := by
  rw [f.center, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff, Int.cast_mul, Int.cast_natCast, mul_assoc]

lemma coord_empty : f.coord ∅ = f.tor + f.z.z.row := by simp [coord, offset]

lemma coord_insert [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I) :
    f.coord (insert i I) = f.coord I + f.coeff i • (f.p i).z.row := by
  simp only [coord, offset, Finset.sum_insert hi]; abel

lemma translated_eq : f.translated =
    ((f.s.M:ℚ) • f.y.z.row +
      (∑ i, (f.coeff i : ℚ) • (f.p i).row (f.b i))) + f.z.z.row + f.residual := by
  simp only [translated, ξ, coord, offset, tor, residual, Pair.row, smul_sub,
    Finset.sum_sub_distrib, smul_smul]
  rw [← Finset.sum_smul, ← f.center_eq]
  simp_rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
  abel

lemma depth_empty : f.depth ∅ = f.s.r + f.s.h := by simp [depth]

lemma depth_insert [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I) :
    f.depth (insert i I) = f.depth I + f.chip := by
  simp [depth, Finset.card_insert_of_notMem hi, add_mul, ← add_assoc]

lemma depth_pos (I : Finset ι) : 0 < f.depth I :=
  add_pos_of_pos_of_nonneg (add_pos f.s.r_pos f.s.h_pos)
    (mul_nonneg (by positivity) f.chip_pos.le)

lemma depth_le (I : Finset ι) : f.depth I ≤ f.d :=
  le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Finset.card_le_univ I) f.chip_pos.le)) f.deep

lemma d_pos : 0 < f.d := (f.depth_pos ∅).trans_le (f.depth_le _)
lemma w_pos : 0 < f.w := f.d_pos.trans f.d_lt
lemma U_large : 8*f.w*f.s.M^2 ≤ f.U := f.s.le_wide f.w

lemma h_lt : f.s.h < f.U := by
  refine lt_of_le_of_lt ?_ (f.s.wide_gt f.w_pos.le)
  exact le_add_of_nonneg_left
    (add_nonneg f.s.spread_nonneg (mul_nonneg f.s.r_pos.le (sq_nonneg _)))

lemma U_pos : 0 < f.U := f.s.h_pos.trans f.h_lt

lemma Zsame (a a' : ℚ) : (f.Zat a).Same (f.Zat a') :=
  by rw [f.Z_eq, f.Z_eq]; exact .sum fun _ _ => Pair.line_same ..

lemma rest_same : f.rest.Same (f.Z + f.Y) :=
  (f.Zsame _ _).add (Pair.line_same ..)

lemma product_same : (f.rest + f.out).Same f.src :=
  f.rest_same.add (Pair.line_same ..)

lemma target_same : f.target.Same f.src := ⟨rfl,rfl⟩

lemma ZY_apart : f.Z.Apart f.Y := by
  rw [Z, f.Z_eq]
  exact (Shape.apart_sum_left ..).mpr fun i _ => (f.py i).line

lemma extra_apart : (f.Z + f.Y).Apart f.extra := by
  rw [Z, f.Z_eq]
  exact (Shape.apart_add_left ..).mpr
    ⟨(Shape.apart_sum_left ..).mpr (fun i _ => (f.pz i).line), f.yz.line⟩

lemma rest_apart : f.rest.Apart f.out :=
  f.extra_apart.congr f.rest_same.symm (Pair.line_same ..)

lemma y_mem : f.y.z ∈ f.rest.z := by simp [rest]

lemma p_mem (i : ι) : (f.p i).z ∈ f.rest.z := by
  rw [rest, Shape.add_z, f.Z_eq, Shape.sum_z]
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)

lemma rest_sub : f.rest.z ⊆ f.src.z := by
  rw [← f.product_same.1, Shape.add_z]
  exact Finset.subset_union_left

lemma z_mem : f.z.z ∈ f.src.z := by simp [src, extra]

lemma p_u_mem (i : ι) : (f.p i).u ∈ f.src.u := by
  rw [src, Shape.add_u, Shape.add_u, Z, f.Z_eq, Shape.sum_u]
  exact Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩))

lemma z_u_mem : f.z.u ∈ f.src.u := by simp [src, extra]

lemma residual_good : GoodRowIn f.src.u .E f.residual :=
  .sum fun i _ => .qsmul (.sub
    (.axis (f.p_u_mem i) (f.pv i).color_u (f.pv i).div_u)
    (.axis f.z_u_mem f.zv.color_u f.zv.div_u)) _

lemma correction_zero {X : Case} (h : f.SameLabel X) :
    energy X f.correction = 0 := by
  have dot : dotV (vec X) f.residual = 0 := by
    rw [residual, map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_rat_smul, map_sub, dotV_row, dotV_row, vec_eq (h i), sub_self, smul_zero]
  rw [correction, map_rat_smul, energy_outer X (f.residual_good.1.real rfl), dot]
  simp

lemma offset_good (I : Finset ι) : GoodRowIn f.rest.z .E (f.offset I) :=
  .add (.nsmul (.axis f.y_mem f.yv.color_z f.yv.div_z) _)
    (.sum fun i _ => .zsmul (.axis (f.p_mem i) (f.pv i).color_z (f.pv i).div_z) _)

lemma coord_good (I : Finset ι) : GoodRowIn f.src.z .E (f.coord I) :=
  .add ((f.offset_good I).mono f.rest_sub) (.axis f.z_mem f.zv.color_z f.zv.div_z)

lemma coord_ne (I : Finset ι) : f.coord I ≠ 0 := by
  intro h
  have ho : f.offset I f.z.z = 0 := by
    by_contra h
    exact Finset.disjoint_left.mp f.rest_apart.z
      ((f.offset_good I).2 (Finsupp.mem_support_iff.mpr h)) (Finset.mem_singleton_self _)
  have := DFunLike.congr_fun h f.z.z
  simp [coord, ho, Axis.row] at this

private lemma row_ag {i : Axis} (h : i.color = .E) : AGRow false .E i.row := by
  rw [← h]
  exact i.agRow

lemma offset_int (I : Finset ι) : AGRow false .E (f.offset I) :=
  .add (.nsmul (row_ag f.yv.color_z) _)
    (.sum fun i _ => .zsmul (row_ag (f.pv i).color_z) _)

lemma coord_int (I : Finset ι) : AGRow false .E (f.coord I) :=
  .add (f.offset_int I) (row_ag f.zv.color_z)

/-- Label of partial sum packet under the triangle step. -/
def site {G : Type} [AddCommGroup G] (x : ι → G) (I : Finset ι) : G :=
  -(f.s.M • ∑ i, f.e i • x i) + ∑ i ∈ I, f.coeff i • x i

variable {G : Type} [AddCommGroup G] (x : ι → G)

lemma site_empty : f.site x ∅ = -(f.s.M • ∑ i, f.e i • x i) := by simp [site]

lemma site_insert [DecidableEq ι] {I : Finset ι} {i : ι} (hi : i ∉ I) :
    f.site x (insert i I) = f.site x I + f.coeff i • x i := by
  rw [site, site, Finset.sum_insert hi, add_assoc]
  rw [add_comm (f.coeff i • x i)]

lemma site_all : f.site x Finset.univ = 0 := by
  simp [site, coeff, mul_smul, Finset.smul_sum]

end Flight
end OAI.NumberTheory.BSD.C14.Detect
