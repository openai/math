module
public import OAI.NumberTheory.BSD.C15.Drop.Trade
public import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
public import OAI.NumberTheory.BSD.C15.Mixed.Energy
import OAI.NumberTheory.BSD.C15.Drop.Young
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Trade shapes

For the price decrease argument. Here $Q(a,b)$ is the joint (translated)
shape. Write $Q^-$ (Qv) before widening, $Q^+$ (Qw) after. The key
semidefinite comparison is
$$ Q^- ≤ Q^+ - e[z_x-z_y] + r [u_x-u_y] $$
for some $r ≥ 0$. Square brackets denote row squares.
Since the correction factor with coefficient $r$ is auxiliary and has
zero energy, this will yield arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Mixed.Trade

open FMat
open scoped ComplexOrder

variable {X : Case} (T : Trade X)

abbrev xL (a : ℚ) := T.x.line T.c a
abbrev yL (b : ℚ) := T.y.line T.c b
abbrev Q (a b : ℚ) := T.xL a + T.yL b
abbrev Qv := T.Q T.v₁ T.v₂
abbrev Qw := T.Q T.w₁ T.w₂

abbrev dz := T.x.z.row - T.y.z.row
abbrev du := T.x.u.row - T.y.u.row
abbrev delta := T.e • outer T.dz
abbrev xw (i : ℚ) := i • T.x.z.sq
abbrev yw (j : ℚ) := j • T.y.z.sq
abbrev xyw (i j : ℚ) := T.xw i + T.yw j

theorem ux (a) : (T.xL a).Unary T.x.z a := T.hx.unary ..
theorem uy (b) : (T.yL b).Unary T.y.z b := T.hy.unary ..

theorem join (a b) : (T.xL a).Join (T.yL b) (T.Q a b) :=
  (T.ux a).join (T.uy b).toValid T.apart.line

theorem valid (a b) : (T.Q a b).Valid := (T.join a b).valid

theorem x_mem : T.x.z ∈ T.Qw.z := (T.join ..).z_left (T.ux _).mem
theorem y_mem : T.y.z ∈ T.Qw.z := (T.join ..).z_right (T.uy _).mem

theorem x_row : GoodRowIn T.Qw.z .E T.x.z.row := (T.valid ..).row_z T.x_mem
theorem y_row : GoodRowIn T.Qw.z .E T.y.z.row := (T.valid ..).row_z T.y_mem

theorem dz_row : GoodRowIn T.Qw.z .E T.dz := T.x_row.sub T.y_row
theorem du_row : GoodRowIn T.Qw.u .E T.du :=
  (T.hx.urow.mono Finset.subset_union_left).sub (T.hy.urow.mono Finset.subset_union_right)

theorem xw_ok (i) : GoodWidthIn T.Qw.z (T.xw i) := (T.valid ..).outer_z T.x_row i
theorem yw_ok (j) : GoodWidthIn T.Qw.z (T.yw j) := (T.valid ..).outer_z T.y_row j
theorem xyw_ok (i j) : GoodWidthIn T.Qw.z (T.xyw i j) := (T.xw_ok i).add (T.yw_ok j)
theorem delta_ok : GoodWidthIn T.Qw.z T.delta := (T.valid ..).outer_z T.dz_row T.e

theorem step_xy (a b i j) : ((T.Q a b).dec (T.xyw i j)).Step (T.Q a b) (T.xyw i j) :=
  .dec (T.valid ..) (T.xyw_ok ..)

theorem join_dec (a b i j) :
    ((T.xL a).dec (T.xw i)).Join ((T.yL b).dec (T.yw j)) ((T.Q a b).dec (T.xyw i j)) :=
  (T.join a b).dec (((T.ux a).sq i).mono (T.xL a).sub_z)
    (((T.uy b).sq j).mono (T.yL b).sub_z)

theorem good_dec {a b i j} (h : i < a) (h' : j < b) :
    ((T.Q a b).dec (T.xyw i j)).Good :=
  (T.join_dec a b i j).good
    (((T.ux a).dec i).good (sub_pos.mpr h))
    (((T.uy b).dec j).good (sub_pos.mpr h'))

theorem good {a b} (ha : 0 < a) (hb : 0 < b) : (T.Q a b).Good :=
  (T.join a b).good ((T.ux a).good ha) ((T.uy b).good hb)

theorem gv : T.Qv.Good := T.good T.hv₁ T.hv₂
theorem gw : T.Qw.Good := T.good T.hw₁ T.hw₂

theorem step_delta : (T.Qw.dec T.delta).Step T.Qw T.delta :=
  .dec T.gw.toValid T.delta_ok

theorem xyw_add (i j a b) :
    T.xyw i j + T.xyw a b = T.xyw (i+a) (j+b) := by
  unfold xyw xw yw
  rw [add_smul, add_smul]
  exact add_add_add_comm ..

theorem du_energy : energy X (outer T.du) = 0 := energy_outer_sub T.label

private theorem reserve {a e : ℚ} (he : 0 < e) (h : e*a < 1) (c : ℚ) :
    ∃ r : ℚ, 0 < r ∧ e*(a+c^2/r) ≤ 1 :=
  ⟨e*c^2 / (1-e*a) + 1, by cash, by cash⟩

theorem comparison : ∃ r : ℚ, 0 < r ∧
    T.Qv.w ≤ (T.Qw.dec T.delta).w + r • outer T.du := by
  have : PosSMulMono ℚ Width := by
    constructor
    intro t ht _ _ hw
    rw [← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_le_smul_of_nonneg_left hw (Rat.cast_nonneg.mpr ht)
  have ha := YoungW.single (sub_pos.mpr T.gap₁) (T.x.row T.c)
  have hb := YoungW.single (sub_pos.mpr T.gap₂) (T.y.row T.c)
  have ht : T.e * (1 / (T.w₁ - T.v₁) + 1 / (T.w₂ - T.v₂)) < 1 := by
    simpa only [mul_add, ← mul_div_assoc, mul_one] using T.thin
  obtain ⟨r, hr, hr'⟩ := reserve T.he ht T.c
  have h := ((ha.sub hb).add (YoungW.single_scale hr T.c T.du)).bound T.he.le hr'
  have hz : T.x.row T.c - T.y.row T.c + T.c • T.du = T.dz := by
    unfold Pair.row du dz
    rw [smul_sub]
    abel
  rw [hz, sub_smul, sub_smul, sub_add_sub_comm] at h
  change T.delta ≤ T.Qw.w - T.Qv.w + r • outer T.du at h
  rw [sub_add_eq_add_sub] at h
  refine ⟨r, hr, ?_⟩
  rw [Shape.dec_w, sub_add_eq_add_sub]
  exact le_sub_comm.mp h

theorem marker_le : T.Qv.marker ≤ (T.Qw.dec T.delta).marker := by
  obtain ⟨r, _, h⟩ := T.comparison
  have hs : T.Qv.Same ((T.Qw.dec T.delta).inc (r • outer T.du)) := ⟨rfl, rfl⟩
  exact (hs.marker_le h).trans_eq (T.step_delta.left.inc_u_marker (T.gw.outer_u T.du_row r).2)

theorem gd : (T.Qw.dec T.delta).Good :=
  T.gv.mono_marker T.step_delta.left rfl T.marker_le

theorem gd_dec {i j} (hi : i < T.v₁) (hj : j < T.v₂) :
    ((T.Qw.dec (T.xyw i j)).dec T.delta).Good := by
  rw [Shape.dec_dec, add_comm, ← Shape.dec_dec]
  refine (T.good_dec hi hj).mono_marker (T.gd.toValid.dec_z (T.xyw_ok ..)) rfl ?_
  rw [Shape.dec_marker, Shape.dec_marker (T.Qw.dec T.delta)]
  exact sub_le_sub T.marker_le le_rfl

end OAI.NumberTheory.BSD.Mixed.Trade
