module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Perch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardWing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory

/-!
# Ruling charts: stationary and boosted

* Screen: The screen model on a perch
* Bearing: The shape of a ruling chart
* Warp: The affine boost map
* Rack: Widths on ordinary charts and their boosted views
* Line: Evolution along a ruling
* Scroll: Reading the ordinary pose from an untiled wing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Screen: The screen model on a perch

Consequences at a point of approximate orthonormality in the two-space.
-/

section

open ZoomCalc Geo DSL SW.Rosen
open scoped Matrix

variable [Zoom]

namespace Perch

/-- Good screen at a point. -/
structure Screen (d : Perch) (a : Coord K) : Prop where
  upper : Price 0 (d.upper a)
  det : Low 0 (d.upper a).det
  tiny : High 0 d.tiny

variable {d : Perch} {a : Coord K}

theorem screen_of_close [ArcTheory] {p : ℝ} (hp : 0 < p)
    (b : Price p (d.upper a - 1)) (t : High 0 d.tiny) : d.Screen a := by
  have v (x : Mat2 K) (hx : x ∈ disc 0 1) : Price 0 x := by
    rw [← sub_add_cancel x 1]
    exact (mem_disc.mp hx).price.add Price.one
  have l := mem_disc.mpr (b.high hp)
  refine ⟨v _ l, ?_, t⟩
  have k := Hol.id.detZ.price_sub_disc (fun x hx => (v x hx).detZ) l mem_disc_self b
  simp only [mul_zero, zero_add, sub_zero, Matrix.det_one] at k
  simpa using ExactPrice.one.low.add (k.high hp)

namespace Screen

variable (g : d.Screen a)
include g

theorem upper_pos : 0 < (d.upper a).det := by
  apply lt_of_le_of_ne _ g.det.ne_zero.symm
  rw [Perch.upper, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_nonneg _

theorem lower_inv : d.lower a = (d.upper a)⁻¹ :=
  clipMat_of_le (g.tiny.abs_lt g.det).le

theorem upper_det : ExactPrice 0 (d.upper a).det :=
  ⟨by simpa using g.upper.detZ, g.det⟩

theorem lower_det : ExactPrice 0 (d.lower a).det := by
  rw [g.lower_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  simpa only [neg_zero] using g.upper_det.inv

theorem lower_pos : 0 < (d.lower a).det := by
  rw [g.lower_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_pos.mpr g.upper_pos

theorem symm : (d.lower a).IsSymm := by
  rw [g.lower_inv]
  exact (Matrix.isSymm_mul_transpose_self _).inv

theorem inverse : d.lower a * d.upper a = 1 := by
  rw [g.lower_inv]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.det.ne_zero)

theorem lower : Price 0 (d.lower a) := by
  rw [g.lower_inv]
  simpa using g.upper.matrix_invZ g.det

theorem lower_close {p} (b : Price p (d.upper a - 1)) :
    Price p (d.lower a - 1) := by
  simpa only [mul_sub, mul_one, g.inverse, neg_sub, zero_add] using (g.lower.matMul b).neg

theorem ortho : (d.frame a)ᵀ * d.lower a * d.frame a = 1 := by
  rw [mul_assoc, mul_eq_one_comm, mul_assoc]
  exact g.inverse

omit g in
theorem quarter_sq : d.quarter a ^ 2 = K.sqrt (d.lower a).det :=
  K.sq_sqrt (K.sqrt_nonneg _)

theorem volume_pos : 0 < d.volume a := by
  rw [volume, quarter_sq]
  exact K.sqrt_pos.mpr g.lower_pos

theorem volume_sq : d.volume a ^ 2 = (d.lower a).det := by
  rw [volume, quarter_sq]
  exact K.sq_sqrt g.lower_pos.le

theorem quarter : ExactPrice 0 (d.quarter a) := by
  simpa only [zero_div] using! (g.lower_det.sqrt g.lower_pos.le).sqrt (K.sqrt_nonneg _)

theorem clip : clipInv d.tiny (d.quarter a) = (d.quarter a)⁻¹ :=
  clipInv_of_le (g.tiny.abs_lt g.quarter.low).le

theorem volume_exact : ExactPrice 0 (d.volume a) := by
  simpa only [mul_zero] using! g.quarter.pow 2

theorem frame : Price 0 (d.frame a) := by
  intro i j
  have e : (d.frame a i j) ^ 2 ≤ d.upper a i i := by
    simp only [Perch.upper, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.single_le_sum (fun k _ => mul_self_nonneg (d.frame a i k))
      (Finset.mem_univ j)
  have v := (g.upper.entry i i).of_abs_le
    (by rw [abs_of_nonneg (sq_nonneg _)]; exact e.trans (le_abs_self _) :
      |(d.frame a i j) ^ 2| ≤ _)
  have b := v.sqrt
  rwa [zero_div, K.sqrt_sq_eq_abs, price_abs_iff] at b

open ZoomCalc.KC

theorem symm_c : (cmat (d.lower a)).IsSymm := by
  rw [Matrix.IsSymm, ← cmat_transpose, g.symm]

theorem inverse_c : cmat (d.lower a) * cmat (d.upper a) = 1 := by
  rw [← cmat_mul, g.inverse, cmat_one]

theorem ortho_c : (cmat (d.frame a))ᵀ * cmat (d.lower a) * cmat (d.frame a) = 1 := by
  rw [← cmat_transpose, ← cmat_mul, ← cmat_mul, g.ortho, cmat_one]

end Screen

variable {X : Type} [Arcs X] {f : X → Coord K} {U : Set X}

theorem width_root [ElemTheory] {f : X → K} {p}
    (h : Hol f U) (e : ∀ x ∈ U, ExactPrice p (f x)) :
    Hol (fun x => K.sqrt (f x)) U :=
  fun _ ha i => (h ha i).sqrt (e _ (i zero_mem_delta)).low
    (fun _ ht => (e _ (i ht)).price.sub (e _ (i zero_mem_delta)).price)

/-- Width input for screen ingredients. -/
structure Clear (d : Perch) (f : X → Coord K) (U : Set X) : Prop where
  frame : Hol (fun x => d.frame (f x)) U
  screen : ∀ x ∈ U, d.Screen (f x)

namespace Clear

variable (h : d.Clear f U)
include h

theorem upper : Hol (fun x => d.upper (f x)) U :=
  h.frame.matMulZ h.frame.transposeZ

variable [ArcTheory]

theorem lower : Hol (fun x => d.lower (f x)) U :=
  (h.upper.matrix_invZ (fun _ hx => (h.screen _ hx).upper_det)).congr
    (fun _ hx => (h.screen _ hx).lower_inv.symm)

variable [ElemTheory]

theorem quarter : Hol (fun x => d.quarter (f x)) U :=
  width_root (width_root h.lower.detZ (fun _ hx => (h.screen _ hx).lower_det))
    (fun _ hx => (h.screen _ hx).lower_det.sqrt (h.screen _ hx).lower_pos.le)

theorem volume : Hol (fun x => d.volume (f x)) U :=
  h.quarter.pow 2

theorem quarter_inv : Hol (fun x => (d.quarter (f x))⁻¹) U :=
  h.quarter.inv (fun _ hx => (h.screen _ hx).quarter)

theorem clipped : Hol (fun x => clipInv d.tiny (d.quarter (f x))) U :=
  h.quarter_inv.congr (fun _ hx => (h.screen _ hx).clip.symm)

end Clear
end Perch

end

/-!
## Bearing: The shape of a ruling chart

Pointwise metric tests for a stationary Rosen chart, and their boosted
form. We use the prescribed last row to bypass expensive determinant
and volume estimates in boosted coordinates.
-/

section

open ZoomCalc Geo DSL
open scoped Matrix

/-- A Rosen-shaped metric with prescribed screen `Γ`. -/
structure Shape {R : Type} [Field R] (m : Geo.Mat R) (Γ : SW.Rosen.Mat2 R) : Prop where
  symm : m.IsSymm
  row (i) : m 3 i = if i = 0 then -1 else 0
  block (i j) : m (Wing.ys i) (Wing.ys j) = Γ i j

namespace Shape

variable {R : Type} [Field R] {m : Geo.Mat R} {Γ : SW.Rosen.Mat2 R}

theorem col (s : Shape m Γ) (i) : m i 3 = if i = 0 then -1 else 0 :=
  (s.symm.apply _ _).trans (s.row i)

theorem det (s : Shape m Γ) : m.det = -Γ.det := by
  rw [Matrix.det_succ_row m 3]
  simp only [s.row, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  change (-1 : R) ^ 3 * (-1) *
    (m 0 1 * m 1 2 * m 2 3 - m 0 1 * m 1 3 * m 2 2
      - m 0 2 * m 1 1 * m 2 3 + m 0 2 * m 1 3 * m 2 1 +
      m 0 3 * m (Wing.ys 0) (Wing.ys 0) * m (Wing.ys 1) (Wing.ys 1)
      - m 0 3 * m (Wing.ys 0) (Wing.ys 1) * m (Wing.ys 1) (Wing.ys 0)) = _
  simp only [s.block, s.col, show (2 : Fin 4) ≠ 0 by decide, one_ne_zero, ↓reduceIte]
  ring

theorem map {T : Type} [Field T] (s : Shape m Γ) (f : R →+* T) :
    Shape (m.map f) (Γ.map f) where
  symm := s.symm.map _
  row i := by simp only [Matrix.map_apply, s.row, apply_ite f, map_zero, map_neg, map_one]
  block _ _ := congrArg f (s.block _ _)

/-- The model metric has no drift entries. -/
theorem model (h : Γ.IsSymm) : Shape (SW.Rosen.metric Γ) Γ where
  symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> try rfl
    · exact h.apply 0 1
    · exact h.apply 1 0
  row i := by fin_cases i <;> rfl
  block i j := by fin_cases i <;> fin_cases j <;> rfl

theorem minor (s : Shape m Γ) {M} (t : Shape M Γ) {i j} (hi : i ≠ 0) (hj : j ≠ 0) :
    m i j = M i j := by
  have cases3 : ∀ k : Fin 4, k ≠ 0 → k = 3 ∨ ∃ l, k = Wing.ys l := by decide
  rcases cases3 _ hi with rfl | ⟨i, rfl⟩
  · rw [s.row, t.row]
  rcases cases3 _ hj with rfl | ⟨j, rfl⟩
  · rw [s.col, t.col]
  rw [s.block, t.block]

end Shape

variable [Zoom]

namespace Perch

/-- Stationary pose and volume tests. -/
structure Facet (d : Perch) (g : K4 → Geo.Mat K) (a : Coord K) (c : ℝ) : Prop where
  fee : 0 < c
  screen : d.Screen a
  shape : Shape (d.field g a) (d.lower a)
  negative : (g (d.pos a)).det < 0
  unit : Price (-c) d.unit
  unit_low : Low c d.unit
  J : Price (-c) (d.J a)
  g : Price (-c) (g (d.pos a))

namespace Facet

variable {d : Perch} {g : K4 → Geo.Mat K} {a : Coord K} {c : ℝ}
variable (s : d.Facet g a c)
include s

theorem field_det : ExactPrice 0 (d.field g a).det :=
  s.shape.det.symm ▸ s.screen.lower_det.neg

theorem field_price : Price (-5 * c) (d.field g a) :=
  ((s.unit_low.inv.pow 2).smul ((s.J.transposeZ.matMul s.g).matMul s.J)).mono (by push_cast; linarith)

theorem field_inv : Price (-15 * c) (d.field g a)⁻¹ :=
  (s.field_price.matrix_invZ s.field_det.low).mono (by norm_num; linarith)

theorem J_det : Low (6 * c) (d.J a).det := by
  intro h
  apply s.field_det.low
  rw [field, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact ((s.unit_low.inv.pow 2 |>.pow _).mul_high ((h.mul_price s.g.detZ).mul h)).mono
    (by norm_num; linarith)

theorem J_inv : Price (-9 * c) (d.J a)⁻¹ :=
  (s.J.matrix_invZ s.J_det).mono (by norm_num; linarith)

end Facet
end Perch

namespace View

/-- Price of boost and clipping safety. -/
structure Scale (v : View) (c A : ℝ) : Prop where
  fee : 0 < c
  gap : 10 * c ≤ A
  dilation : ExactPrice A v.beta
  tiny : High (5 * A) v.tiny

/-- Reading a boosted pose. -/
structure Seen (v : View) (g : K4 → Geo.Mat K) (z : K4) (c A : ℝ) : Prop extends v.Scale c A where
  facet : v.Facet g (v.warp z) c

variable {v : View} {c A : ℝ} {g : K4 → Geo.Mat K} {z : K4}

theorem jac_det (v) (z) : (jac v z).det = (v.J (v.warp z)).det * v.beta ^ 4 := by
  rw [jac, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
  change _ * (v.beta ^ 2 * v.beta * v.beta * 1) = _
  ring

namespace Scale

variable (s : v.Scale c A)
include s

theorem pos : 0 < A := by linarith only [s.fee, s.gap]

theorem beta_ne : v.beta ≠ 0 := s.dilation.low.ne_zero

theorem stretch : Price 0 v.stretch := by
  have b := s.dilation.price.mono s.pos.le
  intro i
  fin_cases i
  · exact (b.pow 2).mono (by simp)
  · exact b
  · exact b
  · exact Price.one

theorem diag : Price 0 (Matrix.diagonal v.stretch) := by
  intro i j
  by_cases e : i = j
  · subst j; rw [Matrix.diagonal_apply_eq]; exact s.stretch i
  · rw [Matrix.diagonal_apply_ne _ e]; exact .zero

end Scale

namespace Seen

variable (s : v.Seen g z c A)
include s

theorem size : Price (2 * A - 2 * c) v.size :=
  ((s.dilation.price.mul s.facet.unit).pow 2).mono (by push_cast; linarith)

theorem size_low : Low (2 * A + 2 * c) v.size :=
  ((s.dilation.low.mul s.facet.unit_low).pow 2).mono (by push_cast; linarith)

theorem clip_size : clipInv v.tiny v.size = v.size⁻¹ :=
  clipInv_of_le (s.tiny.abs_lt (s.size_low.mono (by linarith only [s.gap, s.pos]))).le

theorem jac : Price (-c) (v.jac z) :=
  (s.facet.J.matMul s.diag).mono (by simp)

theorem det : Low (4 * A + 6 * c) (v.jac z).det := by
  rw [jac_det]
  exact (s.facet.J_det.mul (s.dilation.low.pow 4)).mono (by push_cast; linarith)

theorem clip_lt : |v.tiny| < |(v.jac z).det| :=
  s.tiny.abs_lt (s.det.mono (by linarith only [s.gap, s.pos]))

theorem clip_jac : clipMat v.tiny (v.jac z) = (v.jac z)⁻¹ :=
  clipMat_of_le s.clip_lt.le

theorem inv_jac : Price (-5 * A) (v.jac z)⁻¹ :=
  (s.jac.matrix_invZ s.det).mono (by norm_num; linarith only [s.gap, s.pos])

theorem signed_abs : |v.signed z| = v.volume (v.warp z) := by
  simp only [signed, clipInv_of_le s.clip_lt.le, abs_mul, abs_abs, abs_inv,
    inv_mul_cancel₀ (abs_ne_zero.mpr s.det.ne_zero), one_mul,
    abs_of_pos s.facet.screen.volume_pos]

theorem signed_exact : ExactPrice 0 (v.signed z) := by
  have h := s.signed_abs.symm ▸ s.facet.screen.volume_exact
  exact ⟨price_abs_iff.mp h.price, low_abs_iff.mp h.low⟩

theorem clip_signed : clipInv v.tiny (v.signed z) = (v.signed z)⁻¹ :=
  clipInv_of_le (s.facet.screen.tiny.abs_lt s.signed_exact.low).le

omit s in
theorem metric_eq :
    v.metric g z = v.beta⁻¹ ^ 2 •
      (Matrix.diagonal v.stretch * v.field g (v.warp z) * Matrix.diagonal v.stretch) := by
  rw [metric, View.size, View.jac, mul_pow, mul_inv, ← inv_pow, ← inv_pow,
    mul_smul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Perch.field, mul_smul_comm, smul_mul_assoc]
  simp only [hit, mul_assoc]

omit s in
theorem metric_apply (i j) :
    v.metric g z i j = v.beta⁻¹ ^ 2 *
      (v.stretch i * v.field g (v.warp z) i j * v.stretch j) := by
  rw [metric_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem metric : Shape (v.metric g z) (v.lower (v.warp z)) where
  symm := by
    rw [metric_eq]
    refine Matrix.IsSymm.smul ?_ _
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      s.facet.shape.symm, Matrix.diagonal_transpose, ← mul_assoc]
  row i := by
    rw [metric_apply, s.facet.shape.row]
    split
    · subst i
      change _ * (1 * (-1) * v.beta ^ 2) = _
      field_simp [s.beta_ne]
    · ring
  block i j := by
    have e (k) : v.stretch (Wing.ys k) = v.beta := by fin_cases k <;> rfl
    rw [metric_apply, s.facet.shape.block, e, e]
    field_simp [s.beta_ne]

theorem metric_det : ExactPrice 0 (v.metric g z).det := by
  rw [s.metric.det]
  exact s.facet.screen.lower_det.neg

theorem metric_volume : v.volume (v.warp z) ^ 2 = -(v.metric g z).det := by
  rw [s.metric.det, neg_neg]
  exact s.facet.screen.volume_sq

theorem vol : v.signed z =
    v.size⁻¹ ^ 2 * (v.jac z).det * K.sqrt (-(g (v.hit z)).det) := by
  have e : v.volume (v.warp z) =
      v.size⁻¹ ^ 2 * |(v.jac z).det| * K.sqrt (-(g (v.hit z)).det) := by
    rw [← sq_eq_sq₀ s.facet.screen.volume_pos.le
      (mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (K.sqrt_nonneg _)),
      mul_pow, mul_pow, sq_abs, K.sq_sqrt (neg_nonneg.mpr s.facet.negative.le),
      s.metric_volume, View.metric, Matrix.det_smul, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
    ring
  simp only [signed, clipInv_of_le s.clip_lt.le, e]
  field_simp [s.det.ne_zero]
  rw [sq_abs]

/-- Boosted drift is lower order. -/
theorem error : Price (A - 5 * c) (v.metric g z - v.model (v.warp z)) := by
  have f : Shape (v.model (v.warp z)) _ := Shape.model s.facet.screen.symm
  have r (i) : Price (A - 5 * c) (v.metric g z 0 i - v.model (v.warp z) 0 i) := by
    by_cases h : i = 3
    · rw [h, s.metric.col, f.col, sub_self]
      exact .zero
    rw [show v.model (v.warp z) 0 i = 0 by fin_cases i <;> (first | rfl | exact (h rfl).elim),
      sub_zero, metric_apply, mul_assoc (v.stretch 0),
      ← mul_assoc, show v.stretch 0 = v.beta ^ 2 by rfl,
      inv_pow, inv_mul_cancel₀ (pow_ne_zero _ s.beta_ne), one_mul]
    have b : Price A (v.stretch i) := by
      fin_cases i
      · exact (s.dilation.price.pow 2).mono (by push_cast; linarith only [s.pos])
      · exact s.dilation.price
      · exact s.dilation.price
      · exact (h rfl).elim
    exact ((s.facet.field_price.entry _ _).mul b).mono (by linarith)
  intro i j
  rw [Matrix.sub_apply]
  obtain rfl | hi := eq_or_ne i 0
  · exact r _
  obtain rfl | hj := eq_or_ne j 0
  · rw [s.metric.symm.apply, f.symm.apply]
    exact r _
  rw [s.metric.minor f hi hj, sub_self]
  exact .zero

end Seen
end View

end

/-!
## Warp: The affine boost map

Widths, shifts and derivatives under the warp between a boosted
and an ordinary chart.
-/

section
namespace View

open ZoomCalc Geo DSL
open scoped Matrix

variable [Zoom] (v : View)

theorem warp_pair :
    v.warp = fun z => (fun i => (v.base.getD 0) i + v.stretch i.castSucc * z i.castSucc, z 3) :=
  funext fun z => Prod.ext (funext (v.warp_fst z)) rfl

theorem warp_snd (z) : (v.warp z).2 = z 3 := rfl

theorem warp_update (z t) :
    v.warp (Function.update z 3 t) = ((v.warp z).1, t) := by
  refine Prod.ext (funext fun i => ?_) (Function.update_self (β := fun _ => K) 3 t z)
  dsimp only
  rw [warp_fst, warp_fst, Function.update_of_ne (show i.castSucc ≠ 3 from Fin.castSucc_ne_last _)]

theorem warp_shift (z i) (t : K) :
    v.warp (z + t • Pi.single i (1 : K)) =
      v.warp z + t • v.stretch i • Wing.unit i := by
  refine Prod.ext (funext fun j => ?_) ?_
  · simp only [warp_fst, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst, Wing.unit, smul_eq_mul]
    split
    · subst i; rw [Pi.single_eq_same]; ring
    · rename_i h; rw [Pi.single_eq_of_ne h]; ring
  · simp only [warp_snd, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Wing.unit]
    split
    · subst i; rw [Pi.single_eq_same, show v.stretch 3 = 1 by rfl, one_smul]
    · rename_i h; rw [Pi.single_eq_of_ne h, smul_zero, smul_zero, smul_zero]

theorem warp_dif_eq {Y : Type} [Sub Y] [Prices Y] [SMul K Y]
    (f : Coord K → Y) (z i) :
    difZ (fun x => f (v.warp x)) z (Pi.single i 1) =
      difZ f (v.warp z) (v.stretch i • Wing.unit i) := by
  have h : HasDifZ (fun x => f (v.warp x)) z (Pi.single i 1) =
      HasDifZ f (v.warp z) (v.stretch i • Wing.unit i) := by
    ext
    simp only [HasDifZ, warp_shift]
  unfold difZ
  rw [h]

theorem warp_dif [ArcTheory] {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y]
    [Arcs Y] [Cart Y] {f : Coord K → Y} {z} (h : HolAt f (v.warp z)) (i) :
    difZ (fun x => f (v.warp x)) z (Pi.single i 1) =
      v.stretch i • difZ f (v.warp z) (Wing.unit i) := by
  rw [warp_dif_eq, h.difZ_dir_smul]

theorem warp_hol {U} : Hol v.warp U := by
  rw [warp_pair]
  exact Hol.pair (hol_pi_iff.mpr fun i => (Hol.const _).add ((Hol.const _).mul (Hol.id.apply _)))
    (Hol.id.apply _)

theorem warp_lifts : Lifts v.warp := by
  rw [warp_pair]
  exact LiftsOn.pair (.pi fun i => (LiftsOn.const _).add ((LiftsOn.const _).mul (LiftsOn.id.apply _)))
    (LiftsOn.id.apply _)

theorem warp_disc_of_components {w z y}
    (a : ∀ i : Fin 3, High w (v.stretch i.castSucc * (y i.castSucc - z i.castSucc)))
    (b : High w (y 3 - z 3)) :
    v.warp y ∈ disc w (v.warp z) := by
  refine mem_disc.mpr (high_prod_iff.mpr ⟨high_pi_iff.mpr fun i => ?_, b⟩)
  rw [Prod.fst_sub, Pi.sub_apply, warp_fst, warp_fst, add_sub_add_left_eq_sub, ← mul_sub]
  exact a i

theorem warp_disc (h : Price 0 v.stretch) (w z) :
    Set.MapsTo v.warp (disc w z) (disc w (v.warp z)) := by
  intro y hy
  have t := high_pi_iff.mp (mem_disc.mp hy)
  exact v.warp_disc_of_components
    (fun i => ((h i.castSucc).mul_high (t i.castSucc)).mono (by simp)) (t 3)

/-- Inverse when the dilation is nonzero. -/
def unwarp (x : Coord K) : K4 :=
  Fin.lastCases x.2 (fun i => (x.1 i - v.base.getD 0 i) / v.stretch i.castSucc)

theorem stretch_ne (h : v.beta ≠ 0) (i) : v.stretch i ≠ 0 := by
  fin_cases i
  · exact pow_ne_zero _ h
  · exact h
  · exact h
  · exact one_ne_zero

theorem warp_unwarp (h : v.beta ≠ 0) (x) : v.warp (v.unwarp x) = x := by
  refine Prod.ext (funext fun i => ?_) rfl
  rw [warp_fst, unwarp, Fin.lastCases_castSucc, mul_div_cancel₀ _ (v.stretch_ne h _),
    add_sub_cancel]

theorem unwarp_warp (h : v.beta ≠ 0) (z) : v.unwarp (v.warp z) = z := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rfl
  rw [unwarp, Fin.lastCases_castSucc, warp_fst, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (v.stretch_ne h _)]

theorem unwarp_hol {U} : Hol v.unwarp U := by
  refine hol_pi_iff.mpr fun i => Fin.lastCases ?_ (fun i => ?_) i
  · exact Hol.id.snd
  simp only [unwarp, Fin.lastCases_castSucc, div_eq_mul_inv]
  exact ((Hol.id.fst.apply _).sub (Hol.const _)).mul (Hol.const _)

end View
end

/-!
## Rack: Widths on ordinary charts and their boosted views
-/

section

open ZoomCalc Geo DSL
open scoped Matrix

variable [Zoom]

namespace Perch

/-- Useful pose domain even outside the tent. -/
def lit (d : Perch) : Set (Coord K) :=
  {a | Stave.Bright (d.wing.chart.light a)}

/-- Regular geometry on the bright region, with chart fee much smaller
than width. -/
structure Rack (d : Perch) (g : K4 → Geo.Mat K) (w c : ℝ) : Prop where
  wide : ∀ a ∈ d.lit, disc w a ⊆ d.lit
  facet : ∀ a ∈ d.lit, d.Facet g a c
  derivative (a) (i j) : d.J a i j = difZ d.pos a (Wing.unit j) i
  pos : UniformZ w d.pos
  frame : UniformZ w d.frame
  hinge : UniformZ w d.wing.hinge
  cart : ∀ a ∈ d.lit, Hol (g ∘ d.pos) (disc w a)
  lifts_cart : LiftsOn (g ∘ d.pos) d.lit
  evolution : ∀ a ∈ d.lit, difZ d.frame a (0, 1) =
    (-1 / 2 : K) • (d.upper a * difZ d.lower a (0, 1) * d.frame a)

end Perch

/-! ## Some lifting and regularity helpers -/

section
variable {X R : Type} [Reps X R] {n : Type} [Fintype n] [DecidableEq n]
variable {U : Set X} {M : X → Matrix n n K}

private theorem lifts_det (h : LiftsOn M U) : LiftsOn (fun x => (M x).det) U := by
  obtain ⟨f, h⟩ := h
  exact ⟨fun x => (f x).det, fun _ hx _ ha => (h hx ha).det⟩

private theorem lifts_inv (h : LiftsOn M U) (ne : ∀ x ∈ U, (M x).det ≠ 0) :
    LiftsOn (fun x => (M x)⁻¹) U := by
  obtain ⟨f, h⟩ := h
  exact ⟨fun x => (f x)⁻¹, fun _ hx _ ha => (h hx ha).inv_mat (ne _ hx)⟩

omit [Fintype n] [DecidableEq n] in
private theorem lifts_T (h : LiftsOn M U) : LiftsOn (fun x => (M x)ᵀ) U :=
  .matrix fun _ _ => h.entry ..

end

theorem regular_dif [TransferTheory] [FilterTheory] [ArcTheory]
    {R S : Type} [AddCommGroup R] [Module ℝ R] [AddCommGroup S] [Module ℝ S]
    {X Y : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X R] [RepsCart X R]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y] [Reps Y S] [RepsCart Y S]
    {w : ℝ} {f : X → Y} (h : UniformZ w f) (v : X) :
    UniformZ w (fun x => difZ f x v) where
  lifts :=
    (h.lifts.difZ_local (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)).comp
      (f := fun x => (x, v)) (.pair .id (.const _)) (fun _ _ => ⟨trivial, trivial⟩)
  hol x := (h.hol x).hol_difZ_const (.disc ..) _

namespace Perch.Rack

variable {g : K4 → Geo.Mat K} {d : Perch} {w c : ℝ}
variable (h : d.Rack g w c)
include h

theorem upper : UniformZ w d.upper :=
  h.frame.matMul (.matrix fun _ _ => h.frame.entry _ _)

theorem lower_lifts : LiftsOn d.lower d.lit :=
  (lifts_inv (h.upper.lifts.mono (Set.subset_univ _))
    (fun _ ha => (h.facet _ ha).screen.det.ne_zero)).congr
    (fun _ ha => (h.facet _ ha).screen.lower_inv.symm)

theorem quarter_lifts : LiftsOn d.quarter d.lit :=
  (lifts_det h.lower_lifts).sqrt.sqrt

theorem clipped_lifts : LiftsOn (fun a => clipInv d.tiny (d.quarter a)) d.lit :=
  (h.quarter_lifts.inv (fun _ ha => (h.facet _ ha).screen.quarter.low.ne_zero)).congr
    (fun _ ha => (h.facet _ ha).screen.clip.symm)

theorem volume_lifts : LiftsOn d.volume d.lit :=
  h.quarter_lifts.pow _

theorem clear {X : Type} [Arcs X] {f : X → Coord K} {U : Set X} (hf : Hol f U)
    {a} (ha : a ∈ d.lit) (q : Set.MapsTo f U (disc w a)) :
    d.Clear f U :=
  ⟨(h.frame.hol _).comp hf q, fun _ hx => (h.facet _ (h.wide _ ha (q hx))).screen⟩

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem J : UniformZ w d.J := by
  apply UniformZ.matrix
  intro i j
  simp only [h.derivative]
  exact (regular_dif h.pos _).apply i

/-- Sharpening the disc marginally preserves determinant price. -/
theorem det_constant {a} (ha : a ∈ d.lit) :
    ∃ p, ∀ b ∈ disc (w + 10*c) a, ExactPrice p (d.J b).det := by
  obtain ⟨p, hp⟩ := between (h.facet _ ha).J.detZ (h.facet _ ha).J_det
  refine ⟨p, fun b hb => ?_⟩
  have e : b ∈ disc w a :=
    (mem_disc.mp hb).mono (by linarith only [(h.facet _ ha).fee])
  have q := (h.J.det.hol a).high_sub_disc
    (fun _ hx => (h.facet _ (h.wide _ ha hx)).J.detZ) e mem_disc_self (mem_disc.mp hb)
  rw [← add_sub_cancel (d.J a).det (d.J b).det]
  exact hp.add (q.mono (by
    norm_num
    linarith only [hp.low_iff.mp (h.facet _ ha).J_det]))

theorem dual_lifts : LiftsOn (fun a => (d.J a)⁻¹ᵀ) d.lit :=
  lifts_T (lifts_inv (h.J.lifts.mono (Set.subset_univ _))
    (fun _ ha => (h.facet _ ha).J_det.ne_zero))

end Perch.Rack

namespace View

/-- View of a regular pose. -/
structure SetUp (v : View) (g : K4 → Geo.Mat K) (w c A : ℝ) : Prop extends v.Scale c A where
  rack : v.Rack g w c

abbrev dome (v : View) : Set K4 := v.warp ⁻¹' v.lit

namespace SetUp

variable {g : K4 → Geo.Mat K} {v : View} {w c A : ℝ}
variable (h : v.SetUp g w c A)
include h

theorem see {z} (hz : z ∈ v.dome) : v.Seen g z c A :=
  ⟨h.toScale, h.rack.facet _ hz⟩

theorem wide {z} (hz : z ∈ v.dome) : disc w z ⊆ v.dome :=
  fun _ hx => h.rack.wide _ hz (v.warp_disc h.stretch _ _ hx)

/-- Chart derivatives in a boosted pose. -/
theorem derivative [ArcTheory] (z i j) :
    v.jac z i j = EE.Spot.dv v.hit z j i := by
  rw [View.jac, Matrix.mul_diagonal, h.rack.derivative]
  have t := h.rack.pos.holAt (v.warp z)
  change _ = difZ (fun x => v.pos (v.warp x) i) z (Pi.single j 1)
  rw [v.warp_dif (t.apply i), smul_eq_mul, t.difZ_apply, mul_comm]

theorem hit : UniformZ w v.hit :=
  h.rack.pos.comp ⟨v.warp_lifts, fun _ => v.warp_hol⟩ (v.warp_disc h.stretch w)

theorem switch : UniformZ w v.switch :=
  h.rack.hinge.comp ⟨v.warp_lifts, fun _ => v.warp_hol⟩ (v.warp_disc h.stretch w)

omit h in
theorem lifts {X R : Type} [Reps X R] {f : Coord K → X} (b : LiftsOn f v.lit) :
    LiftsOn (fun z => f (v.warp z)) v.dome :=
  b.comp (v.warp_lifts.mono (Set.subset_univ _)) (fun _ hz => hz)

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem jac : UniformZ w v.jac :=
  (h.rack.J.comp ⟨v.warp_lifts, fun _ => v.warp_hol⟩ (v.warp_disc h.stretch w)).matMul (.const _)

theorem jac_inv_lifts : LiftsOn (fun z => (v.jac z)⁻¹) v.dome :=
  lifts_inv (h.jac.lifts.mono (Set.subset_univ _)) (fun _ hz => (h.see hz).det.ne_zero)

theorem metric_lifts : LiftsOn (v.metric g) v.dome := by
  have j := h.jac.lifts.mono (Set.subset_univ v.dome)
  exact (LiftsOn.const _).smul (((lifts_T j).matMul (lifts h.rack.lifts_cart)).matMul j)

theorem metric_inv_lifts : LiftsOn (fun z => (v.metric g z)⁻¹) v.dome :=
  lifts_inv h.metric_lifts (fun _ hz => (h.see hz).metric_det.low.ne_zero)

theorem signed_lifts : LiftsOn v.signed v.dome := by
  have d := h.jac.det.lifts.mono (Set.subset_univ v.dome)
  refine (((d.inv (fun _ hz => (h.see hz).det.ne_zero)).congr ?_).mul d.abs).mul
    (lifts h.rack.volume_lifts)
  exact fun _ hz => (clipInv_of_le (h.see hz).clip_lt.le).symm

end SetUp

/-- Studying any boosted patch that fits in the useful width. -/
structure Patch (v : View) (g : K4 → Geo.Mat K) (w c A : ℝ) (z : K4) (U : Set K4) : Prop extends
    v.SetUp g w c A where
  center : z ∈ v.dome
  maps : Set.MapsTo v.warp U (disc (w + 10*c) (v.warp z))

variable {g : K4 → Geo.Mat K} {v : View} {w c A : ℝ} {z : K4} {U : Set K4}

theorem SetUp.disc_patch (h : v.SetUp g w c A) (hz : z ∈ v.dome)
    {r} (hr : w + 10*c ≤ r) :
    v.Patch g w c A z (disc r z) :=
  ⟨h, hz, fun _ hy => v.warp_disc h.stretch _ _ ((mem_disc.mp hy).mono hr)⟩

namespace Patch

variable (p : v.Patch g w c A z U)
include p

theorem maps' : Set.MapsTo v.warp U (disc w (v.warp z)) :=
  fun _ hx => (mem_disc.mp (p.maps hx)).mono (by linarith only [p.fee])

theorem subset : U ⊆ v.dome := fun _ hx => p.rack.wide _ p.center (p.maps' hx)

theorem clear : v.Clear v.warp U :=
  p.rack.clear v.warp_hol p.center p.maps'

theorem hit_width : Hol v.hit U :=
  (p.rack.pos.hol _).comp v.warp_hol p.maps'

theorem switch_width : Hol v.switch U :=
  (p.rack.hinge.hol _).comp v.warp_hol p.maps'

variable [TransferTheory] [FilterTheory] [ArcTheory]

theorem jac_width : Hol v.jac U :=
  ((p.rack.J.hol _).comp v.warp_hol p.maps').matMulZ (.const _)

theorem det_constant : ∃ r, ∀ x ∈ U, ExactPrice r (v.jac x).det := by
  obtain ⟨r, hr⟩ := p.rack.det_constant p.center
  simp only [jac_det]
  exact ⟨_, fun _ hx => (hr _ (p.maps hx)).mul (p.dilation.pow 4)⟩

theorem jac_inv_width : Hol (fun z => (v.jac z)⁻¹) U :=
  p.det_constant.elim fun _ e => p.jac_width.matrix_invZ e

theorem metric : Hol (v.metric g) U :=
  (Hol.const _).smul ((p.jac_width.transposeZ.matMulZ
    ((p.rack.cart _ p.center).comp v.warp_hol p.maps')).matMulZ p.jac_width)

theorem metric_inv : Hol (fun z => (v.metric g z)⁻¹) U :=
  p.metric.matrix_invZ (fun _ hx => (p.see (p.subset hx)).metric_det)

theorem signed [ElemTheory] : Hol v.signed U := by
  obtain ⟨r, e⟩ := p.det_constant
  have d := p.jac_width.detZ
  have b : Hol (fun z => |(v.jac z).det|) U :=
    (Perch.width_root (d.pow 2) (fun _ hx => (e _ hx).pow 2)).congr
      (fun _ _ => K.sqrt_sq_eq_abs _)
  refine (((d.inv e).congr ?_).mul b).mul p.clear.volume
  exact fun _ hx => (clipInv_of_le (p.see (p.subset hx)).clip_lt.le).symm

end Patch
end View
end

/-!
## Line: Evolution along a ruling

Connecting the pose and the one-variable Rosen profile calculation.
-/

section

open ZoomCalc Geo DSL SW.Rosen ZoomCalc.KC

variable [Zoom]

namespace Perch

/-- Data along a line with fixed launch. -/
def profile (d : Perch) (l : Launch K) : Profile where
  Γ t := cmat (d.lower (l, t))
  G t := cmat (d.upper (l, t))
  pol t := cmat (d.frame (l, t))
  amp t := ofK (clipInv d.tiny (d.quarter (l, t)))

variable {d : Perch} {g : K4 → Geo.Mat K} {l : Launch K} {t : K} {w c : ℝ}

theorem Screen.good (h : d.Screen (l, t)) : (d.profile l).Good t where
  symm := h.symm_c
  inv := h.inverse_c
  ortho := h.ortho_c
  amp_ne := by
    simp only [profile, h.clip, ofK_inv]
    exact inv_ne_zero h.quarter.ofK.ne_zero

theorem Screen.norm (h : d.Screen (l, t)) :
    (d.profile l).amp t ^ 4 * ((d.profile l).Γ t).det = 1 := by
  simp only [profile, h.clip]
  rw [← c_det, ← ofK_pow, ← ofK_mul, inv_pow, ← h.volume_sq, volume, ← pow_mul,
    inv_mul_cancel₀ (pow_ne_zero _ h.quarter.low.ne_zero), ofK_one]

theorem Rack.profile_at [ArcTheory] [ElemTheory] (h : d.Rack g w c) (a : (l, t) ∈ d.lit) :
    (d.profile l).At t := by
  have s := h.clear Hol.id a (Set.mapsTo_id _)
  have m : HasDifZ (fun t => (l, t)) t 1 (0, 1) := (HasDifZ.const l).pair .id
  have b : HolAt d.lower (l, t) := ⟨w, s.lower⟩
  have r := (m.comp b).cmat
  apply Profile.At.of_norm
  · filter_upwards [disc_mem_nhdsZ w] with y hy
    exact (h.facet _ (h.wide _ a (by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩))).screen.good
  · filter_upwards [disc_mem_nhdsZ w] with y hy
    exact (h.facet _ (h.wide _ a (by rw [disc_prod]; exact ⟨mem_disc_self, hy⟩))).screen.norm
  · exact r.congr_value r.difZ.symm
  · have i := (m.comp (h.upper.holAt _)).cmat
    exact i.congr_value i.difZ.symm
  · have z : HolAt (fun a => clipInv d.tiny (d.quarter a)) (l, t) := ⟨w, s.clipped⟩
    have i := (m.comp z).linear (Algebra.linearMap K KC)
    exact i.congr_value i.difZ.symm
  · refine (m.comp (h.frame.holAt _)).cmat.congr_value ?_
    simp only [profile, r.difZ, h.evolution _ a]
    rw [← c_evolve]
    congr 1
    simp [evolve, EE.half, neg_div]

end Perch

namespace View

/-- Ruling derivative can be computed in one variable. Useful also when
reading a derivative through the profile. -/
theorem ruling (v : View) {Y : Type} [Prices Y] [Sub Y] [SMul K Y]
    (f : Coord K → Y) (z) :
    difZ (fun x => f (v.warp x)) z (Pi.single 3 1) =
      difZ (fun t => f ((v.warp z).1, t)) (z 3) 1 := by
  have e : HasDifZ f (v.warp z) (0, 1) =
      HasDifZ (fun t => f ((v.warp z).1, t)) (z 3) 1 := by
    ext
    simp only [HasDifZ]
    simp only [show ∀ t : K, v.warp z + t • ((0, 1) : Coord K) =
      ((v.warp z).1, z 3 + t • (1 : K)) from
      fun t => Prod.ext (by simp) rfl]
    rfl
  rw [warp_dif_eq, show v.stretch 3 = 1 by rfl, one_smul,
    show Wing.unit 3 = (0, 1) from Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl]
  unfold difZ
  rw [e]
  rfl

theorem SetUp.profile_at [ArcTheory] [ElemTheory] {v : View} {g w c A}
    (h : v.SetUp g w c A) {z} (hz : z ∈ v.dome) :
    (v.profile (v.warp z).1).At (z 3) :=
  h.rack.profile_at hz

end View
end

/-!
## Scroll: Reading the ordinary pose from an untiled wing

* A snapshot at precision `w`, with expense `c` for raw positions and
  the Cartesian metric. Aperture and deck properties.
* Regularity of resulting pose. Calibration requires the native
  phase coordinate in these units, already the first launch coordinate.
-/

namespace Perch

open ZoomCalc Geo DSL Stave
open scoped Matrix

variable [Zoom]

/-- Aperture/continuity ingredients. -/
structure Scroll (d : Perch) (w c : ℝ) : Prop where
  chart : d.wing.chart.Rich w c
  shine : UniformZ w d.wing.shine
  canvas : UniformZ w d.wing.canvas
  margin (l) : d.wing.shine l ∈ Set.Icc 0 1
  scale (a) : d.wing.canvas a ∈ Set.Icc 0 1
  light {a} : 0 < d.wing.canvas a → d.wing.chart.light a = 1
  hinge (a) : d.wing.hinge a ∈ Set.Icc 0 1
  mono {l} : 0 < d.wing.shine l → Monotone (fun s => d.wing.hinge (l, s))
  deck {a b} : a ∈ d.lit → d.wing.chart.Same a b →
    d.wing.shine a.1 = d.wing.shine b.1 ∧
    d.wing.canvas a = d.wing.canvas b ∧ d.frame a = d.frame b

namespace Scroll

variable {d : Perch} {w c : ℝ} {a b : Coord K}

private theorem price {x : K} (h : x ∈ Set.Icc 0 1) : Price 0 x :=
  Price.one.of_abs_le (by rw [abs_of_nonneg h.1, abs_one]; exact h.2)

private theorem grows {x y : K} {r : ℝ} (h : ∀ t : ℝ, t < r → K.real t ≤ x)
    (g : High 0 (y - x)) : ∀ t : ℝ, t < r → K.real t ≤ y := by
  intro t ht
  obtain ⟨u, htu, hu⟩ := exists_between ht
  have b : Bright (x - K.real t) :=
    ⟨u - t, sub_pos.mpr htu, by rw [map_sub]; gcongr; exact h _ hu⟩
  linarith only [b.gt_high g.neg]

variable (h : d.Scroll w c)
include h

theorem attaches (qa : Attached d.wing a) : a ∈ d.lit := by
  have f := K.real_strictMono (show (0 : ℝ) < 0.5 by norm_num)
  rw [map_zero] at f
  change Bright _
  rw [h.light (f.trans_le (qa.2 0.5 (by norm_num)))]
  exact bright_one

theorem hinge_price (a) : Price 0 (d.wing.hinge a) :=
  price (h.hinge a)

theorem root (qa : a ∈ d.lit) : Bright (d.wing.chart.pad (d.pos a)) := by
  have t : Bright _ := qa
  rwa [h.chart.pad_at t.pos]

theorem same_lit (qa : a ∈ d.lit) (e : d.wing.chart.Same a b) : b ∈ d.lit := by
  change Bright _
  rw [← h.chart.pad_at e.right, ← e.pos]
  exact h.root qa

theorem same_attached (qa : Attached d.wing a) (e : d.wing.chart.Same a b) :
    Attached d.wing b := by
  obtain ⟨s, t, _⟩ := h.deck (h.attaches qa) e
  rw [Attached, ← s, ← t]
  exact qa

theorem exists_branch {x} (p : Bright (d.wing.chart.pad x)) :
    ∃ j, Bright (d.wing.chart.share j x) := by
  by_contra! g
  have hj (j) : d.wing.chart.share j x ≤ 1 / 1000 :=
    le_of_not_ge fun h => g j (Bright.milli h)
  have l := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
  rw [h.chart.sum_share p.pos] at l
  norm_num [Branch] at l

theorem branch (qa : a ∈ d.lit) {j}
    (p : 0 < d.wing.chart.share j (d.pos a)) :
    d.wing.chart.Same a (d.wing.chart.back j (d.pos a)) := by
  have q : Bright _ := qa
  have r := (h.root qa).pos
  exact ⟨q.pos, (h.chart.light_back r p).symm ▸ r, (h.chart.pos_back r p).symm⟩

variable [ArcTheory]

theorem wide (qa : a ∈ d.lit) : disc w a ⊆ d.lit :=
  fun _ hb => Bright.congr qa ((h.chart.light_reg.high_sub
    (fun _ => price (h.chart.light _)) (mem_disc.mp hb)).mono (by simp))

theorem pad {x y} (p : Bright (d.wing.chart.pad x)) (hy : y ∈ disc w x) :
    Bright (d.wing.chart.pad y) :=
  p.congr ((h.chart.pad_reg.high_sub
    (fun _ => price (h.chart.pad _)) (mem_disc.mp hy)).mono (by simp))

theorem share {x y j} (p : Bright (d.wing.chart.share j x)) (hy : y ∈ disc w x) :
    Bright (d.wing.chart.share j y) :=
  p.congr (((h.chart.share_reg _).high_sub
    (fun _ => price (h.chart.share _ _)) (mem_disc.mp hy)).mono (by simp))

theorem stable (qa : Attached d.wing a) (hb : b ∈ disc w a) : Attached d.wing b :=
  let k := mem_disc.mp hb
  ⟨grows qa.1 ((h.shine.high_sub (fun _ => price (h.margin _))
    (high_prod_iff.mp k).1).mono (by simp)),
   grows qa.2 ((h.canvas.high_sub (fun _ => price (h.scale _)) k).mono (by simp))⟩

theorem maps {r r'} (qa : a ∈ d.lit) (wr : w ≤ r) (hr : c + r' ≤ r) :
    Set.MapsTo d.pos (disc r a) (disc r' (d.pos a)) := by
  intro b hb
  have k := mem_disc.mp hb
  have e := (h.chart.pos.hol a).high_sub_of_difZ
    (fun _ hx _ hv => h.chart.dif_pos (Bright.pos (h.wide qa hx)) hv)
    (k.mono wr) mem_disc_self k
  exact e.mono (by linarith only [hr])

theorem maps_back {r r' j x} (p : Bright (d.wing.chart.pad x))
    (s : Bright (d.wing.chart.share j x)) (wr : w ≤ r) (hr : c + r' ≤ r) :
    Set.MapsTo (d.wing.chart.back j) (disc r x) (disc r' (d.wing.chart.back j x)) := by
  intro y hy
  have k := mem_disc.mp hy
  exact (((h.chart.back j).hol x).high_sub_of_difZ
    (fun _ hz _ hv => h.chart.dif_back (h.pad p hz).pos (h.share s hz).pos hv)
    (k.mono wr) mem_disc_self k).mono (by linarith only [hr])

theorem near {r y} (qa : Attached d.wing a) (hy : y ∈ disc r (d.pos a))
    (wr : w ≤ r) (hr : c + w ≤ r) :
    ∃ b, Attached d.wing b ∧ d.pos b = y := by
  have l := h.attaches qa
  have p := h.root l
  obtain ⟨j, s⟩ := h.exists_branch p
  have g : y ∈ disc w (d.pos a) := (mem_disc.mp hy).mono wr
  exact ⟨_, h.stable (h.same_attached qa (h.branch l s.pos)) (h.maps_back p s wr hr hy),
    h.chart.pos_back (h.pad p g).pos (h.share s g).pos⟩

end Scroll

/-- Nominal metric in perch length units. -/
def nominal (d : Perch) (g : K4 → Geo.Mat K) (x : K4) :=
  d.unit⁻¹ ^ 2 • g x

/-- Ingredients for regular geometry, with a gear witnessing the aperture
and calibration conditions. -/
structure Raw (d : Perch) (g : K4 → Geo.Mat K) (r : Gear) (c : ℝ) : Prop where
  fee : 0 < c
  width : 2 * c ≤ r.b
  single : r.tiled = false
  unit : Price (-c) d.unit
  unit_low : Low c d.unit
  chart : d.wing.chart.Rich r.b c
  legal : d.wing.Legal r (d.nominal g)
  quality : Wing.Quality r (fun _ : Unit → K => d.wing)
  derivative (a) (i j) : d.J a i j = difZ d.pos a (Wing.unit j) i
  optical (z l) : d.wing.u z l = l 0

/-- Additional tests through the bright region for the cartesian metric. -/
structure Local (d : Perch) (g : K4 → Geo.Mat K) (c : ℝ) : Prop where
  lifts : LiftsOn g (d.pos '' d.lit)
  hol : ∀ a ∈ d.lit, Hol g (disc c (d.pos a))
  symm : ∀ a ∈ d.lit, (g (d.pos a)).IsSymm
  negative : ∀ a ∈ d.lit, (g (d.pos a)).det < 0
  price : ∀ a ∈ d.lit, Price (-c) (g (d.pos a))
  screen : ∀ a ∈ d.lit, d.Screen a

namespace Raw

variable {d : Perch} {g : K4 → Geo.Mat K} {r : Gear} {c : ℝ}
variable (p : d.Raw g r c)
include p

theorem scroll : d.Scroll r.b c where
  chart := p.chart
  shine := p.quality.shine.fix_fst 0
  canvas := p.quality.canvas.fix_fst 0
  margin := p.legal.aperture.shine
  scale := p.legal.aperture.canvas
  light := p.legal.aperture.light
  hinge := p.legal.aperture.hinge
  mono := p.legal.aperture.mono
  deck ha e :=
    let t := p.legal.deck ha e
    ⟨t.shine, t.canvas, t.pol _⟩

theorem frame : UniformZ r.b d.frame where
  lifts := p.quality.pol.lifts.comp (f := fun a => (0, 0, a))
    (.pair (.const _) (.pair (.const _) .id)) (fun _ _ => trivial)
  hol a := (p.quality.pol.hol 0 (0, a)).comp
    ((Hol.const 0).pair ((Hol.const 0).pair Hol.id)) (fun _ hx =>
      ⟨mem_disc_self, by rw [disc_prod]; exact ⟨mem_disc_self, hx⟩⟩)

private theorem hit (z a) : d.wing.hit z a = d.pos a := by
  simp only [Wing.hit, Wing.enter, (p.legal.plain p.single).skew,
    Pi.zero_apply, add_zero, pos]

private theorem jac (a) : d.wing.jac 0 a = d.J a := by
  ext i j
  rw [Wing.jac, Matrix.of_apply, p.derivative]
  refine congrFun ?_ i
  apply difZ_congr_line
  exact Filter.Eventually.of_forall (fun _ => p.hit _ _)

private theorem adapt (a) : d.wing.adapt 0 a = 1 := by
  ext i j
  rw [Wing.adapt, Matrix.of_apply, Matrix.one_apply]
  split
  · subst i
    simp only [Wing.opt, p.optical]
    exact (((HasDifZ.id (x := ((0 : K), a)) (v := d.wing.direction a j)).snd.fst.apply 0).difZ)
  · rfl

private theorem metric (a) : d.wing.metric (d.nominal g) 0 0 a = d.field g a := by
  simp only [Wing.metric, Wing.frame, p.jac, p.adapt, p.hit]
  rw [clipMat_of_le (by simp), inv_one, mul_one, nominal,
    mul_smul_comm, smul_mul_assoc, field]

private theorem pose {a} (ha : a ∈ d.lit) : d.wing.Pose r (d.nominal g) 0 a :=
  p.legal.pose (by simp [Gear.portal, p.single]) ha

variable (s : d.Local g c)
include s

private theorem screen {a} (ha : a ∈ d.lit) :
    d.wing.screen (d.nominal g) 0 0 a = d.lower a := by
  rw [(s.screen _ ha).lower_inv]
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [upper, mul_assoc, mul_eq_one_comm]
  exact (p.pose ha).orthonormal

theorem facet {a} (ha : a ∈ d.lit) : d.Facet g a c where
  fee := p.fee
  screen := s.screen _ ha
  shape := {
    symm := (by
      rw [field, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, s.symm _ ha, mul_assoc])
    row i := (by rw [← p.metric]; exact (p.pose ha).rosen i)
    block i j := (by rw [← p.metric, ← p.screen s ha]; rfl)
  }
  negative := s.negative _ ha
  unit := p.unit
  unit_low := p.unit_low
  J := by
    intro i j
    rw [p.derivative]
    refine p.chart.dif_pos (Bright.pos ha) ?_ i
    refine ⟨fun l => ?_, ?_⟩ <;> simp only [Wing.unit] <;> split <;> (first | exact .one | exact .zero)
  g := s.price _ ha

theorem rack [ArcTheory] : d.Rack g r.b c where
  wide _ := p.scroll.wide
  facet _ := p.facet s
  derivative := p.derivative
  pos := p.chart.pos
  frame := p.frame
  hinge := p.quality.hinge.fix_fst 0
  cart _ ha := (s.hol _ ha).comp (p.chart.pos.hol _)
    (p.scroll.maps ha le_rfl (by linarith only [p.width]))
  lifts_cart := s.lifts.comp (p.chart.pos.lifts.mono (Set.subset_univ _))
    (fun a ha => ⟨a, ha, rfl⟩)
  evolution a ha := by
    have e := (p.pose ha).dif_pol
    dsimp only at e
    rw [p.screen s ha, Matrix.inv_eq_right_inv (s.screen a ha).inverse,
      difZ_congr (f := d.wing.screen _ _ _) (g := d.lower) ?_] at e
    · exact e
    filter_upwards [disc_mem_nhdsZ r.b] with _ hb
    exact p.screen s (p.scroll.wide ha hb)

end Raw
end Perch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
