module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.StressBooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tree.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Jump

/-!
# Comparison at a booth

A boosted null frame and coordinates for a transaction. We normalize
D-leg kinematics in those coordinates. Individual boosts are slightly
expensive, but returning slice fields to the pocket incurs no loss.

In the normalized frame the tree recursion is well-conditioned
uniformly in arity; here we record its price, equations and agreement
with the seed.

We focus the charge recursion to one transaction, then compare hard
channels in the boosted frame. At each proper subset the many-charge
vertex sum there, in the appropriate normalization, has a principal
part. Thin channels are solved with a uniform price and precision.
At coatoms we identify the pair-return source including its shift.

In particular there is no accumulation of size or precision losses
proportional to the number of legs. The small losses for frame changes
occur on new errors, *not* on the inductive error: the latter only goes
through a uniformly regular comparison in the boosted frame, where
both the momenta and slice inversion are well-controlled.

Provider: `BoothTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Booth

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc
open RoadRates Finset Bare
open scoped Matrix

section

variable {R : Type} [Field R] [CharZero R]

abbrev lamp : Tree.M R := SW.Rosen.metric 1
abbrev axis : Tree.V R := Pi.single 0 1

theorem lamp_mul [SW.Theory] : (lamp : Tree.M R) * lamp = 1 :=
  (SW.Theory.setup_rosen Matrix.isSymm_one (one_mul _) (one_mul (1 : R)) 0).inv

theorem lamp_metric [SW.Theory] : EE.IsMetric (lamp : Tree.M R) :=
  ⟨(SW.Theory.setup_rosen Matrix.isSymm_one (one_mul _) (one_mul (1 : R)) 0).g_symm,
   Matrix.isUnit_det_of_left_inverse lamp_mul⟩

theorem lamp_inv [SW.Theory] : (lamp : Tree.M R)⁻¹ = lamp :=
  Matrix.inv_eq_right_inv lamp_mul

omit [CharZero R] in
theorem axis_dot (p : Tree.V R) : p ⬝ᵥ axis = p 0 := by
  rw [axis, dotProduct_single, mul_one]

omit [CharZero R] in
theorem axis_pull {v v' : Tree.V R} {x : Tree.M R} (hx : SW.Slice v x)
    {J : Tree.M R} {a : R} (hv : J *ᵥ v' = a • v) : SW.Slice v' (Jᵀ * x * J) := by
  constructor
  · show _ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hx.1.eq, mul_assoc]
  rw [← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul, hx.2, smul_zero, Matrix.mulVec_zero]

omit [CharZero R] in
theorem slice_smul {v : Tree.V R} {x : Tree.M R} (hx : SW.Slice v x) (a : R) :
    SW.Slice (a • v) x :=
  ⟨hx.1, by rw [Matrix.mulVec_smul, hx.2, smul_zero]⟩

omit [CharZero R] in
theorem lamp_sq (p : Tree.V R) :
    SW.sq lamp p = p 1 ^ 2 + p 2 ^ 2 - 2 * p 0 * p 3 := by
  simp [SW.sq, lamp, SW.Rosen.metric, SW.Rosen.vec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]
  ring

theorem mom_of_sq [SW.Theory] (p : Tree.V R) (h : SW.sq lamp p = 0) {a v : R}
    (ha : a ≠ 0) (x : p 0 = a) (y : p 1 = a * v) (z : p 2 = 0) :
    p = SW.Rosen.mom 1 ![v, 0] a := by
  let q := SW.Rosen.mom 1 ![v, 0] a
  have hq : SW.sq lamp q = 0 := SW.Theory.sq_rosen ..
  have x' : q 0 = a := mul_one _
  have y' : q 1 = a * v := rfl
  have z' : q 2 = 0 := mul_zero _
  rw [lamp_sq, x, y, z] at h
  rw [lamp_sq, x', y', z'] at hq
  have u : p 3 = q 3 :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero ha)
      ((sub_eq_zero.mp h).symm.trans (sub_eq_zero.mp hq))
  ext i
  fin_cases i
  exact x.trans x'.symm
  exact y.trans y'.symm
  exact z.trans z'.symm
  exact u

theorem beam [SW.Theory] {a : R} (ha : a ≠ 0)
    (v : SW.Rosen.Vec2 R) (t : Fin 2 → R) :
    let x := SW.writeTT (Gen.pol 1 1 v) t
    SW.Slice axis x ∧ EE.symbol lamp lamp⁻¹ (SW.Rosen.mom 1 v a) x = 0 := by
  have b := SW.Theory.setup_rosen Matrix.isSymm_one (one_mul _) (inv_mul_cancel₀ ha) v
  have c := SW.Theory.sq_rosen 1 v a
  have d := SW.Theory.coframe_rosen Matrix.isSymm_one (one_mul _) (pol := 1)
    (by simp) (inv_mul_cancel₀ ha) v
  have hx := (SW.Theory.frame_pols b c d).tt_writeTT t
  have he : axis = a • SW.Rosen.gauge a⁻¹ := by
    ext i
    fin_cases i <;> simp [axis, SW.Rosen.gauge, SW.Rosen.vec, ha]
  rw [he, lamp_inv]
  exact ⟨slice_smul hx.1 _, (SW.Theory.symbol_eq_zero b c hx.1).mpr hx⟩

end

/-! ## Seed comparison

`Glint` is used both at precision κ ω for comparisons and
precision zero for price itself.
-/

section
variable [Zoom]

def starMap : ℝ →+* KC := (algebraMap K KC).comp K.real

structure Glint (e a : ℝ) (x : KC) : Prop where
  price : Price 0 x
  err : Price e (x - starMap a)

namespace Glint
variable {a b e : ℝ} {x y : KC}

theorem seed (a : ℝ) : Glint e a (starMap a) :=
  ⟨(Price.real a).ofK, by rw [sub_self]; exact Price.zero⟩

theorem of_err (he : 0 ≤ e) (h : Price e (x - starMap a)) : Glint e a x :=
  ⟨by simpa using (h.mono he).add (seed (e := e) a).price, h⟩

theorem free (a : ℝ) (h : Price 0 x) : Glint 0 a x := ⟨h, h.sub (Price.real a).ofK⟩

theorem exact (h : Glint e a x) (he : 0 < e) (ha : a ≠ 0) : ExactPrice 0 x := by
  have ha' : ExactPrice 0 (starMap a) := (ExactPrice.real ha).ofK
  simpa using ha'.add (h.err.high he)

theorem zero : Glint e 0 0 := by simpa using seed (e := e) 0
theorem one : Glint e 1 1 := by simpa using seed (e := e) 1
theorem half : Glint e EE.half EE.half := by
  simpa [Pit.half_eq, map_ofNat] using seed (e := e) EE.half

theorem mono (h : Glint e a x) {d} (hd : d ≤ e) : Glint d a x := ⟨h.price, h.err.mono hd⟩

theorem add (h : Glint e a x) (k : Glint e b y) : Glint e (a + b) (x + y) :=
  ⟨h.price.add k.price, by rw [map_add, add_sub_add_comm]; exact h.err.add k.err⟩

theorem neg (h : Glint e a x) : Glint e (-a) (-x) :=
  ⟨h.price.neg, by rw [map_neg, ← neg_sub']; exact h.err.neg⟩

theorem sub (h : Glint e a x) (k : Glint e b y) : Glint e (a - b) (x - y) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Glint e a x) (k : Glint e b y) : Glint e (a * b) (x * y) := by
  constructor
  · simpa using h.price.mul k.price
  have hc : Price 0 (starMap b) := (Price.real b).ofK
  rw [map_mul, show x * y - starMap a * starMap b = x * (y - starMap b) + (x - starMap a) * starMap b from by ring]
  exact Price.add (by simpa using h.price.mul k.err) (by simpa using h.err.mul hc)

theorem inv (h : Glint e a x) (he : 0 < e) (ha : a ≠ 0) : Glint e a⁻¹ x⁻¹ := by
  have hx := h.exact he ha
  have hb : ExactPrice 0 (starMap a) := (ExactPrice.real ha).ofK
  apply of_err he.le
  rw [map_inv₀, inv_sub_inv' hx.ne_zero hb.ne_zero, ← neg_sub x]
  simpa using (hx.inv.price.mul h.err.neg).mul hb.inv.price

theorem sum {ι : Type} {s : Finset ι} {a : ι → ℝ} {x : ι → KC}
    (h : ∀ i ∈ s, Glint e (a i) (x i)) :
    Glint e (∑ i ∈ s, a i) (∑ i ∈ s, x i) := by
  constructor
  exact Price.sum (fun i hi => (h i hi).price)
  rw [map_sum, ← sum_sub_distrib]
  exact Price.sum (fun i hi => (h i hi).err)

def rel (e : ℝ) : EE.Rel ℝ KC where
  r _ := Glint e
  mono h _ := h
  zero := zero
  one := one
  half := half
  add := add
  neg := neg
  mul := mul

theorem lamp_glint (i j) : Glint e (lamp i j) (lamp i j) := by
  fin_cases i <;> fin_cases j <;> first | exact zero | exact one | exact one.neg

theorem axis_glint (i) : Glint e (axis i) (axis i) := by
  fin_cases i <;> first | exact zero | exact one

theorem mom (h : Glint e a x) (k : Glint e b y) (i) :
    Glint e (SW.Rosen.mom 1 ![b, 0] a i) (SW.Rosen.mom 1 ![y, 0] x i) := by
  unfold SW.Rosen.mom
  rw [Pi.smul_apply, Pi.smul_apply]
  refine h.mul ?_
  fin_cases i
  exact one
  exact k
  exact zero
  change Glint _ (SW.Rosen.omega ..) (SW.Rosen.omega ..)
  simp [SW.Rosen.omega, dotProduct, Fin.sum_univ_two]
  exact half.mul (k.mul k)

end Glint

omit [Zoom] in
theorem co0 {R : Type} [Field R] (x : R) :
    SW.Rosen.co 1 1 ![x, 0] 0 = ![0, 1, 0, x] := by
  simp [SW.Rosen.co, SW.Rosen.vec, dotProduct, Fin.sum_univ_two]

omit [Zoom] in
theorem co1 {R : Type} [Field R] (x : R) :
    SW.Rosen.co 1 1 ![x, 0] 1 = ![0, 0, 1, 0] := by
  simp [SW.Rosen.co, SW.Rosen.vec, dotProduct, Fin.sum_univ_two]

theorem Glint.pol {a e} {x : KC} (h : Glint e a x) (i j k) :
    Glint e (Gen.pol 1 1 ![a, 0] i j k) (Gen.pol 1 1 ![x, 0] i j k) := by
  have hv (i j) : Glint e (SW.Rosen.co 1 1 ![a, 0] i j) (SW.Rosen.co 1 1 ![x, 0] i j) := by
    fin_cases i <;> simp only [co0, co1, Fin.isValue, Fin.mk_zero, Fin.mk_one] <;> fin_cases j
      <;> first | exact Glint.zero | exact Glint.one | exact h
  unfold Gen.pol SW.pols
  split
  · exact ((hv 0 j).mul (hv 0 k)).sub ((hv 1 j).mul (hv 1 k))
  · exact ((hv 0 j).mul (hv 1 k)).add ((hv 1 j).mul (hv 0 k))

theorem lamp_price : Price 0 (lamp : Tree.M KC) :=
  price_matrix_iff.mpr fun i j => (Glint.lamp_glint (e := 0) i j).price
theorem axis_price : Price 0 (axis : Tree.V KC) :=
  price_pi_iff.mpr fun i => (Glint.axis_glint (e := 0) i).price

end

/-! ## The boosted frame -/

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} (w : Booth f)

def slide : KC := f.shift w.τ

theorem col_jac (j) :
    w.jac.col j =
      ![w.length • w.E.col 1, w.E.col 3 - w.slide • (w.length • w.E.col 1),
        w.E.col 2, w.length⁻¹ • w.E.col 0 - w.slide • w.E.col 3 +
          (w.slide ^ 2 / 2) • (w.length • w.E.col 1)] j := rfl

theorem spin (x) :
    let y := fun i => w.E.col i ⬝ᵥ x
    w.jacᵀ *ᵥ x = ![w.length * y 1, y 3 - w.slide * (w.length * y 1),
      y 2, w.length⁻¹ * y 0 - w.slide * y 3 + w.slide ^ 2 / 2 * (w.length * y 1)] := by
  dsimp only
  funext i
  change w.jac.col i ⬝ᵥ x = _
  rw [col_jac]
  fin_cases i <;> simp [smul_dotProduct, sub_dotProduct, add_dotProduct]

omit [Request] [Design] [Forecast] in
theorem dir_exact (b : Bool) : ExactPrice 0 (orient b : KC) := by
  unfold orient
  split
  · rw [Int.cast_one]; exact .one
  · rw [Int.cast_neg, Int.cast_one]; exact ExactPrice.one.neg

namespace Safe
variable {w} (hw : w.Safe)
include hw

theorem hurt_pos : 0 < hurt f.c := by linarith only [hw.large, hw.pos]
theorem width : 0 ≤ f.c.dWidth ∧ f.c.dWidth ≤ hurt f.c / 1000 := by
  unfold Chance.dWidth dExp κ
  constructor <;> linarith only [hw.large, hw.pos]

theorem size_exact : ExactPrice 0 (f.size w.τ : KC) := (hw.seed.size _).ofK

theorem length_exact : ExactPrice f.c.dWidth w.length := by
  unfold length
  simpa only [zero_add] using
    ((hw.seed.stretch w.τ).mul (ExactPrice.mon f.c.dWidth)).ofK

theorem node_exact : ExactPrice f.c.dWidth w.node := by
  unfold node
  simpa only [zero_add] using ((dir_exact w.a).mul hw.size_exact).mul hw.length_exact

theorem wheel (i) :
    (w.jacᵀ * w.g) *ᵥ w.E.col i =
      ![![-w.length, w.slide * w.length, 0, -(w.slide ^ 2 / 2 * w.length)],
        ![0, 0, 0, -w.length⁻¹],
        ![0, 0, 1, 0],
        ![0, 1, 0, -w.slide]] i := by
  rw [← Matrix.mulVec_mulVec, spin]
  simp only [hw.gram.table_entry]
  fin_cases i <;> simp [Geo.Meridian.nullGram]

theorem pull : w.jacᵀ * w.g * w.jac = lamp := by
  suffices ∀ j, (w.jacᵀ * w.g) *ᵥ w.jac.col j = lamp.col j from
    Matrix.ext fun i j => congrFun (this j) i
  have hl := hw.length_exact.ne_zero
  intro j; rw [col_jac]
  fin_cases j
  all_goals
    simp [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_add, hw.wheel]
    funext i; fin_cases i <;> simp [lamp, SW.Rosen.metric, SW.Rosen.vec, hl] <;> field_simp <;> ring
variable [SW.Theory]

theorem jac_left : (lamp * w.jacᵀ * w.g) * w.jac = 1 := by
  rw [mul_assoc lamp, mul_assoc, hw.pull, lamp_mul]

theorem jac_unit : IsUnit w.jac.det :=
  Matrix.isUnit_det_of_left_inverse hw.jac_left

theorem left : w.jac⁻¹ * w.jac = 1 := Matrix.nonsing_inv_mul _ hw.jac_unit
theorem right : w.jac * w.jac⁻¹ = 1 := mul_eq_one_comm.mp hw.left

theorem push : w.jac * lamp * w.jacᵀ = w.g⁻¹ :=
  (Matrix.inv_eq_left_inv (by
    rw [mul_assoc, mul_assoc, ← mul_assoc lamp, mul_eq_one_comm]
    exact hw.jac_left)).symm

omit hw [SW.Theory] in
theorem ray_jac : w.jac *ᵥ axis = w.length • Pit.back w.E := by
  rw [axis, Matrix.mulVec_single, MulOpposite.op_one, one_smul, col_jac]
  rfl

omit hw [SW.Theory] in
theorem lift_slice {x} (hx : SW.Slice (Pit.back w.E) x) :
    SW.Slice axis (w.jacᵀ * x * w.jac) :=
  axis_pull hx ray_jac

theorem unlift_slice {x} (hx : SW.Slice axis x) :
    SW.Slice (Pit.back w.E) (w.jac⁻¹ᵀ * x * w.jac⁻¹) := by
  apply axis_pull hx (a := w.length⁻¹)
  apply (eq_inv_smul_iff₀ hw.length_exact.ne_zero).mpr
  rw [← Matrix.mulVec_smul, ← ray_jac, Matrix.mulVec_mulVec,
    hw.left, Matrix.one_mulVec]

end Safe

omit [Request] [Design] [Forecast] in
theorem two_exact : ExactPrice 0 (2 : KC) := by
  simpa [map_ofNat] using (ExactPrice.real (c := 2) two_ne_zero).ofK

omit [Request] [Design] [Forecast] in
theorem price_tr {x : KM} {a} (hx : Price a x) : Price a xᵀ :=
  price_matrix_iff.mpr fun i j => hx.entry j i

namespace Safe
variable {w} (hw : w.Safe)
include hw

theorem col_E (i) : Price 0 (w.E.col i) :=
  price_pi_iff.mpr fun j => hw.E.entry j i

theorem slide_price : Price 0 w.slide := (hw.seed.shift _).ofK

theorem first_col : Price 0 (w.length • w.E.col 1) :=
  (hw.length_exact.price.smul (hw.col_E 1)).mono (by simpa using hw.width.1)

theorem good_col {j} (h : j ≠ 3) : Price 0 (w.jac.col j) := by
  rw [col_jac]
  fin_cases j
  exact hw.first_col
  exact (hw.col_E _).sub ((hw.slide_price.smul hw.first_col).mono (by simp))
  exact hw.col_E _
  exact (h rfl).elim

theorem jac_price : Price (-f.c.dWidth) w.jac := by
  suffices ∀ j, Price (-f.c.dWidth) (w.jac.col j) from
    price_matrix_iff.mpr fun i j => (this j).apply i
  have h := neg_nonpos.mpr hw.width.1
  intro j; by_cases hj : j = 3
  · subst j; rw [col_jac]
    have t := (hw.slide_price.pow 2).div two_exact.low
    exact ((hw.length_exact.inv.price.smul (hw.col_E 0)).mono (by simp) |>.sub
      ((hw.slide_price.smul (hw.col_E 3)).mono (by simpa using h))).add
        ((t.smul hw.first_col).mono (by simpa using h))
  exact (hw.good_col hj).mono h

variable [SW.Theory]

theorem inv_price : Price (-f.c.dWidth) w.jac⁻¹ := by
  rw [Matrix.inv_eq_left_inv hw.jac_left]
  simpa using (lamp_price.mul (price_tr hw.jac_price)).mul hw.g

theorem inv_row {i} (h : i ≠ 0) (j) : Price 0 (w.jac⁻¹ i j) := by
  rw [Matrix.inv_eq_left_inv hw.jac_left, mul_assoc, Matrix.mul_apply]
  apply Price.sum; intro k _
  by_cases hk : k = 3
  · subst k
    have z : (lamp i 3 : KC) = 0 := by fin_cases i; contradiction; all_goals rfl
    rw [z, zero_mul]; exact Price.zero
  have t : Price 0 ((w.jacᵀ * w.g) k j) := by
    rw [Matrix.mul_apply]
    exact Price.sum (fun l _ => (((hw.good_col hk).apply l).mul (hw.g.entry l j)).mono (by simp))
  simpa using (lamp_price.entry i k).mul t

theorem slice_price {x} (hx : SW.Slice (Pit.back w.E) x)
    {a} (hp : Price a (w.jacᵀ * x * w.jac)) : Price a x := by
  let y := w.jacᵀ * x * w.jac
  have hy : SW.Slice axis y := lift_slice hx
  have col (l) : y l 0 = 0 := by
    rw [← axis_dot (y l)]
    exact congrFun hy.2 l
  have e : w.jac⁻¹ᵀ * y * w.jac⁻¹ = x := by
    unfold y
    rw [mul_assoc, mul_assoc, hw.right, mul_one, ← mul_assoc,
      ← Matrix.transpose_mul, hw.right, Matrix.transpose_one, one_mul]
  rw [← e]
  apply price_matrix_iff.mpr; intro i j
  rw [Matrix.mul_apply]; apply Price.sum; intro l _
  rw [Matrix.mul_apply, sum_mul]; apply Price.sum; intro k _
  by_cases hl : l = 0
  · rw [hl, col, mul_zero, zero_mul]; exact Price.zero
  by_cases hk : k = 0
  · rw [hk, hy.1.apply l, col, mul_zero, zero_mul]; exact Price.zero
  exact (((hw.inv_row hk i).mul (hp.entry k l)).mul (hw.inv_row hl j)).mono (by simp)

end Safe

/-! ## Normalized momenta and polarizations -/

def component (i : f.Leg) (j : Fin 4) : KC := f.leg w.τ w.u i j

theorem col_leg (i j) :
    w.E.col j ⬝ᵥ w.r i = orient w.a * w.component i j := by
  let E := Geo.frame (f.c.b.gPocket w.u) true
  let p := (f.arrow (w.τ, i)).chirp.momentum f.c w.u
  have h := (algebraMap K KC).map_dotProduct (E.col j)
    (((orient w.a : K) / f.c.brass) • p)
  refine h.symm.trans ?_
  rw [dotProduct_smul]
  change KC.ofK (_ * _) = _ * KC.ofK (f.c.brass⁻¹ * (E.col j ⬝ᵥ p))
  rw [div_eq_mul_inv, mul_assoc, KC.ofK_mul, KC.ofK_intCast]

def mass (i : f.Leg) : KC := w.component i 1 / f.size w.τ
def speed (i : f.Leg) : KC :=
  w.component i 3 / w.component i 1 / w.length - w.slide

def sheets (i : f.Leg) (j : Fin 2) : KM := Gen.pol 1 1 ![w.speed i, 0] j

namespace Safe
variable {w} (hw : w.Safe)
include hw

theorem sharp : 0 < κ * f.c.ω := mul_pos (by unfold κ; norm_num) hw.pos

theorem mass_glint (i) : Glint (κ * f.c.ω) (f.weight i) (w.mass i) := by
  have h := ((hw.planar i).longitudinal.ofK.div hw.size_exact.low).mono
    (q := κ * f.c.ω) (by unfold κ; linarith only [hw.pos])
  apply Glint.of_err hw.sharp.le
  rw [KC.ofK_sub, KC.ofK_mul, sub_div, mul_div_cancel_left₀ _ hw.size_exact.ne_zero] at h
  exact h

theorem speed_glint (i) : Glint (κ * f.c.ω) (f.vel i) (w.speed i) := by
  have hs := (hw.seed.stretch w.τ).ofK
  have h := ((hw.planar i).slope.ofK.div hs.low).mono
    (q := κ * f.c.ω) (by linarith only [hw.sharp])
  apply Glint.of_err hw.sharp.le
  rw [KC.ofK_sub, KC.ofK_div, KC.ofK_div, KC.ofK_mul, KC.ofK_add, sub_div,
    mul_div_cancel_left₀ _ hs.ne_zero, ← div_mul_eq_div_div] at h
  rw [speed, length, KC.ofK_mul, mul_comm (KC.ofK (f.stretch _)), sub_sub,
      add_comm w.slide]
  exact h

theorem mass_exact (i) : ExactPrice 0 (w.mass i) :=
  (hw.mass_glint i).exact hw.sharp (hw.seed.physical.nonzero i)

theorem component_exact (i) : ExactPrice 0 (w.component i 1) := by
  simpa [mass, hw.size_exact.ne_zero] using (hw.mass_exact i).mul hw.size_exact

theorem axial (i) : w.component i 2 = 0 := by rw [component, (hw.planar i).axial, KC.ofK_zero]
theorem normalized [SW.Theory] (i) :
    w.p i = SW.Rosen.mom 1 ![w.speed i, 0] (w.mass i) := by
  have e : SW.sq lamp (w.p i) = 0 := by
    rw [p, SW.sq, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hw.push, show w.r i ⬝ᵥ w.g⁻¹ *ᵥ w.r i = 0 from hw.null i]
    simp
  apply mom_of_sq _ e (hw.mass_exact i).ne_zero
  all_goals
    rw [p, spin]
    simp only [w.col_leg, Pi.smul_apply, hw.axial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      smul_eq_mul, mul_zero, node, mass, speed]
    <;> field_simp [(dir_exact w.a).ne_zero, hw.length_exact.ne_zero,
          (hw.component_exact i).ne_zero, hw.size_exact.ne_zero]

theorem co_swap0 (i) :
    w.jacᵀ *ᵥ Pit.co w.g w.E (w.r i) 0 =
      SW.Rosen.co 1 1 ![w.speed i, 0] 1 := by
  have e : Pit.pitch w.E (w.r i) 0 = 0 := by
    rw [Pit.pitch, dotProduct_comm, Pit.screen, ite_eq_left rfl, w.col_leg, hw.axial, mul_zero, zero_div]
  rw [Pit.co, Pit.wing, e, zero_smul, sub_zero, Pit.screen, ite_eq_left rfl,
    Matrix.mulVec_mulVec, hw.wheel, co1]
  rfl

theorem co_swap1 (i) :
    w.jacᵀ *ᵥ Pit.co w.g w.E (w.r i) 1 =
      SW.Rosen.co 1 1 ![w.speed i, 0] 0 := by
  have e : Pit.pitch w.E (w.r i) 1 = w.component i 3 / w.component i 1 := by
    rw [Pit.pitch, Pit.screen, ite_eq_right (by decide), dotProduct_comm, w.col_leg, Pit.gain, Pit.back,
      dotProduct_comm, w.col_leg, mul_div_mul_left _ _ (dir_exact w.a).ne_zero]
  rw [Pit.co, Pit.wing, e, Pit.screen, ite_eq_right (by decide), Pit.back, Matrix.mulVec_mulVec,
    Matrix.mulVec_sub, Matrix.mulVec_smul, hw.wheel, hw.wheel, co0]
  funext j
  fin_cases j <;> simp [speed]
  ring

theorem hp_eq (i) :
    w.hp i = (-w.tt i 0) • w.sheets i 0 + w.tt i 1 • w.sheets i 1 := by
  have e (v u : Tree.V KC) : EE.sym v u = Matrix.vecMulVec v u + Matrix.vecMulVec u v := rfl
  rw [hp, h, Pit.write, SW.writeTT, Fin.sum_univ_two]
  simp only [Pit.pol, sheets, Gen.pol, SW.pols, ite_true, ite_false, one_ne_zero, e, neg_smul,
    add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose,
    hw.co_swap0, hw.co_swap1, smul_sub, smul_add]
  abel

theorem sheets_price (i j) : Price 0 (w.sheets i j) :=
  price_matrix_iff.mpr fun k l => ((hw.speed_glint i).pol j k l).price

theorem hp_price (i) : Price 0 (w.hp i) := by
  rw [hw.hp_eq]
  have t (j) := (hw.tt.apply i).apply j
  simpa only [zero_add] using
    ((t 0).neg.smul (hw.sheets_price i 0)).add ((t 1).smul (hw.sheets_price i 1))

theorem hp_beam [SW.Theory] (i) :
    SW.Slice axis (w.hp i) ∧ EE.symbol lamp lamp⁻¹ (w.p i) (w.hp i) = 0 := by
  have e : w.hp i = SW.writeTT (w.sheets i) ![-w.tt i 0, w.tt i 1] := by
    rw [hw.hp_eq, SW.writeTT, Fin.sum_univ_two]; rfl
  rw [hw.normalized, e]
  exact beam (hw.mass_exact i).ne_zero ..

end Safe

/-! ## Solving the tree -/

def firstP (f : Gateway) := Gen.momenta 1 (Gen.line f.vel) f.weight
def firstH (f : Gateway) := Gen.basis 1 1 (Gen.line f.vel) (fun _ => 0)

abbrev hall (f : Gateway) : Set (Finset f.Leg) := Tree.channel univ

def build (f : Gateway) {R : Type} [Field R] [CharZero R]
    (p : f.Leg → Tree.V R) (x : f.Leg → Tree.M R) :=
  Tree.build lamp p x (hall f) (Tree.ray p axis)
theorem mem_hall {s : Finset f.Leg} : s ∈ hall f ↔ Thin s := by
  change _ ∧ _ ↔ _
  rw [card_univ, Fintype.card_fin, and_iff_right (subset_univ _)]
  rfl

theorem lower_hall : IsLowerSet (hall f) :=
  fun _ _ h hs => mem_hall.mpr ((mem_hall.mp hs).sub h)

abbrev basket := build f w.p w.hp

theorem basket_base : w.basket ∅ = lamp := Tree.build_empty ..
theorem basket_one (i) : w.basket {i} = w.hp i := Tree.build_singleton ..

theorem basket_tip (i) : w.basket {i}ᶜ = 0 := by
  have hi : Thin {i} := thin_singleton i
  have h : 1 < ({i}ᶜ : Finset f.Leg).card := hi.compl
  have hn : ({i}ᶜ : Finset f.Leg) ≠ ∅ :=
    (card_pos.mp (Nat.lt_trans (by decide) h)).ne_empty
  have ht : {i}ᶜ ∉ hall f := by
    intro he; have := (mem_hall.mp he).compl
    rw [compl_compl, card_singleton] at this; omega
  rw [basket, build, Tree.build_eq, ite_eq_right hn, ite_eq_right h.ne', ite_eq_right ht]

namespace Safe
variable {w} (hw : w.Safe)
include hw

theorem first_hard : Tree.Hard lamp (firstP f) univ (hall f) :=
  hw.seed.physical.hard

variable {s : Finset f.Leg}

theorem first_long (hs : Middle s) : Tree.mom (firstP f) s 0 ≠ 0 := by
  let c (i : f.Leg) : ℤ := if i ∈ s then 1 else 0
  intro h
  obtain ⟨i, hi⟩ := hs.nonempty
  obtain ⟨j, hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hs.1.compl)
  have hc (k) : (c k).natAbs ≤ f.c.m.v 241.49 := by
    unfold c
    split
    · exact f.c.m.pos (by decide +kernel)
    · exact Nat.zero_le _
  have hq : ∑ k, c k * f.weight k = 0 := by
    rw [← h, Tree.mom, Finset.sum_apply]
    have hz (k) : firstP f k 0 = f.weight k := mul_one _
    simp [c, hz]
  have e := hw.seed.physical.longitudinal c hc hq i j (by simp)
  simp [c, hi, mem_compl.mp hj] at e

theorem first_gap (hs : Middle s) : Tree.sq lamp (Tree.mom (firstP f) s) ≠ 0 :=
  hw.first_hard _ (subset_univ _) (mem_hall.mpr hs.1) hs.2

variable [SW.Theory]

theorem p_glint (i j) : Glint (κ * f.c.ω) (firstP f i j) (w.p i j) := by
  rw [hw.normalized]
  exact (hw.mass_glint i).mom (hw.speed_glint i) j

theorem mom_glint (s) (j) :
    Glint (κ * f.c.ω) (Tree.mom (firstP f) s j) (Tree.mom w.p s j) := by
  simp only [Tree.mom, Finset.sum_apply]
  exact Glint.sum (fun i _ => hw.p_glint i j)

theorem mom_price (s) : Price 0 (Tree.mom w.p s) :=
  price_pi_iff.mpr fun j => (hw.mom_glint s j).price
theorem gap_glint (s) : Glint (κ * f.c.ω)
    (Tree.sq lamp (Tree.mom (firstP f) s)) (Tree.sq lamp (Tree.mom w.p s)) := by
  simp only [Tree.sq, Tree.dot, lamp_inv, Matrix.mulVec, dotProduct]
  exact Glint.sum fun i _ => (hw.mom_glint s i).mul
    (Glint.sum fun j _ => (Glint.lamp_glint i j).mul (hw.mom_glint s j))

theorem gap (hs : Middle s) : ExactPrice 0 (Tree.sq lamp (Tree.mom w.p s)) :=
  (hw.gap_glint s).exact hw.sharp (hw.first_gap hs)

theorem long (hs : Middle s) : ExactPrice 0 (Tree.mom w.p s 0) :=
  (hw.mom_glint s 0).exact hw.sharp (hw.first_long hs)

theorem ray_glint (hs : Middle s) (i) : Glint (κ * f.c.ω)
    (Tree.ray (firstP f) axis s i) (Tree.ray w.p axis s i) := by
  simp only [Tree.ray, axis_dot]
  exact ((hw.mom_glint s 0).inv hw.sharp (hw.first_long hs)).mul (Glint.axis_glint i)

theorem ray_price (hs : Middle s) : Price 0 (Tree.ray w.p axis s) :=
  price_pi_iff.mpr fun i => (hw.ray_glint hs i).price

theorem ray_setup (hs : Middle s) : SW.Setup lamp lamp (Tree.mom w.p s) (Tree.ray w.p axis s) :=
  ⟨lamp_metric.isSymm, lamp_mul, by
    rw [Tree.ray, dotProduct_smul, axis_dot]
    exact inv_mul_cancel₀ (hw.long hs).ne_zero⟩

theorem inputs (s) : Tree.Inputs lamp w.p w.hp s :=
  ⟨lamp_metric, fun i _ => (hw.hp_beam i).1.1, fun i _ => (hw.hp_beam i).2⟩

theorem h_price (i) : Price 0 (w.h i) := by
  have e : Pit.gain w.E (w.r i) ≠ 0 := by
    rw [Pit.gain, Pit.back, dotProduct_comm, w.col_leg]
    exact mul_ne_zero (dir_exact _).ne_zero (hw.component_exact i).ne_zero
  exact hw.slice_price (hw.gram.tt e _).1 (hw.hp_price i)

variable [Tree.Theory]

theorem basket_ok : Tree.FieldOK w.basket univ :=
  (Tree.Theory.inputFacts (hw.inputs univ)).field ..

theorem basket_slice (hs : Middle s) : SW.Slice (Tree.ray w.p axis s) (w.basket s) :=
  ⟨hw.basket_ok.symm _ (subset_univ _),
   (Tree.Theory.inputFacts (hw.inputs s)).slice _ _ hs.2 (hw.ray_setup hs).gauge⟩

theorem basket_solved (hs : Thin s) : Tree.current w.p w.basket s = 0 :=
  (Tree.Theory.inputFacts (hw.inputs univ)).solve lower_hall
    (fun _ _ h h2 => (hw.gap ⟨mem_hall.mp h, h2⟩).ne_zero) _
    _ (subset_univ _) (mem_hall.mpr hs)

theorem compare {d} (hd : d ≤ κ * f.c.ω) {x : f.Leg → KM}
    (hx : ∀ i j k, Glint d (firstH f i j k) (x i j k)) (s) :
    Tree.AcrossOutput (Tree.pointRel (Glint.rel d)) s
      (fun _ => firstP f) (fun _ => w.p)
      (fun _ => build f (firstP f) (firstH f)) (fun _ => build f w.p x) := by
  apply Tree.Theory.acrossBuild
  · have hd0 : Glint (κ * f.c.ω) lamp.det lamp.det :=
      (Glint.rel _).det (p := 0) Glint.lamp_glint
    have hi := hd0.inv hw.sharp lamp_metric.isUnit_det.ne_zero
    exact ⟨Glint.lamp_glint, hi.mono hd, (hi.mul hd0).mono hd, fun i _ j => (hw.p_glint i j).mono hd⟩
  · exact fun i _ => hx i
  · intro I _ h h2
    exact ((hw.gap_glint I).inv hw.sharp (hw.first_gap ⟨mem_hall.mp h, h2⟩)).mono hd
  · intro I _ h h2 i
    exact (hw.ray_glint ⟨mem_hall.mp h, h2⟩ i).mono hd

theorem coarse {x : f.Leg → KM} (hx : ∀ i, Price 0 (x i)) (s) :
    Tree.AcrossOutput (Tree.pointRel (Glint.rel 0)) s
      (fun _ => firstP f) (fun _ => w.p)
      (fun _ => build f (firstP f) (firstH f)) (fun _ => build f w.p x) :=
  hw.compare hw.sharp.le (fun i j k => Glint.free _ ((hx i).entry j k)) _

theorem basket_price (s) : Price 0 (w.basket s) :=
  price_matrix_iff.mpr fun i j => Glint.price ((hw.coarse hw.hp_price s).metric i j)

theorem action_price : Price 0 w.action :=
  Glint.price (hw.coarse hw.hp_price univ).action

theorem flux_price (i) : Price 0 (Tree.flux w.p w.basket i univ) :=
  price_pi_iff.mpr fun j => Glint.price ((hw.coarse hw.hp_price univ).flux i j)

omit [SW.Theory] [Tree.Theory] in
theorem mom_total : Price (0.8 * hurt f.c) (Tree.mom w.p univ) := by
  simp only [Tree.mom, p, ← smul_sum, ← Matrix.mulVec_sum]
  exact (hw.node_exact.inv.price.smul
    ((price_tr hw.jac_price).mulVec hw.total)).mono (by linarith only [hw.width])

/-- Missing leaf gives exactly the action up to total momentum. -/
theorem missing (i) :
    Price (0.8 * hurt f.c)
      (EE.pair (w.hp i) (Tree.current w.p w.basket {i}ᶜ) - w.action) := by
  have e := (Tree.Theory.fieldFacts w.p hw.basket_ok).missing (mem_univ i) (fun s hs =>
    hw.basket_solved (thin_of_ssub (by simp) hs))
  rw [w.basket_one, show univ.erase i = {i}ᶜ by ext; simp] at e
  change Price _ (_ - Tree.action w.p w.basket univ)
  rw [e, sub_add_cancel_left]
  exact Price.neg (Price.sum fun j _ =>
    ((hw.mom_total.apply j).mul ((hw.flux_price i).apply j)).mono (by simp))

/-! ## Identifying the seed -/

omit [Tree.Theory] in
theorem first_shell : Tree.Shell lamp (firstP f) (firstH f) univ := by
  have h (i) : SW.Slice axis (firstH f i) ∧
      EE.symbol lamp lamp⁻¹ (firstP f i) (firstH f i) = 0 := by
    have he : firstH f i = SW.writeTT (Gen.pol 1 1 (Gen.line f.vel i)) ![1, 0] := by
      simp [firstH, Gen.basis, SW.writeTT, Fin.sum_univ_two]
    rw [he]
    exact beam (hw.seed.physical.nonzero i) ..
  exact ⟨⟨lamp_metric, fun i _ => (h i).1.1, fun i _ => (h i).2⟩,
    hw.seed.physical.conserve, hw.first_hard⟩

theorem first_action :
    Tree.action (firstP f) (build f (firstP f) (firstH f)) univ = Stress.seed f.toFoundry := by
  have n : 3 ≤ (univ : Finset f.Leg).card := by
    rw [card_univ, Fintype.card_fin]; exact f.register.three
  have g := Tree.Theory.inputFacts hw.first_shell.toInputs
  exact (Tree.Theory.shellFacts hw.first_shell n).amplitude (g.field _ _)
    (Tree.build_empty ..)
    (fun i _ => ⟨0, by rw [build, Tree.build_singleton, (SW.lin_sym _).map_zero, add_zero]⟩)
    (g.solve lower_hall hw.first_hard _)

end Safe

def tune (x : f.Leg → KM) := Tree.action w.p (build f w.p x) univ

theorem multi [Tree.Theory] : Tree.Multi KC univ w.tune :=
  (Tree.Theory.treeFacts lamp w.p univ).multi_action ..

namespace Safe
variable {w} [SW.Theory] [Tree.Theory] (hw : w.Safe)
include hw

theorem plus : Glint (κ * f.c.ω) (Stress.seed f.toFoundry)
    (w.tune (fun i => w.sheets i 0)) := by
  rw [← hw.first_action]
  exact (hw.compare le_rfl (x := fun i => w.sheets i 0)
    (fun i j k => (hw.speed_glint i).pol 0 j k) univ).action
theorem leading {c : f.Leg → KC} (hc : Price 0 c)
    (ht : ∀ i, Price (κ * f.c.ω) (w.tt i - ![c i, 0])) :
    Price (κ * f.c.ω) (w.action - starMap (Stress.seed f.toFoundry) * ∏ i, c i) := by
  let x (s : Finset f.Leg) (i) := if i ∈ s then w.hp i else w.sheets i 0
  let goal (s : Finset f.Leg) := starMap (Stress.seed f.toFoundry) * ∏ i ∈ s, -c i
  suffices ∀ s, Price (κ * f.c.ω) (w.tune (x s) - goal s) by
    have e := this univ
    have even : Even (univ : Finset f.Leg).card := by
      rw [card_univ, Fintype.card_fin]
      exact even_two_mul _
    unfold goal at e
    rw [show x univ = w.hp by funext; simp [x], prod_neg, even.neg_one_pow, one_mul] at e
    exact e
  have hx (s i) : Price 0 (x s i) := by
    unfold x; split
    exact hw.hp_price i
    exact hw.sheets_price i 0
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [goal, prod_empty, mul_one]
    rw [show x ∅ = fun i => w.sheets i 0 from funext fun i => ite_eq_right (notMem_empty i)]
    exact hw.plus.err
  | @insert i s hi ih =>
    let z (j) := if j = i then w.sheets i 1 else x s j
    have hz (j) : Price 0 (z j) := by
      unfold z; split
      exact hw.sheets_price i 1
      exact hx s j
    have h : x (insert i s) i = (-w.tt i 0) • x s i + w.tt i 1 • z i := by
      simp [z, x, hi, hw.hp_eq i]
    have he := w.multi.lin (mem_univ i) h (fun j _ hn => by simp [z, x, hn])
    have h₀ : Price (κ * f.c.ω) (w.tt i 0 - c i) := (ht i).apply 0
    have h₁ : Price (κ * f.c.ω) (w.tt i 1) := by simpa using (ht i).apply 1
    have ha : Price 0 (w.tune (x s)) := Glint.price (hw.coarse (hx s) univ).action
    have hb : Price 0 (w.tune z) := Glint.price (hw.coarse hz univ).action
    rw [he, smul_eq_mul, smul_eq_mul, show goal (insert i s) = -(c i) * goal s by
      simp only [goal, prod_insert hi]; ring]
    convert! (Price.add (p := κ * f.c.ω) (Price.add ((hc.apply i).neg.mul ih |>.mono (by simp))
      ((h₀.neg.mul ha).mono (by simp))) ((h₁.mul hb).mono (by simp))) using 1
    ring
theorem mirrored : w.Facts := by
  have fee {a} {x : KC} (hx : Price a x) :
      Price a (-x / 2 * (f.stretch w.τ * f.size w.τ : KC) ^ 2) := by
    simpa using (hx.neg.div two_exact.low).mul
      (((hw.seed.stretch w.τ).ofK.price.mul hw.size_exact.price).pow 2)
  constructor
  · exact fee hw.action_price
  · intro i hi
    have h : w.hp i = (0 : KC) • w.hp i + (0 : KC) • w.hp i := by
      simp [hw.hp_eq, hi]
    have e : w.action = 0 := by
      change w.tune _ = _
      simpa using w.multi.lin (mem_univ i) h (fun _ _ _ => ⟨rfl, rfl⟩)
    rw [amount, e, neg_zero, zero_div, zero_mul]
  · intro c hc ht
    convert! fee (hw.leading hc ht) using 1
    simp only [amount, t0, KC.ofK_mul, KC.ofK_neg, KC.ofK_pow, KC.ofK_div,
      KC.ofK_ofNat, show starMap (Stress.seed f.toFoundry) = KC.ofK (K.real _) from rfl]
    ring

end Safe

/-! ## Normalizing a hard source -/

def pullJet : KM →ₗ[KC] KM where
  toFun x := w.jacᵀ * x * w.jac
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def drum := (f.c.brass : KC) * w.node

def factor (vol : KC) := vol * w.drum ^ 2

def tray (vol : KC) : KM →ₗ[KC] KM where
  toFun x := (w.factor vol)⁻¹ • (w.jac⁻¹ * x * w.jac⁻¹ᵀ)
  map_add' x y := by rw [mul_add, add_mul, smul_add]
  map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

theorem tray_apply (vol x) :
    w.tray vol x = (w.factor vol)⁻¹ • (w.jac⁻¹ * x * w.jac⁻¹ᵀ) := rfl

theorem tray_pair (vol x y) :
    EE.pair y (w.tray vol x) = (w.factor vol)⁻¹ * EE.pair (w.jac⁻¹ᵀ * y * w.jac⁻¹) x := by
  rw [tray_apply, EE.pair_smul, EE.pair_eq_trace, EE.pair_eq_trace,
    ← mul_assoc, Matrix.trace_mul_comm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc]

namespace Safe
variable {w} (hw : w.Safe)
include hw

theorem pullJet_price {a} {x} (h : Price a x) :
    Price (a - 2 * f.c.dWidth) (w.pullJet x) :=
  (((price_tr hw.jac_price).mul h).mul hw.jac_price).mono (by linarith only)

theorem drum_exact : ExactPrice (-hurt f.c + f.c.dWidth) w.drum :=
  (ExactPrice.mon (-hurt f.c)).ofK.mul hw.node_exact

variable {vol : KC}

theorem factor_exact (h : ExactPrice 0 vol) :
    ExactPrice (-2 * hurt f.c + 2 * f.c.dWidth) (w.factor vol) := by
  unfold factor
  convert! h.mul (hw.drum_exact.pow 2) using 1
  push_cast; ring

variable [SW.Theory]

theorem tray_price (h : ExactPrice 0 vol) {a} {x} (hx : Price a x) :
    Price (a + 2 * hurt f.c - 4 * f.c.dWidth) (w.tray vol x) :=
  ((hw.factor_exact h).inv.price.smul
    ((hw.inv_price.mul hx).mul (price_tr hw.inv_price))).mono (by linarith only)

theorem pull_pair (h : ExactPrice 0 vol) (x y) :
    EE.pair y x = w.factor vol * EE.pair (w.pullJet y) (w.tray vol x) := by
  rw [tray_pair, ← mul_assoc, mul_inv_cancel₀ (hw.factor_exact h).ne_zero, one_mul]
  have e : w.jac⁻¹ᵀ * w.pullJet y * w.jac⁻¹ = y := by
    change w.jac⁻¹ᵀ * (w.jacᵀ * y * w.jac) * _ = _
    rw [mul_assoc, mul_assoc, hw.right, mul_one, ← mul_assoc,
      ← Matrix.transpose_mul, hw.right, Matrix.transpose_one, one_mul]
  rw [e]

/-- Stably read off a hard field from its equation tested on the slice. -/
theorem recover {s : Finset f.Leg} (hs : Middle s) {x y a}
    (hx : ∀ z, SW.Slice (Pit.back w.E) z → EE.pair z x = 0)
    (hy : SW.Slice (Tree.ray w.p axis s) y)
    (he : Price a (w.tray vol x - EE.symbol lamp lamp⁻¹ (Tree.mom w.p s) y)) :
    Price a y := by
  have hr := hw.ray_setup hs
  have e := hw.gap hs
  rw [Tree.sq, Tree.dot, lamp_inv] at e
  have h : SW.test (Tree.mom w.p s) (Tree.ray w.p axis s) (w.tray vol x) = 0 := by
    rw [Pit.test_iff hr.gauge]
    intro z hz
    have hz' := slice_smul hz (Tree.mom w.p s 0)
    rw [Tree.ray, axis_dot, smul_smul, mul_inv_cancel₀ (hw.long hs).ne_zero, one_smul] at hz'
    rw [tray_pair, hx _ (hw.unlift_slice hz'), mul_zero]
  rw [lamp_inv] at he
  have h₀ := Pit.price_virtualTop lamp_price (hw.mom_price s) (hw.ray_price hs) he
  rw [(SW.lin_virtualTop lamp (Tree.mom w.p s) (Tree.ray w.p axis s)).map_sub, Pit.virtualTop_zero h,
    SW.Theory.virtualTop_symbol hr hy.1, SW.Theory.cut_slice _ hy, zero_sub] at h₀
  change ExactPrice 0 (SW.sq lamp (Tree.mom w.p s)) at e
  have h₁ := e.inv.price.smul h₀.neg
  rwa [neg_neg, inv_smul_smul₀ e.ne_zero, neg_zero, zero_add] at h₁

end Safe

end

section
open ZoomCalc
open RoadRates Finset Bare
open scoped Matrix

/-! ## Shift-invariant hypotheses -/

variable [Zoom] {σ : Type} {pin : σ}

section

theorem count_shift {p q x} {f : MI σ → Jet} {d}
    (hx : Price 0 x) (hf : ∀ c, Under pin c d → Count p q (f c)) :
    Count p q (shift pin x f d) :=
  Count.sum fun _ hj => (hf _ (Under.sub hj)).smul_zero (price_divided hx _)

/-- Slice plane-wave jet quality (with y its approximate value). -/
structure Cone (h a : ℝ) (p v : Tree.V KC) (z : Jet) (y : KM) : Prop where
  slice : SW.Slice v y
  price : Price a y
  error : Count h (0.6 * h) (z - plane p y)

namespace Cone
variable {h a : ℝ} {p v : Tree.V KC} {z z' : Jet} {y y' : KM}

theorem soft (hz : Count h (0.6 * h) z) : Cone h a p v z 0 :=
  ⟨SW.slice_zero _, Price.zero, by simpa⟩

theorem count (t : Cone h a p v z y) (ha : a ≤ 0.6 * h) (hp : Price (-h) p) :
    Count h a z := by
  simpa using (t.error.mono ha).add (count_plane hp t.price)

theorem add (t : Cone h a p v z y) (t' : Cone h a p v z' y') :
    Cone h a p v (z + z') (y + y') :=
  ⟨t.slice.add t'.slice, t.price.add t'.price, by
    rw [map_add, add_sub_add_comm]
    exact t.error.add t'.error⟩

theorem smul (t : Cone h a p v z y) {c : KC} (hc : Price 0 c) :
    Cone h a p v (c • z) (c • y) :=
  ⟨t.slice.smul _, by simpa using hc.smul t.price, by
    rw [map_smul, ← smul_sub]; exact t.error.smul_zero hc⟩

end Cone

/-- Shifting a linear constraint (or linear estimates). -/
theorem shift_rel {E T : Type} [AddCommGroup E] [AddCommGroup T] [Module KC E] [Module KC T]
    {x : KC} {f : MI σ → E} {g : MI σ → T} {d}
    (P : E → T → Prop) (z : P 0 0)
    (add : ∀ {a b c e}, P a b → P c e → P (a + c) (b + e))
    (smul : ∀ {a b} {c : KC}, P a b → Price 0 c → P (c • a) (c • b))
    (hx : Price 0 x) (hf : ∀ c, Under pin c d → P (f c) (g c)) :
    P (shift pin x f d) (shift pin x g d) := by
  unfold shift
  generalize hs : range (d pin + 1) = s
  replace hs := hs.ge
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact z
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact add (smul (hf _ (Under.sub (hs (mem_insert_self ..)))) (price_divided hx _))
      (ih ((subset_insert ..).trans hs))

/-- Equation tested on the slice, with a tolerance for low multiplicities. -/
def Balance (p : ℝ) (v : Tree.V KC) (y z : KM) : Prop :=
  ∃ err : KM, Price p err ∧ ∀ x, SW.Slice v x → EE.pair x (y + (z + err)) = 0

namespace Balance
variable {p : ℝ} {v : Tree.V KC} {y y' z z' : KM}

theorem zero : Balance p v 0 0 :=
  ⟨0, Price.zero, fun _ _ => by rw [add_zero, add_zero, EE.pair_zero]⟩

theorem add (h : Balance p v y z) (h' : Balance p v y' z') : Balance p v (y + y') (z + z') := by
  obtain ⟨a, ha, e⟩ := h; obtain ⟨b, hb, e'⟩ := h'
  refine ⟨a + b, ha.add hb, fun x hx => ?_⟩
  rw [add_add_add_comm z, add_add_add_comm y, EE.pair_add, e x hx, e' x hx, add_zero]

theorem smul (h : Balance p v y z) {c : KC} (hc : Price 0 c) :
    Balance p v (c • y) (c • z) := by
  obtain ⟨a, ha, e⟩ := h
  refine ⟨c • a, by simpa using hc.smul ha, fun x hx => ?_⟩
  rw [← smul_add, ← smul_add, EE.pair_smul, e x hx, mul_zero]

end Balance
end

/-! ## Product weights -/

section
variable {r : Register}
  (phase : r.Legno → KC) (e : Pattern r pin)

def mask (c : MI σ) : KC :=
  if c pin = 0 then ∏ i ∈ e.legs c, phase i else 0

variable {c : MI σ}

theorem mask_empty (hf : e.Fits c) (hs : e.legs c = ∅) (hc : c ≠ 0) :
    mask phase e c = 0 := by
  rw [mask, ite_eq_right]
  intro h; apply hc
  simpa [h] using hf.empty hs

theorem mask_bottom (c : MI σ) :
    mask phase e (c - c pin • MI.basis pin) = ∏ i ∈ e.legs c, phase i := by rw [mask, e.legs_reduce, ite_eq_left]; simp

theorem mask_prod (hf : e.Fits c) {ι : Type} [Fintype ι] {u : ι → MI σ}
    (hu : ∑ i, u i = c) :
    ∏ i, mask phase e (u i) = mask phase e c := by
  have hm : c pin = 0 ↔ ∀ i, u i pin = 0 := by
    rw [← hu, Finset.sum_apply]
    simp
  by_cases hc : c pin = 0
  · simp only [mask, hc, hm.mp hc, ite_true]
    convert! (hf.chop hu).parts (fun i => Additive.ofMul (phase i))
  · obtain ⟨i, hi⟩ := not_forall.mp (mt hm.mpr hc)
    rw [show mask phase e c = 0 from ite_eq_right hc]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
variable [Finite σ] {e}

theorem bare_forks (hf : e.Fits c) (hz : c pin = 0) {n} (hn : 2 ≤ n) :
    Brazier.forks e c n = splits c n := by
  ext u
  rw [Brazier.mem_forks, and_iff_left_iff_imp]
  intro hu
  have h (i) : (e.legs (u i)).Nonempty := by
    by_contra! hi
    have e := (hf.mono (split_le hu i)).empty hi
    rw [Nat.eq_zero_of_le_zero ((split_le hu i pin).trans hz.le), zero_smul] at e
    exact (mem_splits.mp hu).2 i e
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp, h _, h _⟩

end

/-! ## Principal part -/

variable [Request] [Design] [Forecast] {f : Gateway} (w : Booth f)

def seedJet (s : Finset f.Leg) := plane (Tree.mom w.p s) (w.basket s)

def debt (s : Finset f.Leg) :=
  Tree.current w.p w.basket s - EE.symbol lamp lamp⁻¹ (Tree.mom w.p s) (w.basket s)

/-- We carry this much accuracy through the hard recursion. -/
abbrev precision (f : Gateway) := 0.16 * hurt f.c

/-- Inductive precision of a hard channel. -/
def Matches (s : Finset f.Leg) (m : KC) (z : Jet) : Prop :=
  Price 0 m ∧ ∃ y, Cone (hurt f.c) 0 (w.quick s) (Pit.back w.E) z y ∧
    Price (precision f) (w.pullJet y - m • w.basket s)

namespace Safe
variable {w} (hw : w.Safe)
include hw

theorem quick_price (s) : Price (-hurt f.c) (w.quick s) :=
  ((ExactPrice.mon _).ofK.price.smul (Price.sum (fun i _ => hw.r.apply i))).mono (by simp)

omit hw in
theorem quick_map (s) :
    w.drum⁻¹ • (w.jacᵀ *ᵥ w.quick s) = Tree.mom w.p s := by
  simp only [Tree.mom, p, quick, Matrix.mulVec_smul, smul_smul, drum,
    ← smul_sum, ← Matrix.mulVec_sum]
  rw [mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (ExactPrice.mon _).ofK.ne_zero, mul_one]

theorem match_count {s m z} (hz : w.Matches s m z) : Count (hurt f.c) 0 z :=
  let ⟨_, h, _⟩ := hz.2
  h.count (by linarith only [hw.hurt_pos]) (hw.quick_price _)

variable [SW.Theory] [Tree.Theory]

theorem match_of {s m z y a} (hm : Price 0 m)
    (hy : Cone (hurt f.c) a (w.quick s) (Pit.back w.E) z y)
    (he : Price (precision f) (w.pullJet y - m • w.basket s)) :
    w.Matches s m z := by
  have h₁ : Price 0 (m • w.basket s) := by simpa using hm.smul (hw.basket_price s)
  have h₂ : Price 0 (w.pullJet y) := by
    simpa using (he.mono (by unfold precision; linarith only [hw.hurt_pos])).add h₁
  exact ⟨hm, y, ⟨hy.slice, hw.slice_price hy.slice h₂, hy.error⟩, he⟩

theorem mask_tree [Finite σ] [MotionTheory] {e : Pattern f.register pin}
    (phase : f.Leg → KC) {c s} (hc : e.Fits c) (hs : e.legs c = s) (hne : s.Nonempty)
    {stop} (hst : c.size ≤ stop) :
    mask phase e c • w.debt s =
      mask phase e c • (∑ n ∈ Icc 2 stop, ∑ u ∈ Brazier.forks e c n,
        Bare.flat lamp (fun i => w.seedJet (e.legs (u i)))) := by
  by_cases hz : c pin = 0
  · congr 1
    have h := flat_tree e.tag hne w.p (Y := w.basket) ⟨hw.basket_ok.1,
      fun I _ => hw.basket_ok.2 I (subset_univ I)⟩
      (x := fun d => w.seedJet (e.legs d)) (fun I _ _ => by
        rw [← e.bill_zero, e.legs_bill]
        rfl)
    have eq : c = MI.mark (s.map e.tag) := by rw [← hs]; exact hc.bare hz
    rw [w.basket_base, ← eq] at h
    rw [debt, h, add_sub_cancel_left, show s.card = c.size by simp [eq]]
    unfold forge
    rw [split_more _ hst]
    exact sum_congr rfl fun n hn => by rw [bare_forks hc hz (mem_Icc.mp hn).1]
  rw [mask, ite_eq_right hz, zero_smul, zero_smul]

end Safe

omit [Request] [Design] [Forecast] in
theorem lamp_flat [SW.Theory] [MotionTheory] {n} {z y : Fin n → KM} {q}
    (hq : 0 ≤ q) (hy : ∀ i, Price 0 (y i)) (hd : ∀ i, Price q (z i - y i))
    {p : Fin n → Tree.V KC} (hp : ∀ i : Fin n, Price 0 (p i)) :
    Price q (Bare.flat lamp (fun i => plane (p i) (z i)) -
      Bare.flat lamp (fun i => plane (p i) (y i))) := by
  have hz i : Price 0 (z i) := by simpa using ((hd i).mono hq).add (hy i)
  have hp' i : Price (-0) (p i) := by simpa using hp i
  have hg : Ground 0 0 0 1 (constant lamp) := by
    constructor
    exact le_rfl
    exact lamp_metric
    exact Price.zero
    rw [neg_zero]; exact Price.one
    rw [neg_zero]; exact ⟨lamp_price, Price.zero, Price.zero⟩
    change Price (-0) (lamp : KM)⁻¹
    rw [neg_zero, lamp_inv]; exact lamp_price
  have h := Bare.principal hg (q := q) Price.zero (by
    change Count _ _ (constant lamp - constant lamp); rw [sub_self]; exact .nil)
    (fun i => count_plane (hp' i) (hz i)) (fun i => count_plane (hp' i) (hy i))
    (fun i => by rw [← map_sub, zero_add]; exact count_plane (hp' i) (hd i))
  simpa [Bare.flat, constant] using h

variable [Finite σ]
variable {w} {phase : f.Leg → KC} {b : Brazier f.register pin} {e : Pattern f.register pin}
  {d : MI σ}

namespace Form
variable [SW.Theory] [MotionTheory] (hw : w.Safe) (hf : w.Form phase b e d)
include hw hf

variable {n : ℕ} {s : Fin n → Finset f.Leg} {z : Fin n → Jet}

theorem normalized {y : Fin n → KM} (hy : ∀ i, (y i).IsSymm) :
    w.tray b.vol (b.vol • Bare.flat b.g.1 (fun i => plane (w.quick (s i)) (y i))) =
      Bare.flat lamp (fun i => plane (Tree.mom w.p (s i)) (w.pullJet (y i))) := by
  have h := pull_flat hf.solid.metric hw.jac_unit.ne_zero
    (inv_ne_zero hw.drum_exact.ne_zero) (fun i => w.quick (s i)) hy
  rw [hf.head, hw.pull] at h
  simp only [Safe.quick_map] at h
  rw [tray_apply, Matrix.mul_smul, Matrix.smul_mul, smul_smul, factor,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hf.vol.ne_zero, mul_one,
    ← inv_pow, ← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [hf.head]
  simp only [plane_apply]
  rw [← h, ← mul_assoc, ← mul_assoc, hw.left, one_mul, mul_assoc, ← Matrix.transpose_mul,
    hw.left, Matrix.transpose_one, mul_one]
  rfl
theorem vertex {y : Fin n → KM} {a} (ha : a ≤ 0)
    (ht : -0.02 * hurt f.c ≤ ∑ _i : Fin n, a)
    (hy : ∀ i, Cone (hurt f.c) a (w.quick (s i)) (Pit.back w.E) (z i) (y i)) :
    Price (precision f) (w.tray b.vol (b.V z) -
      Bare.flat lamp (fun i => plane (Tree.mom w.p (s i)) (w.pullJet (y i)))) := by
  have p i := hw.quick_price (s i)
  have h := Bare.principal hf.solid hf.cosmo hf.slow
    (fun i => (hy i).count (by linarith only [ha, hw.hurt_pos]) (p i))
    (fun i => count_plane (p i) (hy i).price)
    (fun i => (hy i).error.mono (by linarith only [ha]))
  have q := hw.tray_price hf.vol h
  rw [map_sub, hf.normalized hw (fun i => (hy i).slice.1)] at q
  exact q.mono (by unfold precision; linarith only [ht, hw.width])

variable [Theory]

theorem linear_error {s y z} (hy : Cone (hurt f.c) (-0.02 * hurt f.c)
      (w.quick s) (Pit.back w.E) z y) :
    Price (precision f) (w.tray b.vol (linear b.Λ b.vol b.g z) -
      EE.symbol lamp lamp⁻¹ (Tree.mom w.p s) (w.pullJet y)) := by
  have h := hf.vertex hw (by linarith only [hw.hurt_pos]) (by simp)
    (fun _ : Fin 1 => hy)
  simp only [plane_apply, Brazier.V, vertex_one _ _ hf.solid.metric] at h
  rwa [flat_one (a := w.pullJet y) lamp_metric _ (Safe.lift_slice hy.slice).1] at h
variable [Tree.Theory]

set_option backward.isDefEq.respectTransparency.types false in
theorem match_vertex {m : Fin n → KC} (hz : ∀ i, w.Matches (s i) (m i) (z i)) :
    Price (precision f) (w.tray b.vol (b.V z) -
      (∏ i, m i) • Bare.flat lamp (fun i => w.seedJet (s i))) := by
  choose y hy he using fun i => (hz i).2
  have h := hf.vertex hw le_rfl (by rw [sum_const_zero]; linarith only [hw.hurt_pos]) hy
  have h' := lamp_flat (by unfold precision; linarith only [hw.hurt_pos])
    (fun i => by simpa using (hz i).1.smul (hw.basket_price (s i))) he
    (fun i => hw.mom_price (s i))
  simp only [map_smul] at h'
  have e : Bare.flat lamp (fun i => m i • w.seedJet (s i)) =
      (∏ i, m i) • Bare.flat lamp (fun i => w.seedJet (s i)) :=
    by
      have eq := (vertexMap 0 1 (g := constant lamp) lamp_metric n).map_smul_univ
        m (fun i => w.seedJet (s i))
      simp only [vertexMap_apply] at eq
      exact eq
  rw [← e]
  simpa only [sub_add_sub_cancel, seedJet] using h.add h'

end Form

/-! ## Thin induction -/

namespace Form
variable [MotionTheory]
variable (hf : w.Form phase b e d)
include hf
variable {s : Finset f.Leg} {c : MI σ}

theorem soft_lens (hc : c ≤ d) (hs : e.legs c = ∅) :
    Count (hurt f.c) (0.7 * hurt f.c) (b.lens w.a w.τ ∅ c) := by
  rw [b.lens_eq, haul_empty]
  exact count_shift (hf.beta _) (fun _ hi => hf.soft (hi.le.trans hc) ((hi.legs e).trans hs))

theorem lens (hc : c ≤ d) (hs : e.legs c = s) (hs' : Thin s) (hn : s.Nonempty) :
    Cone (hurt f.c) (-0.02 * hurt f.c) (w.quick s) (Pit.back w.E)
      (b.lens w.a w.τ s c) (b.lens w.a w.τ s c).1 := by
  rw [b.lens_eq]
  let fst := LinearMap.fst KC KM ((Fin 4 → KM) × (Fin 4 → Fin 4 → KM))
  change Cone _ _ _ _ _ (fst _)
  rw [map_shift]
  refine shift_rel _ (Cone.soft Count.nil) Cone.add (fun h hc => h.smul hc) (hf.beta _) fun i hi => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hf.planes (hi.le.trans hc) ((hi.legs e).trans hs) hn hs'
  exact ⟨h₁, h₂, h₃⟩

omit [MotionTheory] in
theorem mask_price (c) : Price 0 (mask phase e c) := by
  unfold mask
  split
  · simpa using (Price.prod (s := e.legs c) fun i _ => (hf.exact_phase i).price)
  exact Price.zero

variable [Theory]

theorem balance (hc : c ≤ d) (hs : e.legs c = s) (hm : Middle s) :
    Balance (-1.5 * hurt f.c) (Pit.back w.E)
      (linear b.Λ b.vol b.g (b.lens w.a w.τ s c)) (b.focus e w.a w.τ c) := by
  rw [b.lens_eq, ← linearMap_apply, map_shift,
    (hf.has.mono hc).focus hf.warm hs hm.1.proper]
  exact shift_rel _ Balance.zero Balance.add (fun h hc => h.smul hc) (hf.beta _)
    (fun _ hi => hf.middle (hi.le.trans hc) ((hi.legs e).trans hs) hm)

end Form

namespace Form
variable [SW.Theory] [Theory] [MotionTheory] [Tree.Theory]
variable (hw : w.Safe) (hf : w.Form phase b e d)
include hw hf
variable {s : Finset f.Leg} {c : MI σ}

theorem focus_step (hc : c ≤ d) (hs : e.legs c = s) (hs' : s ≠ univ) (hn : s.Nonempty)
    (hi : ∀ c' < c, c' ≠ 0 → Thin (e.legs c') →
      w.Matches (e.legs c') (mask phase e c') (b.lens w.a w.τ (e.legs c') c')) :
    Price (precision f)
      (w.tray b.vol (b.focus e w.a w.τ c) - mask phase e c • w.debt s) := by
  have fit := hf.has.fit.mono hc
  have le : c.size ≤ b.stop := (MI.size_mono hc).trans hf.stop
  rw [hw.mask_tree phase fit hs hn le, Brazier.focus, map_sum, smul_sum, Brazier.range,
    ← sum_sub_distrib]
  refine Price.sum fun n h => ?_
  rw [Brazier.focusN, map_sum, smul_sum, ← sum_sub_distrib]
  refine Price.sum fun u hu => ?_
  obtain ⟨ha, hfork⟩ := Brazier.mem_forks.mp hu
  obtain ⟨hsum, hne⟩ := mem_splits.mp ha
  have chop := fit.chop hsum
  rw [hs] at chop
  rw [← mask_prod phase e fit hsum]
  exact hf.match_vertex hw fun i =>
    hi _ (split_lt ha (mem_Icc.mp h).1 i) (hne i)
      (thin_of_ssub hs' (chop.ssub_of_fork hfork i))

omit [Theory] in
theorem start (hc : c ≤ d) {i} (hs : e.legs c = {i}) :
    w.Matches {i} (mask phase e c) (b.lens w.a w.τ {i} c) := by
  apply hw.match_of (hf.mask_price _) (hf.lens hc hs (thin_singleton _) (singleton_nonempty _))
  have hx : Price (0.2 * hurt f.c)
      ((b.lens w.a w.τ {i} c).1 - mask phase e c • w.h i) := by
    rw [b.lens_eq, Brazier.beta_singleton, shift_zero, mask, hs, prod_singleton, ite_smul, zero_smul]
    exact hf.single hc hs
  have hp := hw.pullJet_price hx
  rw [map_sub, map_smul] at hp
  rw [basket_one]
  exact hp.mono (by unfold precision; linarith only [hw.width])

theorem step (hc : c ≤ d) (hs : e.legs c = s) (hm : Middle s)
    (hi : Price (precision f)
      (w.tray b.vol (b.focus e w.a w.τ c) - mask phase e c • w.debt s)) :
    w.Matches s (mask phase e c) (b.lens w.a w.τ s c) := by
  have h := hf.lens hc hs hm.1 hm.nonempty
  apply hw.match_of (hf.mask_price _) h
  obtain ⟨err, herr, he⟩ := hf.balance hc hs hm
  apply hw.recover (vol := b.vol) hm he
  · apply SW.Slice.sub _ ((hw.basket_slice hm).smul _)
    exact slice_smul (Safe.lift_slice h.slice) _
  have hp : Price (precision f) (w.tray b.vol err) :=
    (hw.tray_price hf.vol herr).mono (by unfold precision; linarith only [hw.width])
  rw [debt, hw.basket_solved hm.1, zero_sub, smul_neg] at hi
  rw [map_add, map_add, (EE.symbol_linear lamp lamp⁻¹ (Tree.mom w.p s)).map_sub,
    (EE.symbol_linear lamp lamp⁻¹ (Tree.mom w.p s)).map_smul]
  convert! (hf.linear_error hw h).add (hi.add hp) using 1
  abel

theorem matched (hc : c ≤ d) (hc' : c ≠ 0) (hs : Thin (e.legs c)) :
    w.Matches (e.legs c) (mask phase e c) (b.lens w.a w.τ (e.legs c) c) := by
  induction c using (measure (MI.size : MI σ → ℕ)).wf.induction with
  | h c ih =>
    by_cases h : e.legs c = ∅
    · rw [mask_empty phase e (hf.has.fit.mono hc) h hc', h]
      exact ⟨Price.zero, 0, Cone.soft ((hf.soft_lens hc h).mono (by linarith only [hw.hurt_pos])),
        by rw [map_zero, zero_smul, sub_self]; exact Price.zero⟩
    rcases hs.cases (nonempty_iff_ne_empty.mpr h) with ⟨i, e⟩ | hm
    · rw [e]
      exact hf.start hw hc e
    exact hf.step hw hc rfl hm (hf.focus_step hw hc rfl hs.proper hm.nonempty
      (fun _ lt => ih _ (MI.size_lt_size lt) (lt.le.trans hc)))

theorem price (h : e.legs d = s) (hs : Thin s) : Count (hurt f.c) 0 (b.fuel (w.ride s) d) := by
  by_cases hn : s = ∅
  · rw [hn, ride, haul_empty]
    exact (hf.soft le_rfl (h.trans hn)).mono (by linarith only [hw.hurt_pos])
  have hp (c) (hc : Under pin c d) : Count (hurt f.c) 0 (b.lens w.a w.τ s c) := by
    have e' := (hc.legs e).trans h
    have he : c ≠ 0 := by rintro rfl; rw [Pattern.legs_zero] at e'; exact hn e'.symm
    rw [← e']
    exact hw.match_count (hf.matched hw hc.le he (by rw [e']; exact hs))
  have hh := count_shift (hf.beta s).neg hp
  rw [b.lens_eq, ← shift_add, neg_add_cancel, shift_zero] at hh
  exact hh

/-! ## Reading the return -/

theorem read_focus (hc : c ≤ d) {i} (hs : e.legs c = {i}ᶜ) :
    Price (-1.87 * hurt f.c)
      (EE.pair (w.h i) (b.focus e w.a w.τ c) -
        w.factor b.vol * (mask phase e c * w.action)) := by
  have hn : ({i}ᶜ : Finset f.Leg).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (thin_singleton i).compl)
  have hp : ({i}ᶜ : Finset f.Leg) ≠ univ := by simp
  have h := price_pair (hw.hp_price i) (hf.focus_step hw hc hs hp hn
    (fun _ lt => hf.matched hw (lt.le.trans hc)))
  rw [zero_add, EE.pair_sub, EE.pair_smul, debt, basket_tip,
    (EE.symbol_linear _ _ _).map_zero, sub_zero] at h
  have h' := (hf.mask_price c).mul (hw.missing i)
  have hh := h.add (h'.mono (by unfold precision; linarith only [hw.hurt_pos]))
  rw [mul_sub, sub_add_sub_cancel] at hh
  rw [hw.pull_pair hf.vol, ← mul_sub]
  exact ((hw.factor_exact hf.vol).price.mul hh).mono (by unfold precision; linarith only [hw.width])

theorem result : w.Result phase b e d := by
  refine ⟨hf.price hw, ?_⟩
  intro s i hs hi
  have eq := hs.trans hi
  have h := price_shift_sub (hf.beta s).neg
    (d := d)
    (f := fun c => EE.pair (w.h i) (b.focus e w.a w.τ c))
    (g := fun c => w.factor b.vol * (mask phase e c * w.action))
    (fun c hc => hf.read_focus hw hc.le ((hc.legs e).trans eq))
  have g (c) (_ : Under pin c d) (hne : c pin ≠ 0) :
      w.factor b.vol * (mask phase e c * w.action) = 0 := by
    rw [mask, ite_eq_right hne, zero_mul, mul_zero]
  rw [shift_tip g, mask_bottom, smul_eq_mul, hs] at h
  rw [ride, hf.has.many_eq hf.warm hs (by simp [hi])]
  convert! h using 2
  · simp only [shift, EE.pair_sum, EE.pair_smul, smul_eq_mul]
  · simp only [amount, factor, drum, node, length, KC.ofK_mul]
    cases w.a <;> simp [orient] <;> ring

end Form

omit [Zoom] [Request] [Design] [Forecast] in
theorem boothTheory [Bare.Theory] [MotionTheory] [Tree.Theory] [SW.Theory] :
    BoothTheory where
  facts hw := hw.mirrored
  interaction hw h := h.result hw

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Stress.Booth.boothTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Booth
