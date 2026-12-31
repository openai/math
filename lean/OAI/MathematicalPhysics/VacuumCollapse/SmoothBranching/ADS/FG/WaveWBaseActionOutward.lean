module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseActionFGTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSurface

/-!
# The outer boundary term

Transport to FG coordinates and calculate the area and the
boundary variation on the surfaces of constant radius,
including the area counterterm. We use exact radial gauge.

Also some general notation for working in the collar (not
necessarily at the wall). See `FG.Panel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section

noncomputable section

open Collar Cal Filter Ext WAction
open scoped Matrix

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Regular patch of the collar chart. First coordinate
`y`; last three coordinates the centered-position variable
whose norm encodes time. -/
structure Panel (x : V4 F) : Prop where
  abs : |x 0| < 2
  tail_ne : tail x ≠ 0

variable [Streets F] [Spots F F] [City F] [Laws F F] [Collar.Theory]

omit [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F] [Collar.Theory] in
lemma panel_put {y : F} {w : V3 F} (hy : |y| < 2) (hw : w ⬝ᵥ w = 1) : Panel (put y w) :=
  ⟨hy, by rw [tail_put]; exact wall_ne hw⟩

namespace Panel

variable {x : V4 F} (q : Panel x) (t : F)
include q

omit [Collar.Theory] in
lemma eventually : ∀ᶠ u in hood x, Panel u :=
  (((nice_proj 0).tendsto.eventually (abs_eventually q.abs)).and (near_tail q.tail_ne)).mono
    fun _ h => ⟨h.1, h.2⟩

lemma unit_dot : unit (tail x) ⬝ᵥ unit (tail x) = 1 := dot_unit q.tail_ne

lemma rel : co (x 0) * z (col t x) = x 0 := z_pt q.abs q.unit_dot _

lemma jac : Jac (col t) x = jacCol x := jac_col t q.abs q.tail_ne

lemma pos : 0 < (Jac (col t) x).det := by
  rw [q.jac]
  exact det_jacCol_pos q.abs q.tail_ne

lemma chart : EE.Spot.IsChartAt (col t) x :=
  ⟨nice_col _ q.abs q.tail_ne, (q.pos _).ne'⟩

lemma tendsto : Tendsto (col t) (hood x) (hood (col t x)) := tendsto_hood (q.chart t).nice

lemma src : tail (col t x) ≠ 0 := by
  rw [col, pt, tail_put]
  exact smul_ne_zero (rad_pos q.abs).ne' (wall_ne q.unit_dot)

lemma dir : dr (col t x) = put 0 (unit (tail x)) := by
  rw [dr, col, pt, tail_put, unit_smul (rad_pos q.abs), unit_eq q.unit_dot]

lemma dr_pull :
    (Jac (col t) x)ᵀ *ᵥ dr (col t x) = put (slope (x 0)) 0 := by
  rw [q.jac, q.dir, jacCol, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, frame,
    block_transpose, block_mulVec, border_transpose, border, block_mulVec]
  simp [proj, nn, Matrix.smul_mulVec, Matrix.transpose_vecMulVec,
    Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, smul_dotProduct, q.unit_dot]

variable {E : Type} [Field E] [Algebra F E]

lemma pull_collar (k : Disk F E) :
    pull (col t) (fun y => co (y 0)) k x = collar k t x := by
  rw [pull, collar, ← q.jac t]
  rfl

lemma collar_border {k : Disk F E} (hr : Radial k (col t x)) (hs : (k (col t x)).IsSymm) :
    collar k t x = border (tg (collar k t x)) := by
  have h := Radial.pack_border hr q.abs q.unit_dot hs
  rw [← put_tail x, collar_put, h]
  dsimp only
  rw [border_mul, border_mul, tg_border]

lemma pull_phys (k : Disk F E) :
    EE.Spot.pull (col t) (phys z k) x = (x 0 ^ 2)⁻¹ • collar k t x := by
  have e : (x 0 ^ 2)⁻¹ * co (x 0) ^ 2 = (z (col t x) ^ 2)⁻¹ := by
    conv => lhs; lhs; rw [← q.rel t]
    rw [mul_pow, mul_inv, mul_right_comm,
      inv_mul_cancel₀ (pow_ne_zero _ (co_pos _).ne'), one_mul]
  rw [← q.pull_collar, pull, EE.Spot.pull, EE.pull, phys, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, e]
  rfl

end Panel

lemma nice_dr {x : V4 F} (hx : tail x ≠ 0) : niceV dr x :=
  nice_put (nice_const 0) ((nice_unit hx).comp nice_tail)

lemma D_radius_tail {x : V4 F} (hx : tail x ≠ 0) (i : Fin 4) :
    D i (fun y => radius (tail y)) x = dr x i := by
  rw [D_comp (nice_radius hx) nice_tail]
  simp only [D_radius hx]
  cases i using Fin.cases <;>
    simp [dr, put_succ, tail, D_proj, Ne.symm (Fin.succ_ne_zero _)]

lemma closed_dr {x : V4 F} (hx : tail x ≠ 0) : (Jac dr x).IsSymm := by
  have a := (nice_radius hx).comp nice_tail
  have e (i j : Fin 4) : D i (D j (fun y => radius (tail y))) x = Jac dr x j i :=
    D_congr (a.diff j) ((near_tail hx).mono fun _ hy => D_radius_tail hy j) i
  ext i j
  rw [Matrix.transpose_apply, ← e, ← e, D_comm a]

omit [Collar.Theory] in
lemma niceAt_put_left (w : V3 F) (y : F) : niceAtV (fun r => put r w) y :=
  nice_put (nice_proj ()) (niceV.const _)

omit [Collar.Theory] in
lemma dot_put_left {E : Type} [Field E] [Algebra F E] [Spots F E] [Laws F E]
    {y : F} {w : V3 F} {f : V4 F → E} (hf : nice f (put y w)) :
    dot (fun r => f (put r w)) y = D 0 f (put y w) := by
  rw [dot_compV hf (niceAt_put_left w y), Fin.sum_univ_succ]
  simp [put_succ, dot_id, dot_const]

/-! ## Surface in the collar -/

namespace Outer

open WAction.Skin

structure Surface (F : Type) [Field F] [LinearOrder F] [Spots F F] [Streets F] where
  k : Disk F F
  y : F
  t : F
  w : V3 F
  pos : 0 < y
  lt : y < 2
  unit : w ⬝ᵥ w = 1
  metric : EE.Spot.IsMetricAt k (pt y t w)
  radial : ∀ᶠ q in hood (pt y t w), Radial k q

namespace Surface

variable (s : Surface F)

/-- Center in collar coordinates. -/
def x := put s.y s.w

def g := phys z s.k

def G := EE.Spot.pull (col s.t) s.g

def b := gamma s.k s.y s.t s.w

/-- y derivative of the tangential block. -/
def b' := dotM (fun r => gamma s.k r s.t s.w) s.y

/-- Pulled-back conormal. -/
def η (q : V4 F) := (Jac (col s.t) q)ᵀ *ᵥ dr (col s.t q)

omit [City F] [Laws F F] [Collar.Theory] in
lemma abs : |s.y| < 2 := by rw [abs_of_pos s.pos]; exact s.lt

omit [City F] [Laws F F] [Collar.Theory] in
lemma panel : Panel s.x := panel_put s.abs s.unit

lemma col_x : col s.t s.x = pt s.y s.t s.w := col_put s.unit ..

lemma η_x : s.η s.x = put (slope s.y) 0 := s.panel.dr_pull s.t

lemma g_metric : EE.Spot.IsMetricAt s.g (col s.t s.x) := by
  have hn : z (pt s.y s.t s.w) ≠ 0 := right_ne_zero_of_mul
    (show co s.y * z (pt s.y s.t s.w) ≠ 0 from
      (z_pt s.abs s.unit s.t).symm ▸ s.pos.ne')
  rw [g, phys_scale, s.col_x]
  exact s.metric.scale (nice_z _) hn

lemma G_metric : EE.Spot.IsMetricAt s.G s.x :=
  s.g_metric.pull (s.panel.chart _)

lemma b_det : s.b.det ≠ 0 :=
  ((hood_self s.radial).det_gamma_ne s.abs s.unit).mpr s.metric.det_ne

lemma G_x : s.G s.x = (s.y ^ 2)⁻¹ • border s.b := by
  rw [G, g, s.panel.pull_phys, x, collar_center s.unit,
    (hood_self s.radial).pack_border s.abs s.unit s.metric.isMetric.isSymm]
  rfl

lemma G_inv : (s.G s.x)⁻¹ = s.y ^ 2 • border s.b⁻¹ := by
  have d : IsUnit (border s.b).det := by rw [det_border]; exact s.b_det.isUnit
  rw [s.G_x, EE.smul_inv_eq (inv_mul_cancel₀ (pow_ne_zero _ s.pos.ne')) d, border_inv s.b_det]

lemma vol :
    EE.Spot.vol s.G s.x = rt s.b.det / s.y^4 := by
  rw [EE.Spot.vol, s.G_x, Matrix.det_smul, Fintype.card_fin, det_border, rt_mul,
    ← inv_pow, pow_right_comm, inv_pow, rt_sq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos s.pos _)), div_eq_mul_inv, mul_comm]

lemma w_x : Skin.w s.G s.η s.x = s.y^2 • put (slope s.y) 0 := by
  rw [Skin.w, s.G_inv, s.η_x, Matrix.smul_mulVec, border, block_mulVec]
  simp

lemma lsq_x : lsq s.G s.η s.x = (s.y * slope s.y)^2 := by
  rw [lsq, s.w_x, s.η_x, dotProduct_smul, dot_put, zero_dotProduct, add_zero,
    smul_eq_mul, mul_pow, ← sq]

lemma len : unitLen s.G s.η s.x = -(s.y * slope s.y) := by
  rw [unitLen, s.lsq_x, rt_sq_abs,
    abs_of_neg (mul_neg_of_pos_of_neg s.pos (slope_neg s.abs))]

lemma area_x :
    Skin.area (EE.Spot.vol s.G) s.G s.η s.x = -slope s.y * (rt s.b.det / s.y^3) := by
  rw [Skin.area, s.vol, s.len]
  have h := s.pos.ne'
  field_simp

lemma tangent_x :
    tangent s.G s.η s.x = s.y^2 • block 0 0 0 s.b⁻¹ := by
  rw [tangent, s.G_inv, s.lsq_x, s.w_x]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.vecMulVec_apply, border, block_succ, put_succ]
  have h := s.pos.ne'
  have p := (slope_neg s.abs).ne
  field_simp
  ring

lemma dm_zero (p : Fin 4) (i : Fin 3) :
    EE.Spot.dm s.G s.x p i.succ 0 = 0 := by
  refine (D_congr (s.G_metric.nice i.succ 0) ?_ _).trans (D_const _ 0)
  have e := (s.panel.tendsto s.t).eventually
    (s.col_x.symm ▸ (s.radial.and s.metric.eventually))
  filter_upwards [s.panel.eventually, e] with q pq h
  rw [G, g, pq.pull_phys, pq.collar_border _ h.1 h.2.isMetric.isSymm]
  simp [border, block_succ]

lemma dm_tg (i j : Fin 3) :
    s.y^2 * EE.Spot.dm s.G s.x 0 i.succ j.succ =
      s.b' i j - 2 / s.y * s.b i j := by
  have n := (s.G_metric.nice i.succ j.succ).compAt (niceAt_put_left s.w s.y)
  have m := (niceAt.id.pow 2).mul n
  have e : dot (fun r => r^2 * s.G (put r s.w) i.succ j.succ) s.y = s.b' i j := by
    refine dot_congr (g := fun r => gamma s.k r s.t s.w i j) m ?_
    filter_upwards [abs_eventually s.abs, niceAt.id.eventually_ne s.pos.ne'] with r hr hn
    rw [G, g, (panel_put hr s.unit).pull_phys, put_zero, collar_center s.unit,
      Matrix.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hn)]
    rfl
  rw [dot_mul (niceAt.id.pow _) n, dot_put_left (s.G_metric.nice ..), dot_pow niceAt.id, dot_id] at e
  rw [eq_sub_iff_add_eq', ← e, ← x, s.G_x]
  refine congrArg₂ (· + ·) ?_ rfl
  simp [border, block_succ, put_succ]
  have h := s.pos.ne'
  field_simp

lemma second_tg :
    tg (second s.G s.η s.x) =
      (slope s.y / 2) • (s.b' - (2 / s.y) • s.b) := by
  have v (p) (i : Fin 3) : EE.Spot.dv s.η s.x p i.succ = 0 := by
    refine (D_congr (nice_const 0) ?_ _).symm.trans (D_const ..)
    filter_upwards [s.panel.eventually] with q h
    rw [η, h.dr_pull, put_succ, Pi.zero_apply]
  ext i j
  rw [tg, Matrix.submatrix_apply, second, Matrix.of_apply, EE.Spot.nablaCov, EE.nablaCov,
    v, Fin.sum_univ_succ, s.η_x]
  simp only [put_zero, put_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [EE.Spot.christ, EE.christ, Fin.sum_univ_succ, s.G_inv, s.dm_zero, s.dm_zero]
  simp only [border, Matrix.smul_apply, smul_eq_mul, block_zero, put_zero, put_succ,
    Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Matrix.sub_apply, ← s.dm_tg, EE.half, map_inv₀, map_ofNat]
  ring

section

omit [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F] [City F] [Laws F F]
  [Collar.Theory]

lemma block_pair (d : M3 F) (A : M4 F) :
    EE.pair (block 0 0 0 d) A = EE.pair d (tg A) := by
  simp [EE.pair, tg, Fin.sum_univ_succ (n := 3), block_succ, put_succ]

lemma block_sandwich (d : M3 F) (A : M4 F) :
    block 0 0 0 d * A * block 0 0 0 d = block 0 0 0 (d * tg A * d) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply, tg, Fin.sum_univ_succ (n := 3), block_succ, put_succ]

end

omit [Laws F F] [Collar.Theory] in
lemma b_symm : s.b.IsSymm :=
  have e := box_symm (y := s.y) (w := s.w) s.metric.isMetric.isSymm
  Matrix.ext fun i j => e.apply i.succ j.succ

lemma b_pair : EE.pair s.b⁻¹ s.b = 3 := by
  rw [EE.pair_eq_trace_of_isSymm s.b_symm.inv,
    Matrix.nonsing_inv_mul _ s.b_det.isUnit]
  simp

lemma local_mom (A : M4 F) :
    EE.pair (Skin.mom (EE.Spot.vol s.G) s.G s.η s.x) A +
        8 * (Skin.area (EE.Spot.vol s.G) s.G s.η s.x / 2 *
          EE.pair (tangent s.G s.η s.x) A) =
      slope s.y * rt s.b.det * EE.pair (stress s.b s.b') (tg A) := by
  rw [Skin.mom, meanNum, s.area_x, s.vol, s.tangent_x, stress, EE.raise]
  simp only [Matrix.mul_smul, Matrix.smul_mul, EE.smul_pair, EE.pair_smul,
    block_sandwich, block_pair, s.second_tg, mul_sub, sub_mul, EE.pair_sub, EE.sub_pair,
    s.b_pair, Matrix.nonsing_inv_mul _ s.b_det.isUnit, one_mul]
  have h := s.pos.ne'
  field_simp
  ring

variable [EE.Theory]

lemma good : Good s.g dr (col s.t s.x) where
  metric := s.g_metric
  nice := nice_dr (s.panel.src _)
  closed := (near_tail (s.panel.src _)).mono fun _ h => closed_dr h
  nonnull := by
    let A := Jac (col s.t) s.x
    have e : A * (s.G s.x)⁻¹ * Aᵀ = (s.g (col s.t s.x))⁻¹ :=
      (s.panel.chart _).inv_pull s.g_metric
    have l : lsq s.G s.η s.x ≠ 0 := by
      rw [s.lsq_x]
      exact pow_ne_zero _ (mul_ne_zero s.pos.ne' (slope_neg s.abs).ne)
    rw [lsq, Skin.w, ← e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact l

variable [WAction.Skin.Theory]

lemma cov : Covariance s.g s.G dr s.η s.x (col s.t s.x) (Jac (col s.t) s.x) 1 1 := by
  have h := s.panel.chart s.t
  have n : niceV s.η s.x := h.nice.jac.transpose.mulVec (s.good.nice.comp h.nice)
  refine covariance s.good n h.nice h.det_ne zero_lt_one zero_lt_one
    (Eventually.of_forall fun y => ?_) ⟨?_, fun hv hw => ?_⟩
  · rw [one_pow, one_smul]
    rfl
  · rw [one_smul]
    rfl
  · rw [one_mul]
    rfl

theorem result : Outer s.k s.y s.t s.w := by
  have d : |(Jac (col s.t) s.x).det| = -slope s.y * rad s.y ^ 2 := by
    have q : Jac (col s.t) s.x = frame s.y s.w := jac_col_put s.abs s.unit s.t
    rw [abs_of_pos (s.panel.pos _), q, det_frame _ s.unit]
  have sn := neg_ne_zero.mpr (slope_neg s.abs).ne
  have ea := s.cov.area_eq
  have em := s.cov.mom_eq
  have ep := s.cov.tangent_eq
  simp only [d, one_pow, mul_one, div_one, inv_one, one_smul] at ea em ep
  constructor
  · exact s.col_x ▸ s.good
  · rw [← s.col_x]
    rw [s.area_x, mul_assoc] at ea
    exact mul_left_cancel₀ sn ea.symm
  · intro h
    rw [← s.col_x]
    let L := Jac (col s.t) s.x
    let h0 := phys z h (col s.t s.x)
    have he : tg (Lᵀ * h0 * L) = (s.y ^ 2)⁻¹ • gamma h s.y s.t s.w := by
      change tg (EE.Spot.pull (col s.t) (phys z h) s.x) = _
      rw [s.panel.pull_phys, x, collar_center s.unit]
      rfl
    have e := s.local_mom (Lᵀ * h0 * L)
    rw [he, EE.pair_smul, ← pair_push, ← pair_push, em, ep, ea, EE.smul_pair] at e
    dsimp only [dArea]
    dsimp only [h0, g, b, b'] at e
    exact mul_left_cancel₀ sn (Eq.trans (by ring) (e.trans (by ring)))

end Surface
end Outer

theorem outer_formula [EE.Theory] [WAction.Skin.Theory] {k : Disk F F} {y t : F} {w : V3 F}
    (hy : 0 < y) (hy' : y < 2) (hw : w ⬝ᵥ w = 1)
    (hk : EE.Spot.IsMetricAt k (pt y t w))
    (rk : ∀ᶠ q in hood (pt y t w), Radial k q) :
    Outer k y t w :=
  Outer.Surface.result ⟨k, y, t, w, hy, hy', hw, hk, rk⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
