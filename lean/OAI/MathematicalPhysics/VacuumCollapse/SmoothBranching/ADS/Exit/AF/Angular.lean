module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF.Model

/-!
# Round gauge and news for AF boxes

ADc1, ADd. Having identified the retarded-time calibration with
compact calibration on the full model (AF.Model), we show the round
gauge, the second-form formula for half-shear, and the news formula
by differentiation.

For shear, the cut derivative frame E in tractors has a corrected
angular derivative with trace-free part given by two matrices P,Q.
Pairing this identity with the transverse null direction to the cut
and comparing to the tractor formula for the derivative, one reads
off half-shear as P/s − Q with s the tick. Its u-derivative
simplifies to P.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter Cartan
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

/-! ## Null-cut frame algebra

We have n normal null (in fact c grad Ω, for c the round scale),
W angular columns, angular metric scaled by t (= c²), x unit.
-/

variable {x : V 3}

lemma ne_of_unit (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

lemma screen_unit (hx : rad x = 1) : screen x = 1 - Matrix.vecMulVec x x := by
  rw [screen, dir, hx, inv_one, one_smul]

lemma screen_trace (hx : rad x = 1) : (screen x).trace = 2 := by
  rw [screen_unit hx, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  change _ - x ⬝ᵥ x = _
  rw [← rad_sq, hx]
  norm_num

structure Bank (x : V 3) (t : ℝ) (g : Mat 4 4) (n : V 4) (W : Fin 3 → V 4) : Prop where
  unit : rad x = 1
  nz : t ≠ 0
  symm : g.IsSymm
  det : g.det ≠ 0
  nonzero : n ≠ 0
  null : bil g n n = 0
  orth (i) : bil g n (W i) = 0
  gram (i j) : t * bil g (W i) (W j) = screen x i j
  radial : ∑ i, x i • W i = 0

def Column (x : V 3) (t : ℝ) (n : V 4) (W : Fin 3 → V 4) (v y : V 4) : V 4 :=
  y 0 • (t⁻¹ • n) + (∑ i, sp y i • W i) - (x ⬝ᵥ sp y) • v

def Across (g : Mat 4 4) (n : V 4) (W : Fin 3 → V 4) (v : V 4) : Prop :=
  bil g v v = 0 ∧ (∀ i, bil g v (W i) = 0) ∧ bil g n v = 1

namespace Bank

variable {t : ℝ} {g : Mat 4 4} {n : V 4} {W : Fin 3 → V 4} {v y : V 4}

lemma linear : IsLinearMap ℝ (Column x t n W v) := by
  constructor
  · intro a b
    simp only [Column, Pi.add_apply, sp_add, dotProduct_add, add_smul, Finset.sum_add_distrib]
    abel
  · intro c a
    simp only [Column, Pi.smul_apply, sp_smul, dotProduct_smul, smul_sub, smul_add,
      Finset.smul_sum, smul_assoc]

variable (h : Bank x t g n W)
include h

lemma tangent {a : V 3} (ha : x ⬝ᵥ a = 0) (j) :
    t * bil g (∑ i, a i • W i) (W j) = a j := by
  simp only [bil_sum_left, Finset.mul_sum, bil_smul_left, mul_left_comm t, h.gram]
  simp only [screen_unit h.unit, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
    Matrix.one_apply, Matrix.vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul]
  change _ - (a ⬝ᵥ x) * x j = _
  rw [dotProduct_comm a x, ha]
  simp

lemma off (hv : bil g n v ≠ 0)
    (hn : bil g n (Column x t n W v y) = 0)
    (hw : ∀ i, bil g (Column x t n W v y) (W i) = 0) :
    sp y = 0 ∧ Column x t n W v y = y 0 • (t⁻¹ • n) := by
  simp only [Column, bil_sub_right, bil_add_right, bil_sum_right, bil_smul_right,
    h.null, h.orth, mul_zero, Finset.sum_const_zero, add_zero, zero_sub, neg_eq_zero,
    mul_eq_zero, or_iff_left hv] at hn
  simp only [Column, hn, zero_smul, sub_zero, bil_add_left, bil_smul_left, h.orth, mul_zero,
    zero_add] at hw
  have he : sp y = 0 := funext fun i => by rw [← h.tangent hn i, hw, mul_zero]; rfl
  exact ⟨he, by simp [Column, he]⟩

lemma rank (hv : bil g n v ≠ 0) : Function.Injective (Column x t n W v) := by
  apply (LinearMap.ker_eq_bot (f := linear.mk' _)).mp
  refine LinearMap.ker_eq_bot'.mpr ?_
  intro y hy
  change Column _ _ _ _ _ _ = 0 at hy
  obtain ⟨he, hf⟩ := h.off (y := y) hv (by rw [hy, bil_zero_right])
    (fun i => by rw [hy, bil_zero_left])
  rw [hf, smul_eq_zero, or_iff_left (smul_ne_zero (inv_ne_zero h.nz) h.nonzero)] at hy
  rw [← tx_sp y, he, hy]
  simp

lemma unique {w : V 4} (hv : Across g n W v) (hw : Across g n W w) : w = v := by
  have ne : bil g n v ≠ 0 := hv.2.2 ▸ one_ne_zero
  have onto : Function.Surjective (Column x t n W v) :=
    LinearMap.surjective_of_injective (f := linear.mk' _) (h.rank ne)
  obtain ⟨y, e⟩ := onto (w - v)
  have hf := (h.off (y := y) ne (by rw [e, bil_sub_right, hw.2.2, hv.2.2, sub_self])
    (fun i => by rw [e, bil_sub_left, hw.2.1, hv.2.1, sub_self])).2
  rw [e, smul_smul, sub_eq_iff_eq_add] at hf
  have hz := hw.1
  rw [hf] at hz
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, h.null, hv.1,
    bil_comm h.symm v n, hv.2.2] at hz
  rw [hf, show y 0 * t⁻¹ = 0 by linarith, zero_smul, zero_add]

lemma exists_across : ∃ v, Across g n W v := by
  obtain ⟨u, hu⟩ : ∃ u, bil g n u = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, bil g n v ≠ 0 := by
      by_contra! hn
      exact h.nonzero (ext_bil_left h.det (fun v => by rw [hn, bil_zero_left]))
    exact ⟨(bil g n v)⁻¹ • v, by rw [bil_smul_right, inv_mul_cancel₀ hv]⟩
  let a : V 3 := fun i => bil g u (W i)
  have ha : x ⬝ᵥ a = 0 := by
    have e := congrArg (bil g u) h.radial
    simp only [bil_sum_right, bil_smul_right, bil_zero_right] at e
    exact e
  let z := u - t • ∑ i, a i • W i
  have norm : bil g n z = 1 := by
    simp [z, bil_sub_right, bil_smul_right, bil_sum_right, h.orth, hu]
  have orth (j) : bil g z (W j) = 0 := by
    unfold z
    rw [bil_sub_left, bil_smul_left, h.tangent ha]
    exact sub_self _
  refine ⟨z - (bil g z z / 2) • n, ?_, fun j => ?_, ?_⟩ <;>
    simp only [bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right, bil_comm h.symm z n,
      norm, orth, h.orth, h.null] <;> ring

end Bank

/-! ## The columns at a finite retarded time -/

section
variable (m : Model) (u : ℝ) (x : V 3)

def W (i : Fin 3) := pd i.succ m.line.pos (slot m u x)
def normal := buoy m u x • m.f.grad (land m u x)

def Admissible :=
  Across (m.f.g (land m u x)) (normal m u x) (W m u x)

lemma slot_time : slot m u x 0 = m.sl.tick u := rfl
lemma slot_sp : sp (slot m u x) = x := sp_tx _ _

lemma land_smul {r : ℝ} (hr : 0 < r) : land m u (r • x) = land m u x := by
  unfold land slot
  rw [← stretch_tx, m.pos_stretch hr]

end

variable {m : Model} {u : ℝ} {k : ℕ∞ω} {b : Box} {v : V 4}

namespace Step

variable (h : Step m k u x)
include h

lemma reg : m.line.Regular m.f k (slot m u x) :=
  h.margin.regular (by rw [slot_sp]; exact h.ne) (le_trans (by decide) h.floor)

lemma diff_pos : DifferentiableAt ℝ m.line.pos (slot m u x) :=
  h.margin.cd_pos.differentiableAt h.low

lemma diff_lam : DifferentiableAt ℝ m.line.lam (slot m u x) :=
  h.margin.cd_lam.differentiableAt h.low

lemma sliced : Sliced (m.f.g (land m u x)) :=
  h.field.self_of_nhds.sliced

lemma pd_land (i) : pd i (land m u) x = W m u x i := pd_tx_right h.diff_pos i

lemma normal_pair (z) :
    bil (m.f.g (land m u x)) (normal m u x) z =
      buoy m u x * fderiv ℝ m.f.Ω (land m u x) z := by
  rw [normal, Rig.grad, bil_smul_left, Tide.grad_bil h.sliced]

lemma orth (i) : bil (m.f.g (land m u x)) (normal m u x) (W m u x i) = 0 := by
  have e := Lace.pair_dξ h.diff_lam h.margin.field.good_A i.succ 0
  rw [(match_zero ..).mp (h.laws.dξ_ang i), (match_zero ..).mp h.laws.dξ,
    pair_smul_left, (match_zero ..).mp (h.laws.gram.ev i), mul_zero] at e
  have z := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ h.margin.lam.ne')
  rw [bil_comm h.sliced.isSymm, normal, land, h.margin.grad, W, bil_smul_right,
    bil_smul_right, z, mul_zero, mul_zero]

lemma round (hx : rad x = 1) (i j) :
    buoy m u x ^ 2 * bil (m.f.g (land m u x)) (W m u x i) (W m u x j) = screen x i j := by
  rw [buoy, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h.pos.ne'),
    W, W, land, ← Lace.pair_dξ h.diff_lam h.margin.field.good_A,
    (match_zero ..).mp (h.laws.dξ_ang i), (match_zero ..).mp (h.laws.dξ_ang j),
    pair_smul_left, pair_smul_right, (match_zero ..).mp (h.laws.gram.ee i j),
    slot_time, slot_sp, hx, one_pow, div_one, ← mul_assoc, ← sq, mul_comm]

lemma radial : ∑ i, x i • W m u x i = 0 := by
  have hf : DifferentiableAt ℝ (land m u) x :=
    (h.land_cd.differentiableAt h.low).comp x
      ((differentiableAt_const u).prodMk differentiableAt_id)
  have dv : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have he : (fun r : ℝ => land m u x) =ᶠ[𝓝 1] fun r => land m u (r • x) :=
    (eventually_gt_nhds zero_lt_one).mono fun _ hr => (land_smul m u x hr).symm
  have d : HasDerivAt (land m u ∘ fun r : ℝ => r • x)
      (fderiv ℝ (land m u) x x) 1 :=
    HasFDerivAt.comp_hasDerivAt 1 (by simpa using hf.hasFDerivAt) dv
  have z := (d.congr_of_eventuallyEq he).unique (hasDerivAt_const ..)
  simpa only [fderiv_apply_eq_sum_pd, h.pd_land] using z

lemma bank (hx : rad x = 1) :
    Bank x (buoy m u x ^ 2) (m.f.g (land m u x)) (normal m u x) (W m u x) := by
  refine ⟨hx, pow_ne_zero _ h.buoy_pos.ne', h.sliced.isSymm, h.sliced.det_ne,
    ?_, ?_, h.orth, h.round hx, h.radial⟩ <;> rw [normal, land, h.margin.grad, slot_time]
  · exact smul_ne_zero h.buoy_pos.ne' (smul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr h.pos.ne') h.margin.lam.ne')
      (fun e => h.margin.past.ne (congrFun e 0)))
  · simp only [bil_smul_left, bil_smul_right, h.margin.null, mul_zero]

/-! The related track rank calculation is also used for quiet boxes,
at the arrivals of rays. -/

omit h in
lemma track_eq :
    m.track = Function.uncurry (land m) ∘ fun q => (q 0, sp q) := by
  funext q
  change m.track q = land _ _ _
  rw [← track_tx, tx_sp]

lemma track_cd : ContDiffAt ℝ k m.track (tx u x) := by
  rw [track_eq]
  exact ContDiffAt.comp (tx u x) (f := fun q : V 4 => (q 0, sp q))
    (g := Function.uncurry (land m))
    (by rw [tx_zero, sp_tx]; exact h.land_cd)
    ((contDiff_apply ℝ ℝ 0).contDiffAt.prodMk contDiff_sp.contDiffAt)

lemma track_time :
    pd 0 m.track (tx u x) = (buoy m u x)⁻¹ • m.f.grad (land m u x) := by
  have e := hasDerivAt_tx_left (h.track_cd.differentiableAt h.low)
  simp only [track_tx] at e
  exact e.unique h.land_deriv

lemma arrival (hx : rad x = 1) (hv : fderiv ℝ m.f.Ω (land m u x) v < 0) :
    bil (m.f.g (land m u x)) v (pd 0 m.track (tx u x)) < 0 ∧
    Function.Injective (fun y => fderiv ℝ m.track (tx u x) y - (x ⬝ᵥ sp y) • v) := by
  rw [h.track_time, bil_smul_right, Rig.grad, Tide.grad_bil_rev h.sliced]
  refine ⟨mul_neg_of_pos_of_neg (inv_pos.mpr h.buoy_pos) hv, ?_⟩
  have hv' : bil (m.f.g (land m u x)) (normal m u x) v ≠ 0 := by
    rw [h.normal_pair]
    exact mul_ne_zero h.buoy_pos.ne' hv.ne
  have pdW (i : Fin 3) : pd i.succ m.track (tx u x) = W m u x i := by
    rw [← pd_tx_right (h.track_cd.differentiableAt h.low)]
    simp only [track_tx, h.pd_land]
  refine Eq.mp (congrArg Function.Injective ?_) ((h.bank hx).rank hv')
  funext y
  rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ, Column, normal, smul_smul ((buoy m u x)^2)⁻¹,
    sq, mul_inv, inv_mul_cancel_right₀ h.buoy_pos.ne', h.track_time]
  simp only [pdW, sp_apply]

end Step

/-! ## Pairing with derivative of the solder

Along y (we will use lace pos), lift a tangent U. Pair its derivative
with a lifted tangent v.
-/

def solder (f : Rig) (p : V 4) : V 4 → V 6 :=
  evalOne (e (f.A p))

section

variable {f : Rig} {p c : V 4} {y U : V 4 → V 4}

lemma solder_X (hg : Good (f.A p)) (v) : pair (solder f p v) X = 0 :=
  (pair_comm ..).trans (hg.frame.eval v)

lemma solder_Y (hg : Good (f.A p)) (v) : pair (solder f p v) (Y (f.A p)) = 0 :=
  (pair_comm ..).trans (hg.basis.swap.eval v)

lemma solder_eq (f : Rig) (p v z) :
    pair (solder f p v) (solder f p z) = bil (f.g p) v z := Tide.pair_eval ..

variable [GeometryAPI]

lemma solder_e (ha : Regular f.A 1 p) (hk : K f.A p = 0) (i j) :
    pair (solder f p v) (D f.A (fun q => e (f.A q) j) p i) =
      bil (f.g p) v (fun a => Coord.christ f.g p a i j) := by
  rw [D_e_of_K ha hk, pair_sub_right, pair_sub_right, pair_smul_right, pair_smul_right,
    solder_X ha.good, solder_Y ha.good, mul_zero, mul_zero, sub_zero, sub_zero, toMetric_A]
  exact solder_eq ..

lemma pair_deriv_solder (ha : Regular f.A 1 (y c)) (hk : K f.A (y c) = 0)
    (dy : DifferentiableAt ℝ y c) (du : DifferentiableAt ℝ U c) (i) :
    pair (solder f (y c) v) (D (pullback f.A y) (fun z => solder f (y z) (U z)) c i) =
      bil (f.g (y c)) v (Coord.along f.g y U c i) := by
  have de (j) : DifferentiableAt ℝ (fun q => e (f.A q) j) (y c) :=
    (contDiffAt_pi.mp (cd_e ha.cd) j).differentiableAt one_ne_zero
  have dej j := (de j).comp c dy
  have duj := differentiableAt_pi.mp du
  change pair _ (D _ (fun z => ∑ j, U z j • ((fun q => e (f.A q) j) ∘ y) z) _ _) = _
  rw [D_sum (fun j _ => (duj j).fun_smul (dej j))]
  simp only [D_smul (duj _) (dej _), D_pullback dy (de _), pd_apply du, Finset.sum_add_distrib]
  rw [pair_add_right, Coord.along, bil_add_right]
  refine congrArg₂ _ (solder_eq ..) ?_
  have e : Coord.christApply f.g (y c) (pd i y c) (U c) =
      ∑ j, U c j • ∑ l, pd i y c l • (fun a => Coord.christ f.g (y c) a l j) := by
    ext a
    simp only [Coord.christApply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [e]
  simp only [evalOne, pair_sum_right, pair_smul_right, solder_e ha hk,
    bil_sum_right, bil_smul_right]
  rfl

lemma solder_angular {B R : V 4 → ℝ}
    (ha : Regular f.A 1 (y c)) (hk : K f.A (y c) = 0)
    (cy : ContDiffAt ℝ 1 y c) (cu : ContDiffAt ℝ 1 U c)
    (db : DifferentiableAt ℝ B c) (dr : DifferentiableAt ℝ R c)
    {i} (oi : bil (f.g (y c)) v (pd i y c) = 0) (ou : bil (f.g (y c)) v (U c) = 0) :
    pair (solder f (y c) v)
      (D (pullback f.A y) (fun d => B d • X + R d • solder f (y d) (U d)) c i)
    = R c * bil (f.g (y c)) v (Coord.along f.g y U c i) := by
  have d : DifferentiableAt ℝ (fun d => solder f (y d) (U d)) c :=
    (cd_evalOne (cd_e (ha.cd.comp c cy)) cu).differentiableAt one_ne_zero
  have ex : e (pullback f.A y c) i = solder f (y c) (pd i y c) := by
    rw [solder, evalOne_e]
    rfl
  rw [D_add (db.fun_smul (differentiableAt_const _)) (dr.fun_smul d),
    D_smul db (differentiableAt_const _), D_smul dr d, D_X, ex]
  simp only [pair_add_right, pair_smul_right, solder_X ha.good, solder_eq,
    oi, ou, mul_zero, zero_add]
  rw [pair_deriv_solder ha hk (cy.differentiableAt one_ne_zero)
    (cu.differentiableAt one_ne_zero)]

end

/-! ## Reading off half-shear -/

def rise (m : Model) (c : V 4) := m.line.lam c / c 0
def shiftX (m : Model) (j : Fin 3) (c : V 4) := pd j.succ m.line.lam c / c 0

def eForm (m : Model) (j : Fin 3) (c : V 4) :=
  shiftX m j c • X + rise m c • solder m.f (m.line.pos c) (pd j.succ m.line.pos c)

def lift (m : Model) (u : ℝ) (x : V 3) (v : V 4) :=
  buoy m u x • solder m.f (land m u x) v

namespace Step
variable (h : Step m k u x)
include h

lemma e_eq (j) :
    m.line.E m.f (slot m u x) j = eForm m j (slot m u x) := by
  have e := (match_zero ..).mp (h.laws.dξ_ang j)
  apply smul_right_injective _ h.pos.ne'
  dsimp only
  rw [← slot_time m u x, ← e, Lace.A, D_ξ _ h.diff_lam,
    eForm, smul_add, shiftX, rise, smul_smul, smul_smul, slot_time,
    mul_div_cancel₀ _ h.pos.ne', mul_div_cancel₀ _ h.pos.ne']
  rfl

lemma lift_X : pair (lift m u x v) X = 0 := by
  rw [lift, pair_smul_left, solder_X h.field.self_of_nhds.good_A, mul_zero]

variable (hv : Admissible m u x v)
include hv

lemma lift_E (j) : pair (lift m u x v) (m.line.E m.f (slot m u x) j) = 0 := by
  rw [h.e_eq, eForm, pair_add_right, pair_smul_right, h.lift_X, mul_zero, zero_add,
    pair_smul_right, lift, land, pair_smul_left, solder_eq, ← land, ← W, hv.2.1,
    mul_zero, mul_zero]

lemma lift_I : pair (lift m u x v) (m.line.I m.f (slot m u x)) = 1 := by
  have e := hv.2.2
  rw [h.normal_pair, Tide.dΩ h.field.self_of_nhds h.low] at e
  rw [lift, pair_smul_left, pair_comm]
  exact e

lemma lift_vel :
    pair (lift m u x v) (m.line.vel (slot m u x)) = -(m.sl.tick u)⁻¹ := by
  have e := congrArg (pair (lift m u x v)) ((match_zero ..).mp h.laws.ξ)
  rw [pair_add_right, h.lift_I hv, pair_smul_right, Lace.ξ, pair_smul_right,
    h.lift_X, mul_zero, slot_time] at e
  apply mul_left_cancel₀ h.pos.ne'
  rw [mul_neg, mul_inv_cancel₀ h.pos.ne']
  exact eq_neg_of_add_eq_zero_right e.symm

lemma lift_eq (hx : rad x = 1) (i j) :
    pair (lift m u x v) (D (m.line.A m.f) (fun d => m.line.E m.f d j) (slot m u x) i.succ) +
      screen x i j * pair (lift m u x v) (m.line.N m.f (slot m u x)) =
      -(m.line.sigma m.f (slot m u x) i j) := by
  have e := congrArg (pair (lift m u x v)) ((match_zero ..).mp (h.laws.tf i j))
  simp only [Lace.TF, Lace.J, slot_sp, hx, one_pow, one_smul, pair_add_right, pair_smul_right,
    h.lift_E hv, h.lift_I hv, h.lift_vel hv, mul_zero, add_zero] at e
  rw [e, Lace.sigma, Matrix.sub_apply, Matrix.smul_apply, slot_time, smul_eq_mul]
  ring

end Step

lemma half_shear_algebra (hx : rad x = 1) {B S : Mat 3 3} {t y : ℝ}
    (trace : S.trace = 0)
    (eq : ∀ i j, -(t * B i j) + screen x i j * y = -(S i j)) :
    (2 * t) • (B - (B.trace / 2) • screen x) = (2 : ℝ) • S := by
  have e : t • B = S + y • screen x := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    linarith [eq i j]
  have tr := congrArg Matrix.trace e
  simp only [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, screen_trace hx, trace] at tr
  rw [mul_smul, smul_sub t, smul_smul t, e, show t * (B.trace / 2) = y by linarith,
    add_sub_cancel_right]

structure Patch (b : Box) (m : Model) (k : ℕ∞ω) (u : ℝ) (x : V 3) : Prop
    extends Synced b m k u x where
  ev : ∀ᶠ z in 𝓝 (u, x), Synced b m k z.1 z.2

namespace Patch
variable (h : Patch b m k u x)
include h

lemma eventually : ∀ᶠ z in 𝓝 (u, x), Patch b m k z.1 z.2 :=
  (eventually_eventually_nhds.mpr h.ev).mono fun _ e => ⟨e.self_of_nhds, e⟩

lemma near : ∀ᶠ y in 𝓝 x, Synced b m k u y :=
  (continuousAt_const.prodMk continuousAt_id).eventually h.ev

lemma cut_eq : b.cut u =ᶠ[𝓝 x] land m u :=
  h.near.mono fun _ hy => hy.cut

lemma pd_cut (i) : pd i (b.cut u) x = W m u x i :=
  h.cut_eq.pd_eq.trans (h.pd_land i)

lemma round_metric (hx : rad x = 1) :
    b.scale u x ^ 2 • Coord.pullback (b.cut u) b.c.g x = 1 - Matrix.vecMulVec x x := by
  ext i j
  rw [Matrix.smul_apply, Coord.pullback, pull_apply, ← screen_unit hx]
  change _ * bil _ (pd _ _ _) (pd _ _ _) = _
  rw [h.pd_cut, h.pd_cut, h.cut, h.scale, ← h.metric.self_of_nhds]
  exact h.round hx i j

lemma admissible :
    b.IsTransverse u x v ↔ Admissible m u x v := by
  simp only [Box.IsTransverse, h.cut, h.scale, h.pd_cut, ← h.metric.self_of_nhds, ← h.Ω,
    ← h.normal_pair]
  rfl

lemma transverse (hx : rad x = 1) : Admissible m u x (b.transverse u x) := by
  obtain ⟨_, hv⟩ := (h.bank hx).exists_across
  exact h.admissible.mp (Classical.epsilon_spec ⟨_, h.admissible.mpr hv⟩)

lemma transverse_iff (hx : rad x = 1) :
    b.IsTransverse u x v ↔ v = b.transverse u x := by
  rw [h.admissible]
  exact ⟨(h.bank hx).unique (h.transverse hx), fun e => e.symm ▸ h.transverse hx⟩

lemma e_eq (j) : (fun d => m.line.E m.f d j) =ᶠ[𝓝 (slot m u x)] eForm m j := by
  have ct : Tendsto (fun d : V 4 => (m.sl.ret (d 0), sp d)) (𝓝 (slot m u x)) (𝓝 (u, x)) := by
    have cr : ContinuousAt m.sl.ret (slot m u x 0) :=
      (m.sl.cd_ret (k := 0) h.pos.ne').continuousAt
    have e := (cr.comp (f := fun d : V 4 => d 0) (continuous_apply 0).continuousAt).prodMk
      continuous_sp.continuousAt
    rw [ContinuousAt, Function.comp_apply, slot_time, slot_sp, m.sl.ret_tick] at e
    exact e
  filter_upwards [ct.eventually h.ev] with d hd
  have e := hd.e_eq j
  rwa [slot, m.sl.tick_ret, tx_sp] at e

lemma two : 2 ≤ k := le_trans (by decide) h.floor

lemma second_eq (i j) :
    Coord.second b.c.g (b.cut u) x v i j =
      -bil (m.f.g (land m u x)) v
        (Coord.acc m.f.g m.line.pos (slot m u x) i.succ j.succ) := by
  have eq : pd j (b.cut u) =ᶠ[𝓝 x] fun y => W m u y j :=
    (h.cut_eq.pd j).trans (h.near.mono fun _ hy => hy.pd_land j)
  have der := (h.margin.cd_pos.pd (m := 1) j.succ h.two).differentiableAt one_ne_zero
  have second := eq.pd_eq.trans (pd_tx_right der i)
  rw [Coord.second, Matrix.of_apply, Coord.acc, Coord.along, h.cut, h.pd_cut,
    h.pd_cut, second, ← Coord.christApply_congr h.metric, ← h.metric.self_of_nhds]
  rfl

variable [GeometryAPI] [CEFE.BridgeAPI]

lemma second (hv : Admissible m u x v) (i j) :
    pair (lift m u x v) (D (m.line.A m.f) (fun d => m.line.E m.f d j) (slot m u x) i.succ) =
      -(b.scale u x ^ 2 * Coord.second b.c.g (b.cut u) x v i j) := by
  rw [D_congr rfl (h.e_eq j), lift, pair_smul_left, h.second_eq, h.scale,
    mul_neg, neg_neg, sq, mul_assoc]
  have one : 1 ≤ k := le_trans (by decide) h.floor
  have ha : Regular m.f.A 1 (m.line.pos (slot m u x)) := (regA h.field).of_le one
  have hk := (cartan_vac h.margin.field h.low).normal.k
  have t : ContDiffAt ℝ 1 (fun d : V 4 => d 0) (slot m u x) :=
    (contDiff_apply ℝ ℝ 0).contDiffAt
  have nz : (fun d : V 4 => d 0) (slot m u x) ≠ 0 := h.pos.ne'
  have dr : DifferentiableAt ℝ (rise m) (slot m u x) :=
    ((h.margin.cd_lam.of_le one).div t (by exact nz)).differentiableAt one_ne_zero
  have db : DifferentiableAt ℝ (shiftX m j) (slot m u x) :=
    ((h.margin.cd_lam.pd (m := 1) j.succ h.two).div t (by exact nz)).differentiableAt one_ne_zero
  exact congrArg (_ * ·) (solder_angular ha hk (h.margin.cd_pos.of_le one)
    (h.margin.cd_pos.pd j.succ h.two) db dr (hv.2.1 i) (hv.2.1 j))

lemma shear (hx : rad x = 1) :
    let B := Coord.second b.c.g (b.cut u) x (b.transverse u x)
    (2 * b.scale u x ^ 2) • (B - (B.trace / 2) • (1 - Matrix.vecMulVec x x)) =
      (2 : ℝ) • m.line.sigma m.f (slot m u x) := by
  dsimp only
  rw [← screen_unit hx]
  have hv := h.transverse hx
  refine half_shear_algebra hx ?_ (fun i j => (h.second hv i j ▸ h.lift_eq hv hx i j))
  rw [Lace.sigma, Matrix.trace_sub, Matrix.trace_smul, (match_zero ..).mp h.laws.stfP.trace,
    (match_zero ..).mp h.laws.stfQ.trace, smul_zero, sub_zero]

end Patch

/-! ## Differentiating gives P -/

section

variable (m : Model)

def dial (z : V 4) := slot m (z 0) (sp z)
def half (z : V 4) := m.line.sigma m.f (dial m z)
def signal (z : V 4) := m.line.P m.f (dial m z)

lemma dial_tx (u x) : dial m (tx u x) = slot m u x := by
  rw [dial, tx_zero, sp_tx]

end

lemma tendsto_label : Tendsto (fun z : V 4 => (z 0, sp z)) (𝓝 (tx u x)) (𝓝 (u, x)) := by
  have e := ((continuous_apply 0).prodMk continuous_sp).continuousAt (x := tx u x)
  rwa [ContinuousAt, tx_zero, sp_tx] at e

namespace Step
variable (h : Step m k u x) {j : ℕ∞ω}
include h

lemma dial_cd (j : ℕ∞ω) : ContDiffAt ℝ j (dial m) (tx u x) :=
  (((m.sl.cd_tick (u := (tx u x) 0) h.time).comp (tx u x)
    (contDiff_apply ℝ ℝ 0).contDiffAt).tx contDiff_sp.contDiffAt)

lemma cd_half (cost : j + 2 ≤ k) : ContDiffAt ℝ j (half m) (tx u x) := by
  refine ContDiffAt.comp (tx u x) (g := m.line.sigma m.f) ?_ (h.dial_cd j)
  rw [dial_tx]
  exact h.reg.cd_sigma cost h.pos.ne'

lemma pd_half : pd 0 (half m) (tx u x) = signal m (tx u x) := by
  have tick := m.sl.deriv_tick h.time
  have low : 1 + 2 ≤ k := le_trans (by decide) h.floor
  have dp := (hasDerivAt_tx_left ((h.reg.cd_P low).differentiableAt one_ne_zero)).scomp u tick
  have dq := (hasDerivAt_tx_left ((h.reg.cd_Q low).differentiableAt one_ne_zero)).scomp u tick
  have dr : HasDerivAt (fun v => (m.sl.tick v)⁻¹) 1 u := by
    simp only [Sleeve.tick, inv_inv]
    exact ((hasDerivAt_id' u).sub_const _).add_const _
  have news := (match_zero ..).mp h.laws.news
  rw [slot_time, slot] at news
  rw [news] at dp
  apply (hasDerivAt_tx_left ((h.cd_half low).differentiableAt one_ne_zero)).unique
  simp only [half, signal, dial_tx, Lace.sigma, slot_time]
  refine ((dr.smul dp).sub dq).congr_deriv ?_
  rw [one_smul, smul_comm (-(m.sl.tick u ^ 2)), inv_smul_smul₀ h.pos.ne', add_sub_cancel_left]
  rfl

end Step

/-! ## The news germ through both ends -/

lemma Day.smul (d : Day m u x) {r : ℝ} (hr : 0 < r) : Day m u (r • x) :=
  ⟨smul_ne_zero hr.ne' d.ne, d.early, fun hw => by rw [m.late_smul hr]; exact d.late hw⟩

lemma Day.dir (d : Day m u x) : Day m u (dir x) :=
  d.smul (inv_pos.mpr (rad_pos_iff.mpr d.ne))

lemma initial_still [FrameAPI]
    (hm : m.Valid k) (hc : m.Coast k) (floor : 32 ≤ k) (hx : x ≠ 0) :
    ∀ᶠ c in 𝓝 (slot m m.sl.early x), m.line.sigma m.f c = 0 ∧ m.line.P m.f c = 0 := by
  rw [slot, Sleeve.tick_early]
  have hf : tx 1 x ∈ m.Face := Model.face_tx.mpr ⟨hx, (hc.edge_lt hx).le, le_rfl⟩
  have sleeve := hm.sleeve hx
  refine FrameAPI.still hm floor _ hf ?_ ?_
  · rw [Sleeve.Active, sp_tx, tx_zero]
    refine ⟨hx, zero_lt_one, fun t ht => ?_⟩
    rw [Set.uIcc_self, Set.mem_singleton_iff] at ht
    rw [ht, Sleeve.ret_one]
    have mem := hc.mem hf
    rw [Model.pos_one] at mem
    have ex := sleeve.self_of_nhds.1.cd_map.continuousAt.eventually (hm.exact_ mem)
    exact (sleeve.mono (fun _ h => h.1)).and ex
  · rw [sp_tx, tx_zero, Sleeve.ret_one]
    exact sleeve.mono (fun _ h => h.2)

lemma shear_curr [GeometryAPI] [CEFE.BridgeAPI] {z : V 4} (hx : sp z ≠ 0)
    (h : Patch b m k (z 0) (dir (sp z))) (hu : b.early ≤ z 0) :
    b.shear z = (2 : ℝ) • half m z := by
  have e : m.line.sigma m.f (slot m (z 0) (dir (sp z))) = half m z := by
    rw [dir, slot, ← stretch_tx]
    exact m.f.sigma_stretch _ (inv_pos.mpr (rad_pos_iff.mpr hx)) _
  simp only [Box.shear, ite_eq_right hu.not_gt, h.shear (rad_dir hx), e]

lemma shear_old (b : Box) {z : V 4} (hu : z 0 < b.early) : b.shear z = 0 := by
  simp [Box.shear, hu]

lemma before_zero (b : Box) (hu : u < b.early) : b.shear =ᶠ[𝓝 (tx u x)] 0 :=
  have e : ∀ᶠ z in 𝓝 (tx u x), z 0 < b.early :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hu)
  e.mono fun _ => shear_old b

variable {Q : Bool}

namespace Portrait

variable [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI] (h : Portrait b Q k)
include h

lemma patch (d : Day (full b Q) u x) : Patch b (full b Q) k u x :=
  ⟨h.one d, h.synced d⟩

lemma initial (hx : x ≠ 0) : half (full b Q) =ᶠ[𝓝 (tx b.early x)] 0 := by
  have ct := ((h.one (Day.first h.coast hx)).dial_cd k).continuousAt
  rw [ContinuousAt, dial_tx] at ct
  exact (ct.eventually (initial_still h.model h.coast h.floor hx)).mono fun _ e => e.1

lemma shear (d : Day (full b Q) u x) :
    b.shear =ᶠ[𝓝 (tx u x)] (2 : ℝ) • half (full b Q) := by
  have ne : ∀ᶠ z in 𝓝 (tx u x), sp z ≠ 0 :=
    continuous_sp.continuousAt.eventually_ne (by rw [sp_tx]; exact d.ne)
  have ct : Tendsto (fun z : V 4 => (z 0, dir (sp z))) (𝓝 (tx u x)) (𝓝 (u, dir x)) :=
    (continuousAt_fst.prodMk ((contDiffAt_dir (k := 0) d.ne).continuousAt.comp
      continuousAt_snd)).tendsto.comp tendsto_label
  have old : ∀ᶠ z in 𝓝 (tx u x), z 0 < b.early → half (full b Q) z = 0 := by
    rcases (show b.early ≤ u from d.early).eq_or_lt with rfl | hu
    · exact (h.initial d.ne).mono fun _ e _ => e
    · have e : ∀ᶠ z in 𝓝 (tx u x), b.early < z 0 :=
        (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hu)
      exact e.mono fun _ hz hu => (hu.not_gt hz).elim
  filter_upwards [ne, ct.eventually (h.patch d.dir).eventually, old] with z hx patch past
  rcases lt_or_ge (z 0) b.early with hu | hu
  · rw [shear_old b hu, Pi.smul_apply, past hu, smul_zero]
  · exact shear_curr hx patch hu

lemma news (d : Day (full b Q) u x) :
    b.news =ᶠ[𝓝 (tx u x)] (2 : ℝ) • signal (full b Q) := by
  refine ((h.shear d).pd 0).trans ?_
  filter_upwards [tendsto_label.eventually (h.synced d)] with z hz
  have e := hz.pd_half
  rw [tx_sp] at e
  rw [pd_const_smul, e]
  rfl

lemma news_zero (hx : x ≠ 0) (hu : u ≤ b.early) :
    b.news =ᶠ[𝓝 (tx u x)] 0 := by
  have e : b.shear =ᶠ[𝓝 (tx u x)] 0 := by
    rcases hu.eq_or_lt with rfl | hu
    · refine (h.shear (Day.first h.coast hx)).trans ?_
      filter_upwards [h.initial hx] with z hz
      rw [Pi.smul_apply, hz, Pi.zero_apply, smul_zero]
    exact before_zero b hu
  exact (e.pd 0).trans (.of_forall fun _ => pd_const _)

/-! ## Calibration -/

lemma stf (hx : x ≠ 0) (hu : u < b.early ∨ b.Runs u x) :
    (b.news (tx u x)).IsSymm ∧ (b.news (tx u x)).trace = 0 ∧ b.news (tx u x) *ᵥ x = 0 := by
  rcases hu with old | r
  · rw [(h.news_zero hx old.le).eq_of_nhds, Pi.zero_apply]
    simp [Matrix.IsSymm]
  have d := h.day hx r
  rw [(h.news d).eq_of_nhds, Pi.smul_apply, signal, dial_tx]
  have e := (h.one d).laws.stfP
  rw [slot_sp] at e
  simp [Matrix.IsSymm, (match_zero ..).mp e.symm, (match_zero ..).mp e.trace,
    (match_zero ..).mp e.radial, Matrix.smul_mulVec]

variable {j : ℕ∞ω}

lemma regularity (cost : j + 3 ≤ k) (hx : x ≠ 0) (hu : u < b.early ∨ b.Runs u x) :
    ContDiffAt ℝ (j + 1) b.shear (tx u x) ∧ ContDiffAt ℝ j b.news (tx u x) := by
  suffices cd : ContDiffAt ℝ (j + 1) b.shear (tx u x) from ⟨cd, cd.pd _ le_rfl⟩
  rcases hu with old | r
  · exact contDiffAt_const.congr_of_eventuallyEq (before_zero b old)
  have d := h.day hx r
  have cd := (h.one d).cd_half (j := j + 1) (by rw [add_assoc]; exact cost)
  exact (contDiffAt_const.smul cd).congr_of_eventuallyEq (h.shear d)

lemma calibration (cost : j + 3 ≤ k) : b.Calibration j where
  onScri := h.regular
  cover := h.cover
  unique := h.unique
  cut_cd hx r := (h.cut_cd hx r).of_le (le_self_add.trans cost)
  round hx r := (h.patch (h.day (ne_of_unit hx) r)).round_metric hx
  transverse_iff hx r := (h.patch (h.day (ne_of_unit hx) r)).transverse_iff hx
  regularity := h.regularity cost
  news_stf := h.stf
  news_zero hx hu := (h.news_zero hx hu).eq_of_nhds

end Portrait

lemma Portrait.window_calibration [CoastAPI] [FrameAPI] [GeometryAPI] [CEFE.BridgeAPI]
    (h : Portrait b false k) {j} (cost : j + 3 ≤ k) :
    b.WindowCalibration j where
  toCalibration := h.calibration cost
  final_cd hx := (h.final_cd hx).of_le (le_self_add.trans cost)
  early_lt_final := h.early_lt_final
  runs_iff := h.runs_window
  top_iff hx r := by rw [h.final_eq hx]; exact h.top_iff hx r
  news_cd {u x} hx hu :=
    (h.regularity cost hx (by
      rcases lt_or_ge u b.early with old | late
      · exact .inl old
      · exact .inr ((h.runs_window hx).mpr ⟨late, hu⟩))).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.AF
