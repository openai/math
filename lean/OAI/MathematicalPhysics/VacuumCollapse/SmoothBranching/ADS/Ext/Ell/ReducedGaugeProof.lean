module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Trace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp

/-!
# Reduced equations: proofs of the local identities
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

noncomputable section

section
namespace Reduced
open scoped PlainSimp TensorRing.Gen

open Filter Cal
open EE (half)
open EE.Spot
open DeT
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F] [City F]
variable [Field E] [Algebra ℚ E] [Algebra F E] [Spots F E] [Laws F E]
variable {g b h : (ι → F) → Matrix ι ι E} {v : (ι → F) → ι → E}
variable {μ : (ι → F) → E} {x : ι → F}

/-! ## Gauge contraction -/

omit [Algebra F E] [Laws F E] in
theorem w_eq (hg : IsMetricAt g x) (hb : IsMetricAt b x) :
    w g b x = wForm (ms g x) (ms b x) := by
  funext i
  plain simp only [w, Matrix.mulVec, dotProduct, trace, Pi.sub_apply, wForm, ms, gauge,
    Matrix.sub_apply, gamma, christ, EE.christ, half]
  tensor_ring! over ℚ [hg.isMetric.mul_inv', hg.isSymm.apply, hg.isMetric.inv_isSymm.apply,
    hb.isMetric.mul_inv', hb.isSymm.apply]

theorem w_nice (hg : IsMetricAt g x) (hb : IsMetricAt b x) :
    niceV (w g b) x :=
  hg.nice.mulVec (fun i => nice_sum fun j => nice_sum fun k =>
    (hg.nice.inv hg.det_ne j k).mul ((hg.nice_christ i j k).sub (hb.nice_christ i j k)))

omit [Algebra ℚ E] [City F] [IsStrictOrderedRing F] [LinearOrder F] in
theorem D_inv (hg : IsMetricAt g x) (i j k : ι) :
    D i (fun y => (g y)⁻¹ j k) x = EE.linInv (g x)⁻¹ (dm g x i) j k := by
  rw [← dm_inv hg.nice hg.det_ne]; rfl

theorem bGauge_eq [EE.Theory] (hg : IsMetricAt g x) (hh : IsSymmAt h x) :
    bGauge g h x = bForm (ms g x) (ms h x) := by
  rw [hg.bGauge_eq hh.nice]
  funext i
  plain simp only [Pi.sub_apply, Pi.smul_apply, ds, EE.pair]
  simp (maxDischargeDepth := 10) only [implies_true, D_sum, D_mul, nice_sum, Laws.mul,
    hg.nice.inv hg.det_ne _ _, hh.nice _ _,
    D_inv hg]
  simp only [← dm_apply h x]
  plain simp only [divCov, EE.divCov, EE.nabla, Matrix.of_apply, christ, bForm, ms, gauge,
    gamma, EE.christ, EE.linInv, EE.raise, Matrix.neg_apply, Matrix.mul_apply, half]
  have s (i j k : ι) : dm g x i j k = dm g x i k j := (hg.jet.d_symm i).apply k j
  tensor_ring! over ℚ [s, hg.isMetric.inv_isSymm.apply, hh.jet.isSymm.apply]

theorem bGauge_trace [EE.Theory] (hg : IsMetricAt g x) (hh : IsSymmAt h x) :
    bGauge g h x = g x *ᵥ trace (g x)⁻¹ (linChrist g h x) := by
  rw [bGauge_eq hg hh, bForm_trace hg hh]

/-! ## Principal part on the metric -/

/-- Principal part of the derivative of a gauge. -/
def gaugeTop (u : Matrix ι ι E) (H : ι → ι → Matrix ι ι E) (i j : ι) :=
  ∑ a, ∑ c, u a c * (H i a c j - half * H i j a c)

def sTop (u : Matrix ι ι E) (H : ι → ι → Matrix ι ι E) :=
  Matrix.of fun i j => half * (gaugeTop u H i j + gaugeTop u H j i)

theorem dv_gauge (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hh : niceM h x) :
    dv (fun y => gauge (g y)⁻¹ (christ b y) (h y) (dm h y)) x =
      gaugeD (g x)⁻¹ (dm g x) (christ b x) (dChrist b x) (h x) (dm h x) +
      gaugeTop (g x)⁻¹ (ddm h x) := by
  funext i j
  simp only [dv_apply, gauge]
  simp (maxDischargeDepth := 12) only [D_sum, D_mul, D_sub, implies_true, nice_sum, Laws.mul,
    Spots.nice.sub, nice_const, hg.nice.inv hg.det_ne _ _, hb.nice_christ, hh _ _,
    nice_dm hh _ _ _, D_const, D_inv hg, hb.D_christ]
  plain simp only [Pi.add_apply, gaugeD, gaugeTop, gauge, ddm_apply, dm_apply]
  tensor_ring! over ℚ

theorem linRicci_top (hg : IsMetricAt g x) (hh : IsSymmAt h x)
    (H : ι → ι → Matrix ι ι E) :
    EE.linRicci (g x)⁻¹ (dm g x) H 0 0 (ddm h x) =
      sTop (g x)⁻¹ (ddm h x) - (half : E) • tr (g x)⁻¹ (ddm h x) := by
  rw [EE.linRicci_dd]
  ext i j
  plain simp only [EE.contract, Matrix.of_apply, EE.curl, EE.christ, Matrix.sub_apply,
    Matrix.smul_apply, tr, Matrix.sum_apply, sTop, gaugeTop, half]
  have s (i j k l : ι) := (hh.jet.dd_symm i j).apply k l
  have c (i j k l : ι) : ddm h x i j k l = ddm h x j i k l := by rw [hh.jet.comm]
  tensor_ring! over ℚ [hg.isMetric.inv_isSymm.apply, s, c]

theorem symD_gauge (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hh : niceM h x)
    (hv : niceV v x)
    (e : v =ᶠ[hood x] fun y => gauge (g y)⁻¹ (christ b y) (h y) (dm h y)) :
    symD g v x = sGauge (g x) (dm g x) (ms b x) (h x) (dm h x) + sTop (g x)⁻¹ (ddm h x) := by
  change sym (christ g x) (v x) (dv v x) = _
  rw [dv_congr hv e, dv_gauge hg hb hh, hood_self e]
  ext
  plain simp only [sGauge, ms, gamma, dGamma, christ, dChrist, Matrix.add_apply, sym, sTop,
    Matrix.of_apply, EE.nablaCov, Pi.add_apply]
  tensor_ring! over ℚ

theorem Lich_eq [EE.Theory] (hg : IsMetricAt g x) (hh : IsSymmAt h x) :
    Lich g h x = (-2 : E) • (linRicci g h x - symD g (bGauge g h) x) := by
  have e : linRicci g h x =
      EE.linRicci (g x)⁻¹ (dm g x) (ddm g x) (h x) (dm h x) 0 +
      EE.linRicci (g x)⁻¹ (dm g x) (ddm g x) 0 0 (ddm h x) := by
    rw [← (EE.linRicci_linear ..).add, add_zero, add_zero, zero_add]
    rfl
  rw [e, linRicci_top hg hh, symD_gauge hg hg hh.nice (hg.nice_bGauge hh.nice) ?_]
  · ext
    plain simp only [Lich, waveForm, waveLower, ms, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, half]
    tensor_ring! over ℚ
  · filter_upwards [hg.eventually, hh.eventually] with _ a c
    exact bGauge_eq a c

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem symD_sub (g : (ι → F) → Matrix ι ι E) {u} (hu : niceV u x) (hv : niceV v x) :
    symD g (u - v) x = symD g u x - symD g v x := by
  ext
  have e : dv (u - v) x = _ := dv_sub hu hv
  plain simp only [symD, Matrix.sub_apply, Matrix.of_apply, nablaCov, EE.nablaCov, e,
    Pi.sub_apply]
  tensor_ring over ℚ

theorem red_eq (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hv : niceV v x) :
    red g b v x = redForm (ms g x) (ms b x) + symForm (ms g x) (vs v x) := by
  have hh : IsSymmAt (fun y => g y - b y) x := ⟨hg.nice.sub hb.nice, by
    filter_upwards [hg.eventually, hb.eventually] with _ a c
    exact a.isSymm.sub c.isSymm⟩
  have e := EE.ricci_dd_add (g x)⁻¹ (dm g x) (ddm b x) (ddm (fun y => g y - b y) x)
  rw [linRicci_top hg hh, ddm_sub hg.nice hb.nice, add_sub_cancel] at e
  have hw := w_nice hg hb
  rw [red, symD_sub g hw hv, sub_sub_eq_add_sub, add_sub_right_comm]
  change _ = _ + symD g v x
  rw [symD_gauge hg hb hh.nice hw ?_, add_left_inj]
  · rw [ricci, e, dm_sub hg.nice hb.nice, ddm_sub hg.nice hb.nice]
    have et : tr (g x)⁻¹ (ddm g x - ddm b x) =
        tr (g x)⁻¹ (ddm g x) - tr (g x)⁻¹ (ddm b x) := by
      simp only [tr, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [et, smul_sub]
    simp only [redForm, redLower, ms]
    abel
  · filter_upwards [hg.eventually, hb.eventually] with _ a c
    rw [w_eq a c, dm_sub a.nice c.nice]
    rfl

/-! ## Regularity and density -/

theorem symD_nice (hg : IsMetricAt g x) (hv : niceV v x) :
    IsSymmAt (symD g v) x :=
  ⟨fun i j => (nice_const _).mul ((hg.nice_nablaCov hv i j).add (hg.nice_nablaCov hv j i)),
    Eventually.of_forall fun y => by
      ext
      simp only [symD, Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm]⟩

theorem red_nice (hg : IsMetricAt g x) (hb : IsMetricAt b x) (hv : niceV v x) :
    IsSymmAt (red g b v) x := by
  have s : IsSymmAt (symD g (w g b - v)) x := symD_nice hg ((w_nice hg hb).sub hv)
  refine ⟨hg.nice_ricci.sub s.nice, ?_⟩
  filter_upwards [hg.eventually, s.eventually_isSymm] with y a c
  have r : (ricci g y).IsSymm := a.jet.ricci_isSymm a.isMetric.inv_isSymm
  exact r.sub c

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Algebra F E] [Laws F E] in
theorem redDen_eq (Λ : E) :
    redDen Λ μ g b v x = (2 * μ x) •
      EE.raise (g x)⁻¹ (EE.rev (g x) (g x)⁻¹ (red g b v x) + Λ • g x) := by
  rw [red, EE.rev_sub, sub_add_eq_add_sub, EE.raise_sub, smul_sub,
    redDen, gaugeDen, sub_left_inj, density, EE.density, EE.einstein, sub_smul,
    ← add_sub_assoc, add_sub_right_comm]
  rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_rev (hg : IsMetricAt g x) (hh : niceM h x) :
    niceM (fun y => EE.rev (g y) (g y)⁻¹ (h y)) x :=
  hh.sub (hg.nice.smul ((nice_const _).mul (nice_sum fun i => nice_sum fun j =>
    (hg.nice.inv hg.det_ne i j).mul (hh i j))))

theorem redDen_nice (hg : IsMetricAt g x) (Λ : E) (hμ : nice μ x)
    (hb : IsMetricAt b x) (hv : niceV v x) :
    IsSymmAt (redDen Λ μ g b v) x := by
  have s := red_nice hg hb hv
  have e : redDen Λ μ g b v = _ := funext fun _ => redDen_eq Λ
  rw [e]
  constructor
  · have t := (nice_rev hg s.nice).add (hg.nice.smul (nice_const Λ))
    have u := hg.nice.inv hg.det_ne
    exact ((u.mul t).mul u).smul ((nice_const _).mul hμ)
  · filter_upwards [hg.eventually, s.eventually_isSymm] with y a r
    exact (EE.raise_isSymm a.isMetric.inv_isSymm
      ((EE.rev_isSymm a.isSymm _ r).add (a.isSymm.smul Λ))).smul _

theorem Lich_nice [EE.Theory] (hg : IsMetricAt g x) (hh : IsSymmAt h x) :
    IsSymmAt (Lich g h) x := by
  have s := symD_nice hg (hg.nice_bGauge hh.nice)
  have n := ((hg.nice_linRicci hh.nice).sub s.nice).smul (nice_const (-2 : E))
  refine IsSymmAt.congr ⟨n, ?_⟩ ?_
  · filter_upwards [hg.eventually, hh.eventually, s.eventually_isSymm] with y a c t
    have r : (linRicci g h y).IsSymm := a.jet.linRicci_isSymm a.isMetric.inv_isSymm c.jet
    exact (r.sub t).smul _
  · filter_upwards [hg.eventually, hh.eventually] with y a c
    exact (Lich_eq a c).symm

/-! ## The gauge operator on one-forms -/

theorem dm_symD (hg : IsMetricAt g x) (hv : niceV v x) :
    dm (symD g v) x = symDiff (christ g x) (dChrist g x) (v x) (dv v x) +
      fun i => Matrix.of fun j k => half * ((vs v x).2.2 i j k + (vs v x).2.2 i k j) := by
  ext
  simp only [dm_apply, symD, Matrix.of_apply, nablaCov, EE.nablaCov]
  simp (maxDischargeDepth := 10) only [D_mul, D_add, D_sub, D_sum, implies_true, Laws.mul,
    Laws.add, Spots.nice.sub, nice_sum, nice_const, nice_dv hv _ _, hv _, hg.nice_christ,
    hg.D_christ, D_const]
  plain simp only [Pi.add_apply, symDiff, Matrix.add_apply, sym, Matrix.of_apply, EE.nablaCov,
    Pi.zero_apply, vs, dv_apply]
  tensor_ring! over ℚ

variable [EE.Theory]

theorem Vect_eq (hg : IsMetricAt g x) (hv : niceV v x) :
    Vect g v x = (2 : E) • bGauge g (symD g v) x := by
  have s (i j k : ι) : (vs v x).2.2 i j k = (vs v x).2.2 j i k := D_comm (hv k) i j
  rw [bGauge_eq hg (symD_nice hg hv)]
  let l := symDiff (christ g x) (dChrist g x) (v x) (dv v x)
  let h := symD g v x
  change tr (g x)⁻¹ (vs v x).2.2 + (2 : E) • gauge (g x)⁻¹ (christ g x) h l =
    _ • gauge (g x)⁻¹ (christ g x) h (dm (symD g v) x)
  have e : dm (symD g v) x = l + _ := dm_symD hg hv
  rw [e]
  funext
  plain simp only [Pi.add_apply, Pi.smul_apply, tr, Finset.sum_apply, gauge, Matrix.add_apply,
    Matrix.of_apply, half]
  tensor_ring! over ℚ [s, hg.isMetric.inv_isSymm.apply]

theorem Vect_nice (hg : IsMetricAt g x) (hv : niceV v x) :
    niceV (Vect g v) x := by
  have n := (hg.nice_bGauge (symD_nice hg hv).nice).smul (nice_const (2 : E))
  refine n.congr ?_
  filter_upwards [hg.eventually, hv.eventually] with y a c
  exact (Vect_eq a c).symm

theorem Vect_wave (hg : IsMetricAt g x) (hv : niceV v x) :
    Vect g v x = waveCov g v x + ricci g x *ᵥ ((g x)⁻¹ *ᵥ v x) := by
  have e : deform g v = fun y => (2 : E) • symD g v y := by
    ext
    simp only [deform, symD, Matrix.of_apply, Matrix.smul_apply, half]
    tensor_ring! over ℚ
  rw [Vect_eq hg hv, ← hg.bGauge_deform hv, e, bGauge, bGauge]
  simp only [EE.rev_smul]
  exact ((divCov_linear g).smul _ (nice_rev hg (symD_nice hg hv).nice)).symm

theorem gauge_div (hg : IsMetricAt g x) (hμ : IsVolumeAt g μ x) (hv : niceV v x) :
    divDen g (gaugeDen μ g v) x = μ x • ((g x)⁻¹ *ᵥ Vect g v x) := by
  let t y := EE.rev (g y) (g y)⁻¹ (symD g v y)
  have ht : niceM t x := nice_rev hg (symD_nice hg hv).nice
  have e : gaugeDen μ g v = fun y => μ y • EE.raise (g y)⁻¹ ((2 : E) • t y) := by
    funext y
    rw [gaugeDen, EE.raise_smul, smul_smul, mul_comm (μ y)]
  rw [e, hg.divDen_raise hμ (ht.smul (nice_const (2 : E))),
    (divCov_linear g).smul _ ht, Vect_eq hg hv]
  rfl

/-! ## Constraint propagation -/

theorem app_eq (hg : IsMetricAt g x) (hh : IsSymmAt h x) (h0 : ricci g x = 0) :
    linEinstein 0 g h x - EE.rev (g x) (g x)⁻¹ (symD g (bGauge g h) x) =
      (-half : E) • EE.rev (g x) (g x)⁻¹ (Lich g h x) := by
  rw [Lich_eq hg hh, EE.rev_smul, smul_smul, neg_mul_neg,
    mul_comm half, EE.two_mul_half, one_smul, EE.rev_sub, sub_left_inj]
  unfold ricci at h0
  rw [linEinstein, EE.linEinstein, EE.scalar, EE.linScalar, h0, EE.pair_zero,
    EE.pair_zero, mul_zero, sub_self, zero_smul, add_zero, add_zero]
  rfl

public theorem div_lin_vac (hg : IsMetricAt g x) (hh : IsSymmAt h x) (h0 : ricci g =ᶠ[hood x] 0) :
    divCov g (linEinstein 0 g h) x = 0 := by
  have e : einstein 0 g =ᶠ[hood x] fun _ => 0 := by
    filter_upwards [h0] with y hy
    change EE.ricci _ _ _ = 0 at hy
    rw [einstein, EE.einstein, EE.scalar, hy, EE.pair_zero, mul_zero, sub_self,
      zero_smul, add_zero]
  rw [hg.divCov_linEinstein _ hh, varDivCov, hood_self e,
    dm_congr (hg.nice_einstein 0) e, dm_const]
  funext
  plain simp only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply, EE.divCov, EE.nabla,
    Matrix.of_apply, Matrix.zero_apply]
  tensor_ring over ℚ

theorem constraint (hg : IsMetricAt g x) (hh : IsSymmAt h x) (h0 : ricci g =ᶠ[hood x] 0) :
    Vect g (bGauge g h) x = bGauge g (Lich g h) x := by
  let v := bGauge g h
  have hv : niceV v x := hg.nice_bGauge hh.nice
  let t y := EE.rev (g y) (g y)⁻¹ (symD g v y)
  have ht : niceM t x := nice_rev hg (symD_nice hg hv).nice
  have e : (fun y => EE.rev (g y) (g y)⁻¹ (Lich g h y)) =ᶠ[hood x]
      fun y => (-2 : E) • (linEinstein 0 g h y - t y) := by
    filter_upwards [hg.eventually, hh.eventually, h0] with y a c z
    dsimp only [t, v]
    rw [app_eq a c z, smul_smul, neg_mul_neg, EE.two_mul_half, one_smul]
  have d := divCov_linear g
  have n := hg.nice_linEinstein 0 hh.nice
  symm
  rw [bGauge, d.congr (nice_rev hg (Lich_nice hg hh).nice) e,
    d.smul _ (n.sub ht), d.sub n ht, div_lin_vac hg hh h0, zero_sub,
    neg_smul, smul_neg, neg_neg]
  exact (Vect_eq hg hv).symm

theorem facts (hg : IsMetricAt g x) : Facts g x where
  w_nice := w_nice hg
  w_eq := w_eq hg
  bGauge_eq := bGauge_eq hg
  symD_nice := symD_nice hg
  red_nice := red_nice hg
  red_eq := red_eq hg
  redDen_nice Λ := redDen_nice hg Λ
  redDen_eq Λ _ _ _ := redDen_eq Λ
  Vect_nice := Vect_nice hg
  Vect_eq := Vect_eq hg
  Vect_wave := Vect_wave hg
  gauge_div := gauge_div hg
  Lich_nice := Lich_nice hg
  Lich_eq := Lich_eq hg
  app_eq := app_eq hg
  constraint := constraint hg

/-! ## Chart covariance -/

section

variable {J p q : Matrix ι ι E}
variable (hi : J * q⁻¹ * Jᵀ = p⁻¹)
include hi
omit [EE.Theory]

theorem push_contr (i j : ι) :
    ∑ a, ∑ b, J i a * J j b * q⁻¹ a b = p⁻¹ i j := by
  rw [← hi]
  plain simp only [Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring over ℚ

theorem trace_pull (hq : q = EE.pull J p) {Γ Γ' : ι → ι → ι → E}
    (hc : ∀ i j k, ∑ a, J i a * Γ' a j k = ∑ a, ∑ b, J a j * J b k * Γ i a b) :
    q *ᵥ trace q⁻¹ Γ' = Jᵀ *ᵥ p *ᵥ trace p⁻¹ Γ := by
  conv_lhs => arg 1; rw [hq]
  funext
  plain simp only [EE.pull, Matrix.mulVec, dotProduct, trace, Matrix.mul_apply,
    Matrix.transpose_apply]
  tensor_ring over ℚ [hc, push_contr hi]

theorem rev_pull (hq : q = EE.pull J p) (t) :
    EE.rev q q⁻¹ (EE.pull J t) = EE.pull J (EE.rev p p⁻¹ t) := by
  have a : EE.pair q⁻¹ (EE.pull J t) = EE.pair p⁻¹ t := by
    plain simp only [EE.pair, EE.pull, Matrix.mul_apply, Matrix.transpose_apply]
    tensor_ring over ℚ [push_contr hi]
  rw [EE.rev, EE.rev, a, hq]
  simp only [EE.pull, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [Algebra ℚ E] in
theorem raise_push (t) :
    J * EE.raise q⁻¹ (EE.pull J t) * Jᵀ = EE.raise p⁻¹ t := by
  simp only [EE.raise, EE.pull, ← hi, mul_assoc]

end

variable [Laws F F] {f : (ι → F) → ι → F}
variable {g' b' h' : (ι → F) → Matrix ι ι E} {v' : (ι → F) → ι → E}
variable (hf : IsChartAt f x)
include hf

omit [EE.Theory] [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem nice_pullOne (hv : niceV v (f x)) : niceV (pullOne f v) x :=
  (nice_jac E hf.nice).transpose.mulVec (hv.comp hf.nice)

variable (hg : IsMetricAt g (f x)) (eg : g' =ᶠ[hood x] pull f g)
include hg eg

omit [EE.Theory] in
theorem christ_eq : christ g' x = christ (pull f g) x := by
  rw [christ, hood_self eg, ← dm_congr (hg.pull hf).nice eg.symm]
  rfl

theorem w_pull (hb : IsMetricAt b (f x)) (eb : b' =ᶠ[hood x] pull f b) :
    w g' b' x = pullOne f (w g b) x := by
  rw [w, pullOne, w, hood_self eg, christ_eq hf hg eg, christ_eq hf hb eb]
  apply trace_pull (hf.inv_pull hg) rfl
  intro i j k
  plain simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    hf.christ_pull hg, hf.christ_pull hb, add_sub_add_right_eq_sub]

theorem bGauge_pull (hh : IsSymmAt h (f x)) (eh : h' =ᶠ[hood x] pull f h) :
    bGauge g' h' x = pullOne f (bGauge g h) x := by
  have ng := hg.pull hf
  have nh := hh.pull hf.nice
  have e : linChrist g' h' x = linChrist (pull f g) (pull f h) x := by
    rw [linChrist, hood_self eg, hood_self eh, ← dm_congr ng.nice eg.symm,
      ← dm_congr nh.nice eh.symm]
    rfl
  rw [bGauge_trace (ng.congr eg.symm) (nh.congr eh.symm), pullOne, bGauge_trace hg hh,
    hood_self eg, e]
  exact trace_pull (hf.inv_pull hg) rfl (hf.linChrist_pull hg hh)

theorem symD_pull (hv : niceV v (f x)) (ev : v' =ᶠ[hood x] pullOne f v) :
    symD g' v' x = pull f (symD g v) x := by
  have ed (i j : ι) : dv (fun y => v (f y)) x i j =
      ∑ a, jac E f x a i * dv v (f x) a j := D_comp_jac (hv j) hf.nice i
  have pullOne_def : pullOne f v = fun y => (jac E f y)ᵀ *ᵥ v (f y) := rfl
  ext
  plain simp only [pull, EE.pull, symD, nablaCov, EE.nablaCov, hood_self ev,
    ← dv_congr (nice_pullOne hf hv) ev.symm, pullOne, pullOne_def,
    dv_mulVec (nice_jac E hf.nice).transpose (hv.comp hf.nice), dm_transpose,
    Matrix.mul_apply, Matrix.of_apply, Pi.add_apply, christ_eq hf hg eg]
  plain simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ed]
  tensor_ring! over ℚ [hf.christ_pull hg]

theorem red_pull (hb : IsMetricAt b (f x)) (hv : niceV v (f x))
    (eb : b' =ᶠ[hood x] pull f b) (ev : v' =ᶠ[hood x] pullOne f v) :
    red g' b' v' x = pull f (red g b v) x := by
  have s : w g' b' - v' =ᶠ[hood x] pullOne f (w g b - v) := by
    have t := tendsto_hood hf.nice
    filter_upwards [hf.eventually, t.eventually hg.eventually, hood_hood eg,
      t.eventually hb.eventually, hood_hood eb, ev] with y a c d h k e
    rw [Pi.sub_apply, w_pull a c d h k, e]
    exact (Matrix.mulVec_sub ..).symm
  have n := (hg.pull hf).nice
  have er : ricci g' x = ricci (pull f g) x := by
    rw [ricci, hood_self eg, ← dm_congr n eg.symm, ← ddm_congr n eg.symm]
    rfl
  have nw : niceV (w g b - v) (f x) := (w_nice hg hb).sub hv
  rw [red, er, hf.ricci_pull hg, symD_pull hf hg eg nw s]
  simp only [pull, red, EE.pull, mul_sub, sub_mul]

theorem redDen_push (hb : IsMetricAt b (f x)) (hv : niceV v (f x))
    (eb : b' =ᶠ[hood x] pull f b) (ev : v' =ᶠ[hood x] pullOne f v)
    (Λ μ r) {μ' : (ι → F) → E} (hμ : μ' x = r * μ (f x)) :
    jac E f x * redDen Λ μ' g' b' v' x * (jac E f x)ᵀ =
      r • redDen Λ μ g b v (f x) := by
  have hi := hf.inv_pull hg
  have lin (t) : EE.pull (jac E f x) t + Λ • pull f g x =
      EE.pull (jac E f x) (t + Λ • g (f x)) := by
    simp only [pull, EE.pull, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have er : red g' b' v' x = EE.pull (jac E f x) (red g b v (f x)) :=
    red_pull hf hg eg hb hv eb ev
  rw [redDen_eq, redDen_eq, hμ, er, hood_self eg, rev_pull hi rfl, lin,
    Matrix.mul_smul, Matrix.smul_mul, raise_push hi, smul_smul, mul_left_comm]

theorem Lich_pull (hh : IsSymmAt h (f x)) (eh : h' =ᶠ[hood x] pull f h) :
    Lich g' h' x = pull f (Lich g h) x := by
  have s : bGauge g' h' =ᶠ[hood x] pullOne f (bGauge g h) := by
    have t := tendsto_hood hf.nice
    filter_upwards [hf.eventually, t.eventually hg.eventually, hood_hood eg,
      t.eventually hh.eventually, hood_hood eh] with y a c d p q
    exact bGauge_pull a c d p q
  have ng := hg.pull hf
  have nh := hh.pull hf.nice
  have er : linRicci g' h' x = linRicci (pull f g) (pull f h) x := by
    rw [linRicci, hood_self eg, ← dm_congr ng.nice eg.symm, ← ddm_congr ng.nice eg.symm,
      hood_self eh, ← dm_congr nh.nice eh.symm, ← ddm_congr nh.nice eh.symm]
    rfl
  rw [Lich_eq (ng.congr eg.symm) (nh.congr eh.symm), er, hf.linRicci_pull hg hh,
    symD_pull hf hg eg (hg.nice_bGauge hh.nice) s]
  simp only [pull, Lich_eq hg hh, EE.pull, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]

theorem Vect_pull (hv : niceV v (f x)) (ev : v' =ᶠ[hood x] pullOne f v) :
    Vect g' v' x = pullOne f (Vect g v) x := by
  have s : symD g' v' =ᶠ[hood x] pull f (symD g v) := by
    have t := tendsto_hood hf.nice
    filter_upwards [hf.eventually, t.eventually hg.eventually, hood_hood eg,
      t.eventually hv.eventually, hood_hood ev] with y a c d p q
    exact symD_pull a c d p q
  rw [Vect_eq ((hg.pull hf).congr eg.symm) ((nice_pullOne hf hv).congr ev.symm),
    pullOne, Vect_eq hg hv, bGauge_pull hf hg eg (symD_nice hg hv) s]
  exact (Matrix.mulVec_smul ..).symm

theorem cov : Cov f x g g' where
  w_pull := w_pull hf hg eg
  bGauge_pull := bGauge_pull hf hg eg
  symD_pull := symD_pull hf hg eg
  red_pull := red_pull hf hg eg
  redDen_push := redDen_push hf hg eg
  Lich_pull := Lich_pull hf hg eg
  Vect_pull := Vect_pull hf hg eg

end Reduced
end

public theorem gaugeTheory [EE.Theory] : GaugeTheory where
  facts hg := Reduced.facts hg
  cov hf _ _ hg eg := Reduced.cov hf hg eg

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.gaugeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
