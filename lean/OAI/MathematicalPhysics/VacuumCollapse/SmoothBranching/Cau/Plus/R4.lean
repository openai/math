module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Hessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# The C¹ divergence-free condition suffices for comparison (V: R4)

Also the expansion law and pure-trace Hessian in arbitrary C¹ gauges
(`R4.expansion`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus

set_option autoImplicit false

open Set Filter Lor Coord
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

variable {X : Mfd 4}

/-- A C¹ competitor, in divergence-free normalization. As usual we
use ambient data. The condition spells out C¹ extension through the
boundary and the divergence condition there, in charts. -/
@[expose] public def Collar.DivergenceFree (c : Collar X) : Prop :=
  ∀ x ∈ c.D \ c.P, ∃ e, c.Chart x e ∧ IsChart X 3 e ∧
    let g := (c.h.inChart e).mat
    IsMetricAt 1 g (e x) ∧
    ∀ᶠ z in 𝓝 (e x), z 0 = 0 → ((g z)⁻¹ * hessian g (c.Ω ∘ e.symm) z).trace = 0

/-- This condition suffices instead of `Transport` in `Canonical.comparison`. -/
public class DivergenceFreeAPI : Prop where
  sufficient {N X : Mfd 4} {g : Lor N} {M : Set N} {c : Collar X} {i : X → N} :
    g.RicciFlat 2 M → c.Good → c.DivergenceFree →
    c.g.IsoEmb g 2 c.P M i → c.Transport

namespace R4
open SmoothBranching.Extensions

/-! ## Hessian argument in coordinates -/

section Hess
variable {g : V 4 → Mat 4 4} {y : V 4 → ℝ} {x : V 4}
local notation "ax" i:max => (Pi.single i 1 : V 4)

lemma pairing (hg : IsMetricAt 1 g x) (v : V 4) :
    fderiv ℝ y x v = bil (g x) (gradUp g y x) v := by
  rw [bil_comm hg.isSymm, bil, gradUp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hg.isUnit_det, Matrix.one_mulVec, fderiv_apply_eq_sum_pd]
  rfl

lemma pd_C (hy : ContDiffAt ℝ 2 y x) (i : Fin 4) : ContDiffAt ℝ 1 (pd i y) x :=
  (hy.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma grad_C (hg : IsMetricAt 1 g x) (hy : ContDiffAt ℝ 2 y x) :
    ContDiffAt ℝ 1 (gradUp g y) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  have d := hg.inv_contDiffAt
  have f := pd_C hy
  unfold gradUp Matrix.mulVec dotProduct
  fun_prop

lemma hess_C (hg : IsMetricAt 1 g x) (hy : ContDiffAt ℝ 2 y x) :
    ContinuousAt (hessian g y) x := by
  have hΓ := (hg.christ_contDiffAt (show 0 + 1 ≤ (1 : ℕ∞ω) by decide)).continuousAt
  suffices ContinuousAt (fun z i j => hessian g y z i j) x from this
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
    ContinuousAt.sub (((pd_C hy j).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const) (tendsto_finsetSum _ fun a _ =>
        ContinuousAt.mul ?_ (pd_C hy a).continuousAt)
  exact continuousAt_pi.mp (continuousAt_pi.mp (continuousAt_pi.mp hΓ a) i) j

def normSq (g : V 4 → Mat 4 4) (y : V 4 → ℝ) (z : V 4) :=
  fderiv ℝ y z (gradUp g y z)

lemma ySch [ConformalAPI] {h : V 4 → Mat 4 4} (hg : IsMetricAt 2 g x)
    (hh : IsMetricAt 2 h x) (hy : ContDiffAt ℝ 2 y x) (hn : y x ≠ 0)
    (he : ∀ᶠ z in 𝓝 x, g z = y z ^ 2 • h z) (hv : ricci h x = 0) :
    (Division.quot y (normSq g y) x / 2) • g x - hessian g y x =
      y x • schouten g x := by
  have hs : schouten h x = 0 := by simp [schouten, scalar, hv]
  have hp : ∑ i, pd i y x * gradUp g y x i = normSq g y x := by
    rw [normSq, fderiv_apply_eq_sum_pd]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have e := hg.conformal_schouten hh hy hn he
  rw [hs, zero_sub, smul_neg, hp] at e
  apply smul_right_injective _ (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hn)
  dsimp only
  have hq : 2 * y x * (Division.quot y (normSq g y) x / 2) = normSq g y x := by
    rw [Division.quot, ite_eq_right hn, smul_eq_mul]
    field_simp
  rw [smul_sub, smul_smul, hq, smul_smul, mul_assoc, ← pow_two]
  rw [← neg_sub, ← e, neg_neg]

structure SetupAt (g h : V 4 → Mat 4 4) (y : V 4 → ℝ) (x : V 4) : Prop where
  metric : IsMetricAt 1 g x
  smooth : ContDiffAt ℝ 2 y x
  side : y x = 0 ↔ x 0 = 0
  sign : 0 < y x ↔ 0 < x 0
  nonzero : x 0 = 0 → gradUp g y x ≠ 0
  null : x 0 = 0 → normSq g y x = 0
  interior : 0 < y x → IsMetricAt 2 g x ∧ IsMetricAt 2 h x ∧
    g x = y x ^ 2 • h x ∧ ricci h x = 0

variable {h : V 4 → Mat 4 4}

lemma pure_trace [ConformalAPI] (hx : x 0 = 0)
    (hs : ∀ᶠ z in 𝓝 x, SetupAt g h y z) :
    hessian g y x = (((g x)⁻¹ * hessian g y x).trace / 4) • g x := by
  have s := hs.self_of_nhds
  have hy : ContDiffAt ℝ 1 y x := s.smooth.of_le (by decide)
  let L := 𝓝[y ⁻¹' Ioi 0] x
  have ne : L.NeBot := by
    have t : Tendsto (fun r : ℝ => x + r • ax 0) (𝓝[>] 0) (𝓝 x) := by
      simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).smul_const (ax 0)).const_add x).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply Tendsto.neBot (tendsto_nhdsWithin_iff.mpr ⟨t, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, t hs] with r hr sz
    apply sz.sign.mpr
    simpa [hx] using (show 0 < r from hr)
  have d : fderiv ℝ y x ≠ 0 := by
    intro e
    apply s.nonzero hx
    rw [gradUp, show (fun j => pd j y x) = 0 by ext; simp [pd, e]]
    simp
  have c := s.metric.contDiffAt.continuousAt
  have hc : ContDiffAt ℝ 1 (normSq g y) x :=
    (s.smooth.fderiv_right le_rfl).clm_apply (grad_C s.metric s.smooth)
  have q := (Division.contDiffAt_quot (show (0 : ℕ∞ω) ≤ ∞ by decide) hy hc d
    (hs.mono fun _ sz hz => sz.null (sz.side.mp hz))).continuousAt
  let a := Division.quot y (normSq g y) x / 2
  have hsL : ∀ᶠ z in L, 0 < y z ∧ ∀ᶠ w in 𝓝 z, SetupAt g h y w :=
    (eventually_mem_nhdsWithin.and
      (hs.eventually_nhds.filter_mono nhdsWithin_le_nhds))
  have hΓ := (s.metric.christ_contDiffAt
    (show 0 + 1 ≤ (1 : ℕ∞ω) by decide)).continuousAt
  have hz : a • g x - hessian g y x = 0 := by
    refine sch_limit hy (s.side.mpr hx) ne
      (hsL.mono fun _ ⟨p,t⟩ => (t.self_of_nhds.interior p).1)
      hΓ.continuousWithinAt c.continuousWithinAt s.metric.det_ne
      (((((q.div_const 2).smul c).sub
        (hess_C s.metric s.smooth)).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [hsL] with z ⟨p,t⟩
    have u := t.self_of_nhds
    obtain ⟨g', h', -, v⟩ := u.interior p
    refine ySch g' h' u.smooth p.ne' ?_ v
    filter_upwards [u.smooth.continuousAt.eventually (lt_mem_nhds p), t]
      with w hw sw using (sw.interior hw).2.2.1
  rw [← sub_eq_zero.mp hz, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ s.metric.isUnit_det, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, mul_div_cancel_right₀]
  norm_num

/-- Screen calculation uses only the Lie identity at boundary points. -/
structure Face (g : V 4 → Mat 4 4) (n : V 4 → V 4) (κ : V 4 → ℝ) (x : V 4) : Prop where
  metric : IsMetricAt 1 g x
  normal : ContDiffAt ℝ 1 n x
  nonzero : n x ≠ 0
  pair : ∀ v : V 4, v 0 = 0 → bil (g x) (n x) v = 0
  lie : ∀ v, bil (fderiv ℝ g x (n x)) v v + 2 * bil (g x) (fderiv ℝ n x v) v =
    2 * (κ x * bil (g x) v v)

lemma face [CurvatureAPI] (hx : x 0 = 0) {κ : V 4 → ℝ}
    (hs : ∀ᶠ z in 𝓝 x, SetupAt g h y z)
    (hes : hessian g y x = κ x • g x) :
    Face g (gradUp g y) κ x := by
  have s := hs.self_of_nhds
  have c := grad_C s.metric s.smooth
  refine ⟨s.metric, c, s.nonzero hx, fun v hv => ?_, fun v => ?_⟩
  · let f (r : ℝ) := x + r • v
    have f0 : f 0 = x := by simp [f]
    have d : HasDerivAt f v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hd := (s.smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) d f0.symm
    have he : y ∘ f =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [d.continuousAt (by rw [f0]; exact hs)] with r hr
      exact hr.side.mpr (by simp [f, hx, hv])
    rw [← pairing s.metric]
    exact hd.unique ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq he)
  · have pot : Screen.Potential g y (gradUp g y) x :=
      ⟨s.metric, s.smooth, c.differentiableAt one_ne_zero, hs.mono fun _ sz => pairing sz.metric⟩
    let H := fderiv ℝ g x (gradUp g y x) - (2:ℝ) • κ x • g x
    let A := fderiv ℝ (gradUp g y) x
    have e (i j) :
        bil H (ax i) (ax j) + bil (g x) (A (ax i)) (ax j) + bil (g x) (A (ax j)) (ax i) = 0 := by
      rw [bil_single]
      have l := pot.lie i j
      rw [hes] at l
      simp only [H, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rwa [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_eq_zero, eq_comm]
    have ev : v = ∑ i, v i • ax i := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have e' (i) : bil H (ax i) v + bil (g x) (A (ax i)) v + bil (g x) (A v) (ax i) = 0 := by
      rw [ev]
      simp only [map_sum, bil_sum_left, bil_sum_right, map_smul, bil_smul_left, bil_smul_right,
        ← Finset.sum_add_distrib, ← mul_add, e, mul_zero, Finset.sum_const_zero]
    have e'' (w) : bil H w v + bil (g x) (A w) v + bil (g x) (A v) w = 0 := by
      rw [show w = ∑ i, w i • ax i by ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, bil_sum_left, bil_sum_right, map_smul, bil_smul_left, bil_smul_right,
        ← Finset.sum_add_distrib, ← mul_add, e', mul_zero, Finset.sum_const_zero]
    have r := e'' v
    dsimp [H] at r
    rw [sub_bil, smul_bil, smul_bil, sub_add_eq_add_sub, sub_add_eq_add_sub,
      sub_eq_zero, add_assoc, ← two_mul] at r
    exact r

end Hess

/-! ## Transport

Use spatial finite differences rather than commuting derivatives:
the screen metric on a spatial derivative v is the limit of
`g(w,w)` on difference quotients w. Its generator derivative
is the limit of the derivatives thereof, and is given by the
pure-trace law. (This exploits doing the differences in a
flattened chart so that they pair to zero against the normal.)
-/

lemma approx_zero {t : ℝ} {f : ℝ → ℝ} (q d : ℝ → ℝ → ℝ)
    (hl : ∀ᶠ u in 𝓝 t, Tendsto (fun s => q s u) (𝓝[>] 0) (𝓝 (f u)))
    (hd : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 t, HasDerivAt (q p.1) (d p.1 p.2) p.2)
    (hz : Tendsto (fun p => d p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 0)) :
    HasDerivAt f 0 t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨S, hS, U, hU, h⟩ := mem_prod_iff.mp
    (hd.and (hz.norm.eventually (ge_mem_nhds (by simpa using hc))))
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [hl, Metric.ball_mem_nhds t hr] with u hu ur
  rw [smul_zero, sub_zero]
  refine le_of_tendsto (hu.sub hl.self_of_nhds).norm ?_
  filter_upwards [hS] with s hs
  exact (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => (h (show (s, v) ∈ S ×ˢ U from ⟨hs, hrU hv⟩)).1.hasDerivWithinAt)
    (fun v hv => (h (show (s, v) ∈ S ×ˢ U from ⟨hs, hrU hv⟩)).2)
    (Metric.mem_ball_self hr) ur

lemma approx {t D : ℝ} {f : ℝ → ℝ} (q d : ℝ → ℝ → ℝ)
    (hl : ∀ᶠ u in 𝓝 t, Tendsto (fun s => q s u) (𝓝[>] 0) (𝓝 (f u)))
    (hd : ∀ᶠ p in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 t, HasDerivAt (q p.1) (d p.1 p.2) p.2)
    (hz : Tendsto (fun p => d p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 t) (𝓝 D)) :
    HasDerivAt f D t := by
  have ht (u : ℝ) : HasDerivAt (fun u => D * u) D u := by
    simpa using (hasDerivAt_id' u).const_mul D
  have r : HasDerivAt (fun u => f u - D * u) 0 t :=
    approx_zero (fun s u => q s u - D * u) (fun s u => d s u - D)
      (hl.mono fun _ h => h.sub_const _) (hd.mono fun _ h => h.sub (ht _))
      (by simpa using hz.sub_const D)
  simpa using r.fun_add (ht t)

section Transport
variable {g : V 4 → Mat 4 4} {n : V 4 → V 4}
variable {p : V 3 → V 4} {z : V 3}

def secant (p : V 3 → V 4) (z v : V 3) (s : ℝ) :=
  s⁻¹ • (p (z + s • v) - p z)

lemma limit {T : Type} {L : Filter T} {x : T → V 3} {s : T → ℝ}
    (hp : ContDiffAt ℝ 1 p z) (hx : Tendsto x L (𝓝 z))
    (hs : Tendsto s L (𝓝[>] 0)) (v : V 3) :
    Tendsto (fun t => secant p (x t) v (s t)) L (𝓝 (fderiv ℝ p z v)) := by
  have hy : Tendsto (fun t => x t + s t • v) L (𝓝 z) := by
    simpa using hx.add ((hs.mono_right nhdsWithin_le_nhds).smul_const v)
  rw [Metric.tendsto_nhds]
  intro r hr
  have e := (hp.hasStrictFDerivAt one_ne_zero).isLittleO.bound
    (show 0 < r / (‖v‖ + 1) by positivity)
  filter_upwards [(hy.prodMk_nhds hx) e, hs self_mem_nhdsWithin] with t h ht
  change 0 < s t at ht
  rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ ht, ← Real.norm_of_nonneg ht.le,
    ← norm_smul, Real.norm_of_nonneg ht.le, secant, smul_sub, smul_inv_smul₀ ht.ne']
  simp only [mem_preimage, mem_ofPred, add_sub_cancel_left, map_smul, norm_smul,
    Real.norm_of_nonneg ht.le] at h
  refine lt_of_le_of_lt h ?_
  field_simp
  linarith

structure LineAt (g : V 4 → Mat 4 4) (n : V 4 → V 4) (κ : V 4 → ℝ) (p : V 3 → V 4)
    (e z : V 3) (a : ℝ) : Prop where
  face : Face g n κ (p z)
  zero : p z 0 = 0
  cd : ContDiffAt ℝ 1 p z
  line : fderiv ℝ p z e = a • n (p z)

lemma shift {t : ℝ} {x : ℝ → V 3} {e : V 3}
    {κ : V 4 → ℝ} {a : V 3 → ℝ}
    (h : ∀ᶠ z in 𝓝 (x t), LineAt g n κ p e z (a z))
    (dx : ∀ᶠ u in 𝓝 t, HasDerivAt x e u) (v : V 3) :
    let f u := bil (g (p (x u))) (fderiv ℝ p (x u) v) (fderiv ℝ p (x u) v)
    HasDerivAt f (a (x t) * (2 * (κ (p (x t)) * f t))) t := by
  intro f
  have hx := dx.self_of_nhds.continuousAt
  have b := h.self_of_nhds
  have cp := b.cd.continuousAt
  have cn := b.face.normal
  have bg := b.face.metric.contDiffAt
  obtain ⟨i, hi⟩ := Function.ne_iff.mp b.face.nonzero
  have ci : ContinuousAt (fun z => n (p z) i) (x t) :=
    continuousAt_pi.mp (cn.continuousAt.comp cp) i
  have ca : ContinuousAt a (x t) := by
    have con : ContinuousAt (fun z => fderiv ℝ p z e i / n (p z) i) (x t) :=
      (continuousAt_pi.mp ((b.cd.continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const) i).div ci hi
    apply con.congr
    filter_upwards [h, ci.eventually_ne hi] with z hz hz'
    simp [hz.line, mul_div_cancel_right₀ _ hz']
  let L := 𝓝[>] (0 : ℝ) ×ˢ 𝓝 t
  have l1 : Tendsto (fun r => x r.2) L (𝓝 (x t)) := hx.tendsto.comp tendsto_snd
  have l2 : Tendsto (fun r => x r.2 + r.1 • v) L (𝓝 (x t)) := by
    have l : Tendsto Prod.fst L (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa using l1.add (l.smul_const v)
  let V (s u) := secant p (x u) v s
  let W (s u) := secant (n ∘ p) (x u) v s
  let G := fun u => g (p (x u))
  let H := fun u => fderiv ℝ g (p (x u)) (n (p (x u)))
  refine approx (fun s u => bil (G u) (V s u) (V s u))
    (fun s u => a (x u) * bil (H u) (V s u) (V s u) +
      2 * (a (x u + s • v) * bil (G u) (W s u) (V s u))) ?_ ?_ ?_
  · filter_upwards [hx.tendsto.eventually h] with u hu
    have l := limit hu.cd tendsto_const_nhds tendsto_id v
    exact tendsto_const_nhds.bil l l
  · filter_upwards [l1.eventually h, l2.eventually h, tendsto_snd.eventually dx]
      with ⟨s, u⟩ b1 b2 hu
    dsimp only at *
    have d1 := (b1.cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u hu
    have d2 := (b2.cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u
      (hu.add_const (s • v))
    rw [b1.line] at d1
    rw [b2.line] at d2
    have dG := (b1.face.metric.contDiffAt.differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt u d1
    rw [map_smul] at dG
    have dV := (d2.sub d1).const_smul s⁻¹
    have hz := b1.face.pair (V s u) (by simp [V, secant, b1.zero, b2.zero])
    refine (dG.bil dV dV).congr_deriv ?_
    let V' := s⁻¹ • (a (x u + s • v) • n (p (x u + s • v)) - a (x u) • n (p (x u)))
    change bil (a (x u) • H u) (V s u) (V s u) + bil (G u) V' (V s u) +
      bil (G u) (V s u) V' = _
    change bil (G u) _ _ = _ at hz
    rw [smul_bil, bil_comm (show (G u).IsSymm from b1.face.metric.isSymm) _ V']
    simp only [V', W, secant, Function.comp_apply, bil_smul_left, bil_sub_left, hz]
    ring
  · have hp := cp.tendsto.comp l1
    have tg := bg.continuousAt.tendsto.comp hp
    have th := ((bg.continuousAt_fderiv one_ne_zero).clm_apply cn.continuousAt).tendsto.comp hp
    have tV := limit b.cd l1 tendsto_fst v
    have tW := limit (cn.comp _ b.cd) l1 tendsto_fst v
    rw [fderiv_comp _ (cn.differentiableAt one_ne_zero) (b.cd.differentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply] at tW
    have l := ((ca.tendsto.comp l1).mul (th.bil tV tV)).add
      (((ca.tendsto.comp l2).mul (tg.bil tW tV)).const_mul 2)
    rwa [mul_left_comm (2 : ℝ) (a (x t)), ← mul_add, b.face.lie] at l

end Transport

/-! ## Manifold wrappers -/

section Collar
variable {c : Collar X} {e : OpenPartialHomeomorph X (V 4)}

def N (c : Collar X) (e : OpenPartialHomeomorph X (V 4)) :=
  gradUp (c.h.inChart e).mat (c.Ω ∘ e.symm)

lemma normal (hc : c.Good) (he : IsChart X 1 e)
    {z} (hz : z ∈ e.target) (hD : e.symm z ∈ c.D) :
    jac (flat 4) X e.symm z *ᵥ N c e z = c.normal (e.symm z) := by
  let A := jac (flat 4) X e.symm z
  have hi := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (he.det_jac_symm_ne hz))
  have eq : (fun i => pd i (c.Ω ∘ e.symm) z) =
      Aᵀ *ᵥ jac X line c.Ω (e.symm z) 0 := by
    ext i
    rw [pd, ← mderiv_flat, ← jac_mulVec_line _ 0,
      jac_comp z ((hc.cd _ hD).of_le (by decide)) (he.symm_cdAt hz),
      Matrix.mulVec_single_one]
    rw [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [N, gradUp, eq]
  change A *ᵥ (pull (c.h.mat (e.symm z)) A)⁻¹ *ᵥ Aᵀ *ᵥ _ = _
  rw [inv_pull, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hi, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.transpose_mul, hi, Matrix.transpose_one, Matrix.mul_one]
  rfl

@[expose] public def coefficient (c : Collar X) (e : OpenPartialHomeomorph X (V 4))
    (z : V 4) : ℝ :=
  let g := (c.h.inChart e).mat
  ((g z)⁻¹ * hessian g (c.Ω ∘ e.symm) z).trace / 4

lemma prepare [CurvatureAPI] [ConformalAPI] (hc : c.Good)
    (hv : c.g.RicciFlat 2 c.P) {x} (hx : x ∈ c.D \ c.P)
    (he : c.Chart x e) (he3 : IsChart X 3 e)
    (m : IsMetricAt 1 (c.h.inChart e).mat (e x)) :
    ∀ᶠ w in 𝓝 x, w ∈ c.D \ c.P →
      hessian (c.h.inChart e).mat (c.Ω ∘ e.symm) (e w) =
        coefficient c e (e w) • (c.h.inChart e).mat (e w) ∧
      w ∈ e.source ∧ e w 0 = 0 ∧ Face (c.h.inChart e).mat (N c e) (coefficient c e) (e w) := by
  have he1 : IsChart X 1 e := he3.of_le (by decide)
  have hx' := e.map_source he.source
  have t : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv he.source] using (e.continuousAt_symm hx').tendsto
  obtain ⟨f, fp, fc, hf⟩ := he.ratio
  let y := c.Ω ∘ e.symm
  have cy : ContDiffAt ℝ 2 y (e x) :=
    (cdAt_iff_contDiffAt (flat 4) line).mp
      ((hc.cd _ (by rw [e.left_inv he.source]; exact hx.1)).comp _
        (he.chart.symm_cdAt hx'))
  have hs : ∀ᶠ z in 𝓝 (e x), SetupAt (c.h.inChart e).mat (c.g.inChart e).mat y z := by
    filter_upwards [e.open_target.mem_nhds hx', t.eventually he.side, m.eventually (by decide),
      cy.eventually (by decide), t.eventually hf,
      t.eventually (fc.continuousAt.eventually (lt_mem_nhds fp))]
      with z hz side mz cz fz pz
    rw [e.right_inv hz] at side fz
    have side0 (h : z 0 = 0) : e.symm z ∈ c.D \ c.P := by
      rw [Set.mem_sdiff, side.1, side.2, h]; simp
    change y z = _ at fz
    have sign : 0 < y z ↔ 0 < z 0 := by rw [fz, mul_pos_iff_of_pos_right pz]
    refine ⟨mz, cz, by rw [fz, mul_eq_zero, or_iff_left pz.ne'], sign, ?_, ?_, ?_⟩
    · intro h heq
      apply (hc.future _ (side0 h)).2.2
      change c.normal _ = 0
      change N c e z = 0 at heq
      rw [← normal hc he1 hz (side0 h).1, heq, Matrix.mulVec_zero]
    · intro h
      rw [normSq, pairing mz]
      change bil (pull (c.h.mat (e.symm z)) _) (N c e z) (N c e z) = 0
      rw [bil_pull, normal hc he1 hz (side0 h).1]
      exact (hc.future _ (side0 h)).2.1
    · intro h
      have u := side.2.mpr (sign.mp h)
      have cv := hv.inChartOn le_rfl he3
      refine ⟨(hc.regular_h.inChartOn he3).isMetricAt_flat ⟨hz, u⟩,
        cv.isMetricAt_flat ⟨hz, u⟩, ?_, (ricciFlat_flat.mp cv).2 _ ⟨hz, u⟩⟩
      change pull (c.h.mat _) _ = _
      rw [hc.conformal _ u, smul_pull]
      rfl
  filter_upwards [e.open_source.mem_nhds he.source, he.side,
    (e.continuousAt he.source).eventually hs.eventually_nhds] with w hw side sw m
  have h := le_antisymm (not_lt.mp (mt side.2.mpr m.2)) (side.1.mp m.1)
  have hp := pure_trace h sw
  exact ⟨hp, hw, h, face h sw hp⟩

end Collar

local notation "P" => (line ×ᵐ sph 2)
local notation "E" => (Pi.single 0 1 : V 3)

lemma vertical (z : P) (s : ℝ) (θ : sph 2) :
    HasDerivAt (fun t : ℝ => (P).chart z (t,θ)) E s := by
  let a := (sph 2).chart z.2 θ
  have d : HasDerivAt (fun t : ℝ => (fun _ => t : V 1)) 1 s :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id' _
  have he : vprod 1 2 (1,0) = E := by
    ext i
    fin_cases i <;> rfl
  rw [← he]
  exact ((vprod 1 2).hasFDerivAt).comp_hasDerivAt s (d.prodMk (hasDerivAt_const s a))

lemma velocity {f : P → V 4} {x z : P} (hf : CdAt P (flat 4) 1 f x)
    (hx : x ∈ ((P).chart z).source) :
    HasDerivAt (fun t : ℝ => f (t, x.2))
      (fderiv ℝ (f ∘ ((P).chart z).symm) ((P).chart z x) E) x.1 := by
  have hc : ContDiffAt ℝ 1 (f ∘ ((P).chart z).symm) ((P).chart z x) :=
    hf.2 z (f x) hx trivial
  have d := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ (vertical z x.1 x.2)
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_id.prodMk_nhds tendsto_const_nhds)
    (((P).chart z).open_source.mem_nhds hx)] with t ht
  exact congrArg f (((P).chart z).left_inv ht).symm

variable {c : Collar X} {p : P → X}

lemma jacV (q : P → V 4) (x : P) (v : V 3) :
    jac P (flat 4) q x *ᵥ v =
      fderiv ℝ (q ∘ ((P).chart x).symm) ((P).chart x x) v := by
  rw [jac, matCL_symm_mulVec]
  rfl

/-- Conditions on a parametrization taking time lines into generators. -/
public structure AtPoint (c : Collar X) (p : P → X) (x : P) (a : ℝ) : Prop where
  mem : p x ∈ c.D \ c.P
  cd : CdAt P X 1 p x
  line : (jac P X p x).col 0 = a • c.normal (p x)

lemma AtPoint.lineAt {x z : P} {κ} {b : ℝ} (hc : c.Good) (a : AtPoint c p x b)
    {e} (he : IsChart X 1 e) (hx : x ∈ ((P).chart z).source)
    (hp : p x ∈ e.source) (hz : e (p x) 0 = 0)
    (f : Face (c.h.inChart e).mat (N c e) κ (e (p x))) :
    LineAt (c.h.inChart e).mat (N c e) κ ((e ∘ p) ∘ ((P).chart z).symm)
      E ((P).chart z x) b := by
  have d := (he.cdAt hp).comp _ a.cd
  have eq : ((e ∘ p) ∘ ((P).chart z).symm) ((P).chart z x) = e (p x) :=
    congrArg (e ∘ p) (((P).chart z).left_inv hx)
  refine ⟨eq.symm ▸ f, by rw [eq]; exact hz, d.2 z (e (p x)) hx trivial, ?_⟩
  have n := normal hc he (e.map_source hp) (by rw [e.left_inv hp]; exact a.mem.1)
  rw [e.left_inv hp] at n
  rw [eq, (velocity d hx).unique (velocity d ((P).mem x))]
  rw [← jacV, jac_comp x (he.cdAt hp) a.cd, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one, a.line, ← n, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    he.jac_right_inv hp, Matrix.one_mulVec]

/-- First variation of the induced metric in any parametrization. -/
@[expose] public def Expansion (c : Collar X) (x : X) (κ : ℝ) : Prop :=
  ∀ (p : P → X) (a : P → ℝ) (z : P),
    p z = x → (∀ᶠ y in 𝓝 z, AtPoint c p y (a y)) →
    ∀ v : V 3,
    let f (t : ℝ) := bil (pull (c.h.mat (p (t,z.2))) (jac P X p (t,z.2))) v v
    HasDerivAt f (a z * (2 * (κ * f z.1))) z.1

lemma variation {e κ x} (hc : c.Good) (he : IsChart X 1 e)
    (ht : ∀ᶠ w in 𝓝 x, w ∈ c.D \ c.P →
      w ∈ e.source ∧ e w 0 = 0 ∧ Face (c.h.inChart e).mat (N c e) κ (e w)) :
    Expansion c x (κ (e x)) := by
  rintro p a z rfl h v f
  have hx := (P).mem z
  let b := (P).chart z
  have t : Tendsto b.symm (𝓝 (b z)) (𝓝 z) := by
    simpa only [b.left_inv hx] using (b.continuousAt_symm (b.map_source hx)).tendsto
  have pht := h.self_of_nhds.cd.continuousAt.eventually ht
  let q := (e ∘ p) ∘ b.symm
  let c' := (c.h.inChart e).mat
  have l : ∀ᶠ y in 𝓝 (b z), LineAt c' (N c e) κ q E y ((a ∘ b.symm) y) := by
    filter_upwards [t.eventually h, t.eventually pht, b.open_target.mem_nhds (b.map_source hx)]
      with y hy ep yb
    obtain ⟨s,f0,face⟩ := ep hy.mem
    have step : LineAt c' (N c e) κ q E (b (b.symm y)) (a (b.symm y)) :=
      hy.lineAt hc he (z := z) (b.map_target yb) s f0 face
    rwa [b.right_inv yb] at step
  let V' t := fderiv ℝ q (b (t,z.2)) v
  let f' t := bil (c' (q (b (t,z.2)))) (V' t) (V' t)
  have heq : f =ᶠ[𝓝 z.1] f' := by
    have r : Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [r.eventually h, r.eventually pht] with t ht ep
    have s := (ep ht.mem).1
    dsimp only [f', V', q, f]
    rw [show b = (P).chart (t,z.2) from rfl, ← jacV, jac_comp _ (he.cdAt s) ht.cd,
      Function.comp_apply, ((P).chart _).left_inv ((P).mem _), bil_pull]
    change _ = bil (pull (c.h.mat (e.symm (e (p (t,z.2))))) _) _ _
    rw [bil_pull, e.left_inv s, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Function.comp_apply, he.jac_left_inv s, Matrix.one_mul]
  have d : HasDerivAt f'
      (a (b.symm (b z)) * (2 * (κ (e (p (b.symm (b z)))) * f' z.1))) z.1 :=
    shift (t := z.1) (x := fun t => b (t,z.2)) l (.of_forall fun _ => vertical ..) v
  rw [b.left_inv hx] at d
  rw [heq.eq_of_nhds]
  exact d.congr_of_eventuallyEq heq

/-- In C¹ gauge the unphysical Hessian is pure trace; the scalar coefficient
governs screen metric expansion. In any adapted C³ chart at Scri. -/
public theorem expansion [CurvatureAPI] [ConformalAPI] (hc : c.Good)
    (hv : c.g.RicciFlat 2 c.P) {x} (hx : x ∈ c.D \ c.P)
    {e} (he : c.Chart x e) (he3 : IsChart X 3 e)
    (m : IsMetricAt 1 (c.h.inChart e).mat (e x)) :
    ∀ᶠ w in 𝓝 x, w ∈ c.D \ c.P →
      hessian (c.h.inChart e).mat (c.Ω ∘ e.symm) (e w) =
        coefficient c e (e w) • (c.h.inChart e).mat (e w) ∧
      Expansion c w (coefficient c e (e w)) := by
  filter_upwards [(prepare hc hv hx he he3 m).eventually_nhds] with w h hw
  exact ⟨(h.self_of_nhds hw).1, variation hc (he3.of_le (by decide))
    (h.mono fun _ hz side => (hz side).2)⟩

lemma transport [CurvatureAPI] [ConformalAPI]
    (hc : c.Good) (hd : c.DivergenceFree) (hv : c.g.RicciFlat 2 c.P) :
    c.Transport := by
  intro U hU p J maps cd parallel z hz
  let G (x : P) := pull (c.h.mat (p x)) (J x)
  have sym (x : P) (hx : x ∈ U) : (G x).IsSymm :=
    (hc.continuous.good _ (maps hx).1).isSymm.pull _
  have var (x) (hx : x ∈ c.D \ c.P) : Expansion c x 0 := by
    obtain ⟨e, he, he3, m, tr⟩ := hd x hx
    have side := he.side.self_of_nhds
    have eq : e x 0 = 0 := le_antisymm (not_lt.mp (mt side.2.mpr hx.2)) (side.1.mp hx.1)
    simpa [coefficient, tr.self_of_nhds eq] using
      ((expansion hc hv hx he he3 m).self_of_nhds hx).2
  choose! b hb using parallel
  have atP (x : P) (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, AtPoint c p y (b y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ⟨maps hy, (cd y hy).cdAt (hU.mem_nhds hy), hb y hy⟩
  have r : Tendsto (fun t : ℝ => (t,z.2)) (𝓝 z.1) (𝓝 z) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp (r (hU.mem_nhds hz))
  filter_upwards [Metric.ball_mem_nhds z.1 ha] with t ht
  refine bil_ext_self (sym (t,z.2) (sub ht)) (sym z hz) (fun v => ?_)
  have d (u) (hu : u ∈ Metric.ball z.1 a) :
      HasDerivAt (fun s : ℝ => bil (G (s,z.2)) v v) 0 u := by
    simpa only [zero_mul, mul_zero] using
      var _ (maps (sub hu)) p b (u,z.2) rfl (atP (u,z.2) (sub hu)) v
  have e := (convex_ball z.1 a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (d u hu).hasDerivWithinAt) (fun _ _ => (norm_zero).le)
    (Metric.mem_ball_self ha) ht
  change bil (G (t,z.2)) v v = bil (G z) v v
  simpa [sub_eq_zero] using e

end R4

public theorem makeDivergenceFreeAPI [CurvatureAPI] [ConformalAPI] :
    DivergenceFreeAPI where
  sufficient hv hc hd hi :=
    R4.transport hc hd (hi.ricciFlat le_rfl hv hc.regular.reg₂)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.Plus.makeDivergenceFreeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus
