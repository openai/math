module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.BoxArc.HeadlineArcEscape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Realizing an AF box

Four parts:

* early static metric,
* criterion by band geometry,
* obtaining that geometry on the nose in static coordinates,
* constructing a test box from scratch (given a quiet box).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.BoxArc

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Set _root_.Filter Coord Quiet
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# The metric through very early Scri

Making explicit the static Bondi gauge:
the compact metric has the Bondi form even at Scri,
and this chart really covers the early portion.
-/

namespace Early

open Static

section

def scale (R : ℝ) (p : V 4) := R⁻¹ / L 1 (bend 1 R p)

/-! Bondi gauge formula -/

def zeta := Far.y / L 1

def chartBil (p : V 4) (v w : V 4) :=
  let du := fderiv ℝ u p
  let dz := fderiv ℝ zeta p
  let dθ := fderiv ℝ ang p;
  -(zeta p ^ 2 * (1 - 2 * zeta p) * du v * du w) +
  du v * dz w + dz v * du w + dθ v ⬝ᵥ dθ w

variable [Static.API] {p : V 4}

lemma far_interior (hp : Zone 1 p) (hy : 0 < p 0) (v w : V 4) :
    bil (h 1 p) v w / L 1 p ^ 2 = chartBil p v w := by
  obtain h := (hp.interiorFacts hy).bondi v w
  have yl := Far.y_pos.mpr hy
  have ll : 0 < L 1 p := lt_trans (by norm_num) hp.zoneFacts.L_lower
  have eq : zeta = (r 1)⁻¹ := funext fun _ => (inv_div ..).symm
  have rl : 0 < r 1 p := div_pos ll yl
  calc
    _ = (r 1 p)⁻¹ ^ 2 * bil (Far.phys (Static.h 1) p) v w := by
      rw [Far.phys, smul_bil, r]
      field_simp
    _ = _ := by
      rw [h]
      rw [show ret 1 ∘ sp = u from rfl, show Raw.ang = ang from rfl]
      unfold chartBil
      rw [eq, show (r 1)⁻¹ = (fun x : ℝ => x⁻¹) ∘ r 1 from rfl,
        fderiv_comp _ (differentiableAt_inv rl.ne')
          ((hp.interiorFacts hy).r_smooth.cd.differentiableAt (by simp)), fderiv_inv]
      simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp
      ring

lemma L_ne (hp : Zone 1 p) : L 1 p ≠ 0 := (lt_trans (by norm_num) hp.zoneFacts.L_lower).ne'

lemma z_cd (hp : Zone 1 p) : ContDiffAt ℝ ∞ zeta p :=
  (Far.contDiffAt_y hp.sp_ne).div hp.zoneFacts.L_smooth.cd (L_ne hp)

lemma u_cd (hp : Outer 1 (sp p)) : ContDiffAt ℝ ∞ u p :=
  hp.outerFacts.ret_smooth.cd.comp p contDiff_sp.contDiffAt

omit [Static.API] in
lemma ang_cd (hp : Outer 1 (sp p)) : ContDiffAt ℝ ∞ ang p :=
  (contDiffAt_dir hp.ne_zero).comp p contDiff_sp.contDiffAt

lemma far_form (hp : Zone 1 p) (hy : 0 ≤ p 0) (v w : V 4) :
    bil (h 1 p) v w / L 1 p ^ 2 = chartBil p v w := by
  have h₁ := (hp.zoneFacts.h_smooth.cd.continuousAt.bil
    (continuousAt_const (y := v)) (continuousAt_const (y := w))).div
      (hp.zoneFacts.L_smooth.cd.continuousAt.pow 2) (pow_ne_zero _ (L_ne hp))
  have h₂ : ContinuousAt (fun p => chartBil p v w) p := by
    have z := (z_cd hp).continuousAt
    have dz := (z_cd hp).continuousAt_fderiv (by simp)
    have du := (u_cd hp.outer).continuousAt_fderiv (by simp)
    have da := (ang_cd hp.outer).continuousAt_fderiv (by simp)
    unfold chartBil
    fun_prop
  have t : Tendsto (fun a => tx a (sp p)) (𝓝[>] (p 0)) (𝓝 p) := by
    have c : ContinuousAt (fun a => tx a (sp p)) (p 0) := continuousAt_id.tx continuousAt_const
    simpa using c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (p 0)))
  refine tendsto_nhds_unique_of_eventuallyEq (h₁.tendsto.comp t) (h₂.tendsto.comp t) ?_
  filter_upwards [t.eventually hp.eventually, self_mem_nhdsWithin] with a ha h
  exact far_interior ha (hy.trans_lt h) v w

end

/-! Label coverage -/

section
open Static.Raw (areal star entropy)

def retTime (r : ℝ) := -star 1 (areal 1 r)

lemma ret_bij (a : ℝ) (ha : 10 < a) : BijOn retTime (Ici a) (Iic (retTime a)) := by
  have eq {r : ℝ} (hr : r ∈ Ici a) : areal 1 r = r + 1 + 1/(4*r) := by
    have : 0 < r := (by norm_num : (0:ℝ) < 10).trans (ha.trans_le hr)
    rw [areal]; field_simp; ring
  have big {r : ℝ} (hr : r ∈ Ici a) : r < areal 1 r := by
    have h := ha.trans_le hr
    rw [eq hr]
    linarith [one_div_pos.mpr (by linarith : 0 < 4*r)]
  have mono : StrictAntiOn retTime (Ici a) := by
    intro r hr s hs h
    have hr' := ha.trans_le hr
    have hs' := ha.trans_le hs
    have e : areal 1 r < areal 1 s := by
      rw [eq hr, eq hs]
      have : 1 < 4*r*s := by nlinarith
      field_simp
      nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr this)]
    rw [retTime, retTime, Raw.star, Raw.star, mul_one]
    linarith [Real.log_lt_log (by linarith [big hr] : 0 < areal 1 r - 2) (sub_lt_sub_right e 2)]
  refine ⟨fun x hx => mono.antitoneOn self_mem_Ici hx hx, mono.injOn, intermediate_value_Ici' ?_ ?_⟩
  · intro r hr
    have := ha.trans_le hr
    apply ContinuousAt.continuousWithinAt
    have nz : areal 1 r - 2 * 1 ≠ 0 := by linarith [big hr]
    have cd : ContinuousAt (areal 1) r := by unfold areal; fun_prop (disch := linarith)
    unfold retTime Raw.star
    fun_prop (disch := exact nz)
  · rw [tendsto_atBot]
    intro u
    filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (-u - entropy 2)] with r hr h
    have := big hr
    rw [retTime, Raw.star, mul_one]
    linarith [Real.log_nonneg (by linarith : 1 ≤ areal 1 r - 2)]

end

/-! Criterion for the early metric -/

lemma info [EdgeAPI] [Static.API] {b : Box} {s i c U}
    (h : 20000 < b.R)
    (r : Realization s i b c U) : ∃ sc, MetricInfo b c sc := by
  let f := bend 1 b.R
  let D := wedge b ∩ {p | c.Ω p = 0}
  have hr : 0 < b.R := by linarith
  have outer {p} (hp : p ∈ wedge b) : Outer 1 (sp p) :=
    ⟨zero_le_one, by linarith [hp.1]⟩
  have param {p} : p ∈ D ↔ 10 * b.R ≤ rad (sp p) ∧ f p 0 = 0 := by
    constructor
    · rintro ⟨hp, e : c.Ω p = 0⟩
      rw [(r.outer hp).2.eq_of_nhds] at e
      have ef := Far.y_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (EdgeAPI.edgeWeight_pos hr _).ne')
      refine ⟨le_of_not_gt ?_, ef⟩
      rw [← (outer hp).outerFacts.B_pos]
      rw [bend_zero] at ef
      linarith [hp.2.2.1]
    · rintro ⟨hp, e⟩
      have hp' : b.R ≤ rad (sp p) := by linarith
      have eq : (edge 1 b.R).Ω p = 0 := mul_eq_zero_of_right _ (Far.y_eq_zero.mpr e)
      have g : Outer 1 (sp p) := ⟨zero_le_one, by linarith⟩
      have hpw : p ∈ wedge b := by
        simp only [f, bend_zero] at e
        refine ⟨hp', ?_, ?_, eq.ge⟩
        · simp [base, hp']
          linarith [g.outerFacts.F_lower]
        · rw [← sub_eq_zero.mp e, ← not_lt, g.outerFacts.B_pos]
          exact hp.not_gt
      exact ⟨hpw, (r.outer hpw).2.eq_of_nhds.trans eq⟩
  have zone {p} (hp : p ∈ D) : Zone 1 (f p) :=
    ⟨by simpa [f] using outer hp.1, by rw [(param.mp hp).2]; norm_num⟩
  use scale b.R
  constructor
  · intro p hp e
    rw [scale, (zone ⟨hp, e⟩).zoneFacts.L_scri (param.mp ⟨hp, e⟩).2, div_one]
  · intro p hp e
    have z := zone ⟨hp, e⟩
    have hf : ContinuousAt f p := (API.bend_cd _ (outer hp)).continuousAt
    have y : ContinuousAt (fun q => 4 * (b.R * Far.y (f q))) p :=
      continuousAt_const.mul (continuousAt_const.mul
        (((Far.contDiffAt_y (k := ∞) z.sp_ne).continuousAt).comp hf))
    have ew : ∀ᶠ q in 𝓝 p, edgeWeight b.R (Far.y (f q)) = b.R := by
      have k : 4 * (b.R * Far.y (f p)) < 1 := by
        rw [Far.y_eq_zero.mpr (param.mp ⟨hp, e⟩).2]; norm_num
      filter_upwards [y.eventually_lt_const k] with q hq
      rw [edgeWeight]
      simp [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq.le)]
    have eo : ∀ᶠ q in 𝓝 p, c.Ω q = b.R * Far.y (f q) := by
      filter_upwards [(r.outer hp).2, ew] with q e d
      exact e.trans (congrArg (· * Far.y (f q)) d)
    have eq : scale b.R * c.Ω =ᶠ[𝓝 p] zeta ∘ f := by
      filter_upwards [eo] with q d
      rw [Pi.mul_apply, scale, d, Function.comp_apply, zeta, Pi.div_apply]
      unfold f
      field_simp
    filter_upwards [hf.eventually z.eventually, eo, ew, (r.outer hp).1, eq.eventuallyEq_nhds]
      with q hq eo ew eg eq
    have o : Outer 1 (sp q) := by simpa [f] using hq.outer
    have cf : ContDiffAt ℝ ∞ f q := API.bend_cd _ o
    refine ⟨contDiffAt_const.div (hq.zoneFacts.L_smooth.cd.comp q cf) (L_ne hq),
      u_cd o, ang_cd o, rad_dir o.ne_zero, ?_⟩
    rw [eo, mul_nonneg_iff_of_pos_left hr, Far.y_nonneg]
    intro hy v w
    calc
      _ = bil (Static.h 1 (f q)) (fderiv ℝ f q v) (fderiv ℝ f q w) / L 1 (f q)^2 := by
        rw [eg, edge, scale]
        simp only [edgeMetric, smul_bil, pullback, bil_pull, jacmat_mulVec]
        unfold f at *
        rw [ew]
        field_simp
      _ = _ := by
        rw [far_form hq hy]
        have k : ∞ ≠ (0 : ℕ∞ω) := by simp
        rw [eq.eq_of_nhds, eq.fderiv_eq,
          show u = u ∘ f from funext fun _ => by simp [u, f],
          show ang = ang ∘ f from funext fun _ => by simp [ang, f],
          fderiv_comp _ ((u_cd hq.outer).differentiableAt k) (cf.differentiableAt k),
          fderiv_comp _ ((ang_cd hq.outer).differentiableAt k) (cf.differentiableAt k),
          fderiv_comp _ ((z_cd hq).differentiableAt k) (cf.differentiableAt k)]
        rfl
  · have j := ret_bij (10*b.R) (by linarith)
    refine ⟨fun p hp => ⟨j.mapsTo (param.mp hp).1, rad_dir (outer hp.1).ne_zero⟩,
      ?_, ?_⟩
    · intro p hp q hq e
      obtain ⟨et, ea⟩ := Prod.mk.inj e
      have er := j.injOn (param.mp hp).1 (param.mp hq).1 et
      have es : sp p = sp q := by
        rw [← rad_smul_dir (sp p), er, show dir (sp p) = dir (sp q) from ea, rad_smul_dir]
      have k := (param.mp hp).2.trans (param.mp hq).2.symm
      simp [f, es] at k
      exact tx_sp _ |>.symm.trans ((congr (congrArg tx k) es).trans (tx_sp _))
    · rintro ⟨t, x⟩ ⟨ht : t ≤ _, hx : rad x = 1⟩
      obtain ⟨l, hl, et⟩ := j.surjOn ht
      have hl' : 0 < l := (by positivity : 0 < 10*b.R).trans_le hl
      let p := tx (B 1 b.R (l • x)) (l • x)
      have rp : rad (sp p) = l := by simp [p, rad_smul, abs_of_pos hl', hx]
      refine ⟨p, param.mpr ⟨by rwa [rp], by simp [f, p]⟩, Prod.ext ?_ ?_⟩
      · exact (congrArg retTime rp).trans et
      · simp [ang, p, dir_smul hl', show dir x = x from by simpa [hx] using rad_smul_dir x]
  · intro x hx p
    have k : 0 < 10 * b.R := by positivity
    have rp : rad (sp p) = 10 * b.R := by
      simp [p, Box.rim, rad_smul, abs_of_pos k, rad_dir hx]
    have hp : p ∈ D := param.mpr ⟨rp.ge, by
      rw [show f = bend 1 b.R from rfl, bend_zero, B_tail (by linarith) (by linarith),
        rp, show p 0 = 0 from rfl]; field_simp; ring⟩
    refine ⟨hp.1, hp.2, congrArg retTime rp, ?_⟩
    simp [ang, p, Box.rim, dir_smul k]

end Early

/-!
# Unrolling a crown

Reduction of `Scene` geometry to geometry at nonpositive times.
All inputs are collected in `Course`; they concern a cap matching
the original box at the compactum and matching the static edge
all the way out on the other side. We need good geometry in a
band of those other times: down to a little below zero depth.
Taking such a uniform extra depth makes it easy to get an
open development even though all of the **noncompact**
initial hypersurface has to be in it.

Apply the top margin lemma in this glued cap, then join
that crown and this band to get the scene. At their interface
(time zero) we have the membership criterion by the sign of Ω.
-/

section

/-- Region below box time zero, down to depth -δ (and out through Scri). -/
def band (b : Box) (δ : ℝ) :=
  {p : V 4 | p 0 ≤ 0 ∧ -δ ≤ depth b p}

/-- The band of interest. -/
def lower (b : Box) (c : Cartan.Cap) (δ : ℝ) :=
  band b δ ∩ {p | 0 ≤ c.Ω p}

structure AlignedSetup (s : AFSeed) (i : Bool) (b : Box) (c : Cartan.Cap) : Prop
    extends Setup s i b where
  box {p} : p ∈ b.K → Germs c b.c p
  edge_germ {p} : p 0 ≤ 0 → b.R ≤ BoxArc.radius p → Germs c (edge 1 b.R) p

structure Course (s : AFSeed) (i : Bool) (b : Box) (c : Cartan.Cap) (δ : ℝ) : Prop
    extends AlignedSetup s i b c where
  margin : 0 < δ
  cd : ContDiff ℝ ∞ (base b)
  before (x) : base b x 0 ≤ 0
  at_zero {p} : p 0 = 0 → 0 ≤ c.Ω p → p ∈ b.K
  cont : ContinuousOn c.Ω (band b δ)
  early {p} : p ∈ band b δ → depth b p ≤ 0 →
    0 < c.Ω p ∧ (conformal c).TemporalAt (depth b) p
  vac {p} : p ∈ lower b c δ → ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  outflow {p} : p ∈ lower b c δ → c.Ω p = 0 → Outflow c c.Ω p
  optics : Optics c (band b δ ∩ {p | 0 < c.Ω p})
  data : (bulk i c).data (base b) = s.d

variable {s : AFSeed} {i : Bool} {b : Box} {c : Cartan.Cap}
  {δ : ℝ} {p : V 4}

namespace Course

variable (h : Course s i b c δ)
include h

lemma earlier : p 0 ≤ depth b p :=
  (le_sub_self_iff _).mpr (h.before _)

lemma halo_lower (hp : p ∈ lower b c δ) (hd : 0 ≤ depth b p) :
    p ∈ halo b := by
  by_cases e : b.R ≤ radius p
  · right
    exact ⟨e, sub_nonneg.mp hd, hp.1.1, (h.edge_germ hp.1.1 e).Ω.eq_of_nhds ▸ hp.2⟩
  left
  refine h.at_zero (le_antisymm hp.1.1 ?_) hp.2
  have : base b (sp p) 0 = 0 := ite_eq_right e
  exact this ▸ (sub_nonneg.mp hd)

lemma initial (x) : base b x ∈ patch b c := by
  have he : depth b (base b x) = 0 := depth_base x
  have hp := show _ ∈ band b δ from ⟨h.before x, he.ge.trans' (neg_nonpos.mpr h.margin.le)⟩
  have hz := (h.early hp he.le).1
  exact ⟨h.halo_lower ⟨hp, hz.le⟩ he.ge, hz⟩

lemma cont_depth : Continuous (depth b) :=
  (continuous_apply 0).sub ((continuous_apply 0).comp (h.cd.continuous.comp cont_sp))

lemma compact (R) : IsCompact (lower b c δ ∩ {p | radius p ≤ R}) := by
  have hb : IsClosed (band b δ) :=
    (isClosed_le (continuous_apply _) continuous_const).inter
      (isClosed_le continuous_const h.cont_depth)
  have hl : IsClosed (lower b c δ) :=
    h.cont.preimage_isClosed_of_isClosed hb isClosed_Ici
  have hc := isCompact_rad_le (n := 3) R
  obtain ⟨a, low⟩ := hc.bddBelow_image ((continuous_apply 0).comp h.cd.continuous).continuousOn
  refine (((isCompact_Icc (a := -δ + a) (b := 0)).prod hc).image
    (txCLE 3).continuous).of_isClosed_subset (hl.inter (isClosed_le cont_radius continuous_const))
    (fun p hp => ?_)
  have le : a ≤ base b (sp p) 0 := low ⟨_, hp.2, rfl⟩
  have h0 := hp.1.1
  refine ⟨(p 0, sp p), ⟨⟨(add_le_add le_rfl le).trans (le_sub_iff_add_le.mp h0.2), h0.1⟩,
    hp.2⟩, ?_⟩
  change tx (p 0) (sp p) = p
  simp

end Course

structure Full (s : AFSeed) (i : Bool) (b : Box) (c : Cartan.Cap)
    (δ : ℝ) (L : Set (V 4)) (r : ℝ) : Prop where
  course : Course s i b c δ
  margin : Margin i b c L r

namespace Full

variable {L : Set (V 4)} {r : ℝ}
  (h : Full s i b c δ L r)

include h

def K (_h : Full s i b c δ L r) :=
  lower b c δ ∪ L

def clear (_h : Full s i b c δ L r) (p : V 4) :=
  -δ < depth b p ∧ (0 < p 0 → p ∈ L ∧ r < phase i b p)

def U := {p | 0 < c.Ω p ∧ h.clear p}

lemma vacuum (hp : p ∈ h.K) :
    ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q :=
  hp.elim h.course.vac h.margin.vacuum

lemma nonneg (hp : p ∈ h.K) : 0 ≤ c.Ω p :=
  hp.elim (fun e => e.2) (fun e => (h.margin.sides e).2.1)

lemma mem (hp : h.clear p) (hz : 0 ≤ c.Ω p) : p ∈ h.K := by
  rcases le_or_gt (p 0) 0 with ht | ht
  · exact .inl ⟨⟨ht, hp.1.le⟩, hz⟩
  · exact .inr (hp.2 ht).1

lemma sub : h.U ⊆ h.K :=
  fun _ hp => h.mem hp.2 hp.1.le

lemma neg : -δ < 0 := neg_neg_of_pos h.course.margin

lemma halo_good (hp : p ∈ halo b) :
    (p ∈ h.K ∧ 0 ≤ depth b p) ∧ h.clear p := by
  rcases hp with hp | ⟨hx, hd, ht, hz⟩
  · obtain ⟨hl, hw⟩ := h.margin.contains hp
    have hd := (h.margin.sides hl).1.trans h.course.earlier
    exact ⟨⟨.inr hl, hd⟩, h.neg.trans_le hd, fun _ => ⟨hl, hw⟩⟩
  · have hd := show 0 ≤ depth b p from sub_nonneg.mpr hd
    have good : h.clear p := ⟨h.neg.trans_le hd, fun t => (ht.not_gt t).elim⟩
    exact ⟨⟨h.mem good (by rwa [(h.course.edge_germ ht hx).Ω.eq_of_nhds]), hd⟩, good⟩

lemma complete (hi : i = true) :
    h.K ∩ {p | 0 ≤ depth b p} ⊆ halo b :=
  fun _ hp => hp.1.elim (fun lo => h.course.halo_lower lo hp.2)
    (fun hl => .inl (h.margin.same hi ▸ hl))

lemma rim (hp : p ∈ h.K) (hz : c.Ω p = 0) :
    Rim c p (apex i b p) := by
  rcases hp with e | e
  · exact ⟨h.course.vac e, hz, fun _ => h.course.outflow e hz,
      fun a => (e.1.1.not_gt (h.margin.apex_spec a).2.1).elim⟩
  · exact h.margin.rim e hz

lemma sign (p) :
    ∀ᶠ q in 𝓝 p, q ∈ h.U → (apex i b p → 0 ≤ lead c q) := by
  by_cases a : apex i b p
  swap
  · simp [a]
  obtain ⟨hp, ht, _⟩ := h.margin.apex_spec a
  filter_upwards [h.margin.local_iff hp,
    (continuous_apply 0).continuousAt.eventually_const_lt ht] with q e t hq
  exact (e.mp (hq.2.2 t).1).2.2.2

lemma overlap (hp : p ∈ h.K) (good : h.clear p) :
    ∀ᶠ q in 𝓝 p, q ∈ h.U ↔ 0 < c.Ω q ∧ (apex i b p → 0 ≤ lead c q) := by
  have hd := h.course.cont_depth.continuousAt.eventually_const_lt good.1
  rcases lt_or_ge (p 0) 0 with ht | ht
  · filter_upwards [hd, (continuous_apply 0).continuousAt.eventually_lt_const ht, h.sign p]
      with q d t sign
    exact ⟨fun h => ⟨h.1, sign h⟩, fun e => ⟨e.1, d, fun pos => (t.not_gt pos).elim⟩⟩
  obtain ⟨hl, hw⟩ : p ∈ L ∧ r < phase i b p :=
    ht.eq_or_lt.elim (fun e => h.margin.contains (h.course.at_zero e.symm (h.nonneg hp))) good.2
  filter_upwards [hd, (h.margin.smooth hl).self_of_nhds.continuousAt.eventually_const_lt hw,
    h.margin.local_iff hl, h.sign p] with q d w eq sign
  exact ⟨fun h => ⟨h.1, sign h⟩, fun ⟨z, a⟩ =>
    ⟨z, d, fun t => ⟨eq.mpr ⟨t.le, z.le, w.le, a⟩, w⟩⟩⟩

lemma clear_near (hp : p ∈ h.K) (good : h.clear p) :
    ∀ᶠ q in 𝓝 p, q ∈ h.K → h.clear q := by
  have hd := h.course.cont_depth.continuousAt.eventually_const_lt good.1
  rcases lt_or_ge (p 0) 0 with ht | ht
  · filter_upwards [hd, (continuous_apply 0).continuousAt.eventually_lt_const ht]
      with q d t _ using ⟨d, fun pos => (t.not_gt pos).elim⟩
  obtain ⟨hl, hw⟩ : p ∈ L ∧ r < phase i b p :=
    ht.eq_or_lt.elim (fun e => h.margin.contains (h.course.at_zero e.symm (h.nonneg hp))) good.2
  filter_upwards [hd, (h.margin.smooth hl).self_of_nhds.continuousAt.eventually_const_lt hw]
    with q d w hq
  exact ⟨d, fun t => ⟨hq.resolve_left (fun e => e.1.1.not_gt t), w⟩⟩

lemma isOpen : IsOpen h.U := by
  refine isOpen_iff_mem_nhds.mpr (fun p hu => ?_)
  have hp := h.sub hu
  filter_upwards [h.overlap hp hu.2,
    (h.vacuum hp).self_of_nhds.cd_Ω.continuousAt.eventually_const_lt hu.1] with q e z
  exact e.mpr ⟨z, fun a => (hu.1.ne' (h.margin.apex_spec a).2.2).elim⟩

lemma barrier [ConformalAPI] (hp : p ∈ h.K) (hd : 0 ≤ depth b p) (hn : p ∉ h.U) :
    Barrier c h.U p := by
  rcases (h.nonneg hp).eq_or_lt with hz | hz
  · exact (h.rim hp hz.symm).barrier ((h.sign p).mono fun _ e h => ⟨h.1, e h⟩)
  have not (f : 0 < p 0 → p ∈ L ∧ r < phase i b p) : False :=
    hn ⟨hz, h.neg.trans_le hd, f⟩
  have ht := of_not_not (fun n => not (fun t => (n t).elim))
  have hl : p ∈ L := hp.resolve_left (fun e => e.1.1.not_gt ht)
  have eq := (h.margin.sides hl).2.2.1.eq_or_lt.resolve_right (fun w => not (fun _ => ⟨hl, w⟩))
  refine barrier_top (h.vacuum hp) (h.margin.smooth hl) _ eq.symm
    (h.margin.top hl eq.symm).2 ?_
  filter_upwards [(continuous_apply 0).continuousAt.eventually_const_lt ht] with q t hq
  exact (hq.2.2 t).2

lemma optics : Optics c h.U := by
  obtain ⟨R, hR, Y, e⟩ := h.course.optics
  obtain ⟨a, upper⟩ := h.margin.compact.bddAbove_image cont_radius.continuousOn
  obtain ⟨r, hr⟩ := exists_gt (max R a)
  obtain ⟨lo, hi⟩ := max_lt_iff.mp hr
  refine ⟨r, hR.trans lo, Y, fun p hp hx => e p ⟨?_, hp.1⟩ (lo.le.trans hx)⟩
  rcases h.sub hp with low | hl
  · exact low.1
  · exact (hi.not_ge (hx.trans (upper ⟨p, hl, rfl⟩))).elim

lemma scene [ConformalAPI] : Scene s i b c h.K h.U δ where
  compact R := by
    rw [K, union_inter_distrib_right]
    exact (h.course.compact R).union
      (h.margin.compact.inter_right (isClosed_le cont_radius continuous_const))
  isOpen := h.isOpen
  sub := h.sub
  vac := h.vacuum
  nonneg := h.nonneg
  pos hp := hp.1
  cd := h.course.cd
  floor hp := hp.2.1
  fill _ hd h0 :=
    let ht := h.course.earlier.trans h0
    ⟨(h.course.early ⟨ht, hd.le⟩ h0).1, hd, fun t => (ht.not_gt t).elim⟩
  temp hp h0 := (h.course.early ⟨h.course.earlier.trans h0, hp.2.1.le⟩ h0).2
  optics := h.optics
  barrier := h.barrier
  box hp := ⟨(h.course.box hp).g, (h.course.box hp).Ω⟩
  outer hp :=
    let e := h.course.edge_germ hp.2.2.1 hp.1
    ⟨e.g, e.Ω⟩
  horizontal := h.course.initial
  includes := fun _ hp => ⟨hp.2, (h.halo_good hp.1).2⟩
  halo_in := fun _ hp => (h.halo_good hp).1
  complete := h.complete
  overlap hp := by
    obtain ⟨⟨mem, _⟩, good⟩ := h.halo_good hp
    simpa only [apex, and_imp] using! h.overlap mem good
  trail_near hp := by
    obtain ⟨⟨mem, _⟩, good⟩ := h.halo_good hp
    filter_upwards [h.clear_near mem good] with q n hq hn
    have eq := (h.nonneg hq).eq_or_lt.resolve_right (fun z => hn ⟨z, n hq⟩)
    exact ⟨eq.symm, (h.rim hq eq.symm).trail (h.overlap hq (n hq))⟩
  outflow hp hz nv := (h.rim (h.halo_good hp).1.1 hz).outgoing (fun a => nv a.1 a.2)
  data := h.course.data

end Full

lemma Course.exists_scene [ConformalAPI] (h : Course s i b c δ) :
    ∃ K U, Scene s i b c K U δ := by
  obtain ⟨L, r, wide⟩ := (h.crown.congr (fun _ hp => h.box hp)).margin
  exact ⟨_, _, Full.scene ⟨h, wide⟩⟩

end

/-!
# Adding the static edge

From `Setup`, paste cap germs to get a common chart (the geometry
on it, matching also at all the outer radii with box time nonpositive,
is `AlignedSetup`). Then:

* In far coordinates, `depth` is F−Y while box time is B−Y.
  Thus in the band needed in `Course`, Y ≤ F+δ, while for
  depth ≤ 0, Y is positive.
* On the nonnegative Y part (`Shore`), the physical null
  coordinates (Far.t and y) give nonnegative dt and nonpositive
  dy on outgoing causal vectors (even at Scri): the metric in those
  coordinates implies opposite weak signs, then the box time
  differential fixes them. Its formula (positive dt coefficient,
  negative dy coefficient) also works for any other bend lying
  later (B' ≤ Y). Where Y ≥ F we use this for depth itself.
* Horizontal data: use vanishing of the second form for the
  static end, and the box's data assumption inside.
* Inside, the band is short so we can work by compactness from
  time zero.

This gives `Course`, thus `Scene` and `Fits`.
-/

section

open Static

variable {c c' : Cartan.Cap} {p : V 4} {x : V 3}

/-! ## Paste -/

lemma germs [WeylAPI] (hv : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q)
    (hv' : ∀ᶠ q in 𝓝 p, c'.Vacuum ∞ q)
    (e : ∀ᶠ q in 𝓝 p, c.g q = c'.g q ∧ c.Ω q = c'.Ω q) : Germs c c' p :=
  let ⟨hg, hz⟩ := eventually_and.mp e
  ⟨hg, hz, WeylAPI.congr hv.self_of_nhds hv'.self_of_nhds hg hz⟩

lemma paste_fun {K L : Set (V 4)} (hk : IsClosed K) (hl : IsClosed L)
    {Y : Type} {f g : V 4 → Y} (e : ∀ p ∈ K, p ∈ L → f =ᶠ[𝓝 p] g) :
    ∃ u, (∀ p ∈ K, u =ᶠ[𝓝 p] f) ∧ (∀ p ∈ L, u =ᶠ[𝓝 p] g) := by
  let A := interior {p | f p = g p}
  have disj : Disjoint K (L \ A) :=
    disjoint_left.mpr (fun p hk hl => hl.2 (mem_interior_iff_mem_nhds.mpr (e p hk hl.1)))
  obtain ⟨V, ho, sub, he⟩ := normal_exists_closure_subset hk
    (hl.sdiff isOpen_interior).isOpen_compl disj.subset_compl_right
  classical
  refine ⟨fun q => if q ∈ V then f q else g q, fun p hp =>
    (ho.eventually_mem (sub hp)).mono fun q h => ite_eq_left h, ?_⟩
  intro p hp
  by_cases h : p ∈ A
  · filter_upwards [mem_interior_iff_mem_nhds.mp h] with q (e : f q = g q)
    simp [e]
  have : p ∉ closure V := fun v => he v ⟨hp, h⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds this] with q n using
    ite_eq_right (fun v => n (subset_closure v))

lemma paste {K L : Set (V 4)} (hk : IsClosed K) (hl : IsClosed L)
    (e : ∀ p ∈ K, p ∈ L → Germs c c' p) :
    ∃ u, (∀ p ∈ K, Germs u c p) ∧ ∀ p ∈ L, Germs u c' p := by
  obtain ⟨g, g1, g2⟩ := paste_fun hk hl (fun p a b => (e p a b).g)
  obtain ⟨z, z1, z2⟩ := paste_fun hk hl (fun p a b => (e p a b).Ω)
  obtain ⟨d, d1, d2⟩ := paste_fun hk hl (fun p a b => (e p a b).d)
  exact ⟨{ g, Ω := z, d }, fun p a => ⟨g1 p a, z1 p a, d1 p a⟩,
    fun p a => ⟨g2 p a, z2 p a, d2 p a⟩⟩

lemma Germs.physical (e : Germs c c' p) : c.physical =ᶠ[𝓝 p] c'.physical := by
  filter_upwards [e.Ω, e.g] with q hz hg
  rw [Cartan.Cap.physical, hz, hg]
  rfl

variable {s : AFSeed} {i : Bool} {b : Box}

lemma represent (ht : p 0 = 0) : ∃ x, p = tx 0 x := ⟨sp p, by rw [← ht]; simp⟩

@[simp] lemma radius_tx (t) (x) : radius (tx t x) = rad x := by simp [radius]

namespace Setup
variable (h : Setup s i b)
include h

lemma pos : 0 < b.R := by rarith [h.leg.radius]

lemma outer (hx : b.R ≤ rad x) : Outer 1 x := ⟨zero_le_one, h.leg.radius.trans_le hx⟩

lemma inner (hx : rad x ≤ b.R) : tx 0 x ∈ b.K :=
  h.bottom.mpr (hx.trans (by rarith [h.pos]))

lemma glue [EdgeAPI] [WeylAPI] :
    ∃ c, AlignedSetup s i b c := by
  have hk := h.crown.compact.isClosed
  let L := {p | p 0 ≤ 0 ∧ b.R ≤ BoxArc.radius p}
  have hl : IsClosed L :=
    (isClosed_le (continuous_apply _) continuous_const).inter (isClosed_le continuous_const cont_radius)
  have match' : ∀ p ∈ b.K, p ∈ L → Germs b.c (edge 1 b.R) p := by
    intro p hp e
    obtain ⟨x, rfl⟩ := represent (le_antisymm e.1 (h.crown.sides hp).1)
    have hx : b.R ≤ rad x := by simpa using e.2
    have hx' := h.bottom.mp hp
    exact germs (h.leg.vacuum hp)
      (EdgeAPI.vacuum_bottom h.leg.radius (h.outer hx) hx') (h.aligned hx hx')
  obtain ⟨c, hc, hc'⟩ := paste hk hl match'
  exact ⟨c, h, hc _, fun a b => hc' _ ⟨a, b⟩⟩

lemma base_flat (hx : rad x ≤ 2 * b.R) : base b x = tx 0 x := by
  rw [base]
  split_ifs with e
  · rw [B_eq_F (h.outer e).rad_pos hx, sub_self]
  · rfl

lemma base_inner (hx : rad x ≤ b.R) : base b =ᶠ[𝓝 x] tx 0 :=
  (continuous_rad.continuousAt.eventually_lt_const
    (hx.trans_lt (show _ < 2 * b.R by rarith [h.pos]))).mono
    fun _ e => h.base_flat e.le

lemma base_outer (hx : Outer 1 x) :
    base b x = bend 1 b.R (Static.bottom 1 x) := by
  rw [base, bend, sp_bottom, bottom_zero]
  split_ifs with e
  · rfl
  · rw [B_eq_F hx.rad_pos (by rarith [lt_of_not_ge e, h.pos]), sub_self]

lemma depth_outer (hx : Outer 1 (sp p)) :
    depth b p = F 1 (sp p) - bend 1 b.R p 0 := by
  rw [depth, h.base_outer hx, bend_zero, sp_bottom, bottom_zero, bend_zero]
  rarith

variable [Static.API]

lemma before : base b x 0 ≤ 0 := by
  rw [base, tx_zero]
  split_ifs with e
  · exact sub_nonpos.mpr ((h.outer e).outerFacts.B_le_F _)
  · exact le_refl _

lemma cd : ContDiff ℝ ∞ (base b) := by
  refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
  rcases le_total (rad x) b.R with e | e
  · exact (contDiffAt_const.tx contDiffAt_id).congr_of_eventuallyEq (h.base_inner e)
  · have hx := h.outer e
    exact ((API.bend_cd _ hx.outerFacts.bottom_zone.outer).comp x
      hx.outerFacts.bottom_cd).congr_of_eventuallyEq (hx.eventually.mono fun _ => h.base_outer)

lemma zone (hx : Outer 1 (sp p)) (ht : p 0 ≤ 0) (hd : -(1 / 10) ≤ depth b p) :
    Zone 1 (bend 1 b.R p) := by
  rw [h.depth_outer hx] at hd
  refine ⟨by simpa, ?_, by rarith [hx.outerFacts.F_upper, hd]⟩
  rw [bend_zero]
  rarith [ht, hx.outerFacts.B_lower h.pos.le]

end Setup

/-! ## Optical properties -/

/-- Outer point with nonnegative defining function. -/
structure Shore (b : Box) (c : Cartan.Cap) (p : V 4) : Prop where
  pos : 0 < b.R
  match_edge : Germs c (edge 1 b.R) p
  zone : Zone 1 (bend 1 b.R p)
  time : p 0 ≤ 0
  y : 0 ≤ bend 1 b.R p 0

namespace Shore

variable (k : Shore b c p)
include k

lemma outer : Outer 1 (sp p) := by simpa using k.zone.outer

variable [Static.API] [EdgeAPI]

lemma vac : ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q :=
  k.match_edge.vacuum (EdgeAPI.vacuum k.pos k.zone (API.sliced_bend k.zone k.pos k.y k.time))

lemma outflow (hz : c.Ω p = 0) : Outflow c c.Ω p :=
  k.match_edge.outflow (EdgeAPI.outflow k.pos k.zone (API.sliced_bend k.zone k.pos k.y k.time)
    (by rwa [← k.match_edge.Ω.eq_of_nhds]))

omit [Static.API] in
lemma y_pos : 0 < c.Ω p ↔ 0 < bend 1 b.R p 0 := by
  rw [k.match_edge.Ω.eq_of_nhds, EdgeAPI.Ω_pos_iff _ k.pos]

end Shore

lemma sign_far [Static.API] {z v : V 4} (hz : Zone 1 z)
    (hv : bil (Static.h 1 z) v v ≤ 0) :
    (Far.dt z ⬝ᵥ v) * (Far.dy z ⬝ᵥ v) ≤ 0 := by
  have k := hz.zoneFacts
  rw [k.bil_h] at hv
  have le := LE.le.trans (le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)))) hv
  have pos := mul_pos (lt_trans (by norm_num) k.lap_lower) hz.outer.rad_pos
  rw [← mul_zero (lap 1 z * _), mul_le_mul_iff_right₀ pos] at le
  rarith [le]

lemma dbend [Static.API] {z : V 4} {R : ℝ} (hz : Outer 1 (sp z))
    (hr : 0 < R) (hy : 0 ≤ z 0) (hb : B 1 R (sp z) ≤ z 0) (v : V 4) :
    ∃ a > (0 : ℝ), fderiv ℝ (bend 1 R) z v 0 =
      a * (Far.dt z ⬝ᵥ v) - rad (sp z) * (Far.dy z ⬝ᵥ v) := by
  obtain ⟨a, ha, e⟩ := API.d_bend hz hr hy hb
  refine ⟨a, ha, ?_⟩
  rw [← jacmat_mulVec, Matrix.mulVec, e, sub_dotProduct, smul_dotProduct, smul_dotProduct]
  rfl

lemma signs {a r x y : ℝ} (ha : 0 < a) (hr : 0 < r) (he : x * y ≤ 0)
    (h : 0 < a * x - r * y) :
    0 ≤ x ∧ y ≤ 0 ∧ ∀ b : ℝ, 0 < b → 0 < b * x - r * y := by
  rcases mul_nonpos_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨hx, hy, fun b hb => ?_⟩
    rcases hx.eq_or_lt with e | e
    · subst x; simpa using h
    rarith [hb * e, hr * hy]
  · exact False.elim (by rarith [h, ha * hx, hr * hy])

namespace Shore

variable [Static.API] (k : Shore b c p)
include k

lemma diff : DifferentiableAt ℝ (bend 1 b.R) p :=
  (API.bend_cd _ k.outer).differentiableAt (by decide)

variable [EdgeAPI]

lemma good {v} (hv : (conformal c).causal p v) (ne : v ≠ 0) :
    let z := bend 1 b.R p
    let w := fderiv ℝ (bend 1 b.R) p v
    0 ≤ Far.dt z ⬝ᵥ w ∧ Far.dy z ⬝ᵥ w ≤ 0 ∧
      ∀ R : ℝ, 0 < R → B 1 R (sp z) ≤ z 0 → 0 < fderiv ℝ (bend 1 R) z w 0 := by
  intro z w
  have hs := k.vac.self_of_nhds.sliced.self_of_nhds
  have bilw : bil (Static.h 1 z) w w ≤ 0 := by
    have le := (hs.causal_iff.mp hv).1
    rw [k.match_edge.g.eq_of_nhds] at le
    change bil (edgeMetric 1 b.R p) v v ≤ 0 at le
    rw [edgeMetric, smul_bil, pullback, bil_pull, jacmat_mulVec] at le
    exact le_of_not_gt fun pos => le.not_gt (mul_pos (pow_pos
      (EdgeAPI.edgeWeight_pos k.pos _) 2) pos)
  have zB : B 1 b.R (sp z) ≤ z 0 := by
    dsimp only [z]; rw [sp_bend, bend_zero]
    exact (le_sub_self_iff _).mpr k.time
  have tpos : 0 < fderiv ℝ (bend 1 b.R) z w 0 := by
    have d := ((API.bend_cd b.R k.zone.outer).differentiableAt
      (by decide)).hasFDerivAt.comp p k.diff.hasFDerivAt
    rw [show bend 1 b.R ∘ bend 1 b.R = id from funext (bend_bend 1 b.R)] at d
    have := DFunLike.congr_fun d.fderiv v
    rw [fderiv_id] at this
    exact (hs.causal_pos hv ne).trans_eq (congrFun this 0)
  obtain ⟨a, ha, e⟩ := dbend k.zone.outer k.pos k.y zB w
  obtain ⟨t, y, all⟩ := signs ha k.zone.outer.rad_pos (sign_far k.zone bilw) (tpos.trans_eq e)
  refine ⟨t, y, fun R hr hb => ?_⟩
  obtain ⟨a, ha, e⟩ := dbend k.zone.outer hr k.y hb w
  exact (all a ha).trans_eq e.symm

lemma optics (hz : 0 < c.Ω p) :
    let Y := Far.y ∘ bend 1 b.R
    (conformal c).WTimeAt Far.t p ∧
      (conformal c).WTimeAt (fun q => -Y q) p ∧ 0 < Y p ∧ Y p * radius p ≤ 3 := by
  have ne := k.zone.sp_ne
  dsimp only
  refine ⟨?_, wtime_of ((Far.contDiffAt_y ne).comp p
    ((API.bend_cd _ k.outer).of_le (by decide))).neg ?_,
      Far.y_pos.mpr (k.y_pos.mp hz), ?_⟩
  · have e : Far.t = Far.t ∘ bend 1 b.R := funext fun p => by simp [Far.t]
    rw [e]
    refine wtime_of ((Far.contDiffAt_t ne).comp p
      ((API.bend_cd _ k.outer).of_le (by decide))) ?_
    intro v hv
    by_cases e : v = 0
    · simp [e]
    rw [fderiv_comp p (Far.differentiableAt_t ne) k.diff,
      ContinuousLinearMap.comp_apply, Far.fderiv_t]
    exact (k.good hv e).1
  · intro v hv
    by_cases e : v = 0
    · simp [e]
    rw [fderiv_fun_neg, fderiv_comp p (Far.differentiableAt_y ne) k.diff, neg_apply,
      ContinuousLinearMap.comp_apply, Far.fderiv_y]
    exact neg_nonneg.mpr (k.good hv e).2.1
  · have h : radius p = Real.exp (- Far.t (bend 1 b.R p)) := by
      simpa [radius] using (Far.exp_neg_t ne).symm
    rw [Function.comp_apply, h, Far.y, mul_right_comm, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    exact k.zone.2.2.le.trans (by norm_num)

lemma temporal (h : Setup s i b) (hd : depth b p ≤ 0) :
    (conformal c).TemporalAt (depth b) p := by
  let R := radius p
  have hp : 0 < R := k.outer.rad_pos
  have hR : radius p < 2 * R := (show R < 2 * R by rarith [hp])
  let τ : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have eq : depth b =ᶠ[𝓝 p] τ ∘ bend 1 R ∘ bend 1 b.R := by
    filter_upwards [cont_sp.continuousAt.eventually k.outer.eventually,
      cont_radius.continuousAt.eventually_lt_const hR] with q hq hr
    change depth b q = bend 1 R (bend 1 b.R q) 0
    rw [h.depth_outer hq, bend_zero 1 R, sp_bend, B_eq_F hq.rad_pos hr.le]
  have d₁ := (API.bend_cd b.R k.outer).of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)
  have d₂ := (API.bend_cd R k.zone.outer).of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)
  refine temporal_of ((τ.contDiff.comp_contDiffAt p (d₂.comp p d₁)).congr_of_eventuallyEq eq) ?_
  intro v hv ne
  rw [eq.fderiv_eq, (τ.hasFDerivAt.comp p (((d₂.differentiableAt
    (by decide)).hasFDerivAt).comp p k.diff.hasFDerivAt)).fderiv]
  refine (k.good hv ne).2.2 R hp ?_
  rw [sp_bend, B_eq_F k.outer.rad_pos hR.le]
  exact sub_nonpos.mp ((h.depth_outer k.outer).symm.trans_le hd)

end Shore

/-! ## Data at the base -/

lemma zero_second [SurfaceAPI] [SecondAPI] {g : Lor (flat 4)} {g' : V 4 → Mat 4 4}
    {f f' : V 3 → V 4} {φ : V 4 → V 4}
    (hg : (g.cone (f x)).Good) (hg' : IsMetricAt 1 g' (f' x))
    (hf : ContDiffAt ℝ 2 f x) (hp : ContDiffAt ℝ 2 φ (f x))
    (hd : (jacmat φ (f x)).det ≠ 0) (hm : g.mat =ᶠ[𝓝 (f x)] pullback φ g')
    (he : φ ∘ f =ᶠ[𝓝 x] f')
    (pos : (pullback f' g' x).PosDef)
    (k : ∀ v, (jacmat f' x)ᵀ *ᵥ (g' (f' x) *ᵥ v) = 0 → second g' f' x v = 0) :
    g.data f x = (pullback f' g' x, 0) := by
  have e : φ (f x) = f' x := he.eq_of_nhds
  have je := (jacmat_comp (hp.differentiableAt (by decide))
    (hf.differentiableAt (by decide))).symm.trans he.jacmat_eq
  have eq : pullback f g.mat x = pullback f' g' x := by
    rw [pullback, pullback, hm.eq_of_nhds, pullback, ← pull_mul, je, e]
  rw [← eq, pullback] at pos
  rw [Lor.data, Lor.flat_first, eq, Lor.dataK, Lor.flat_second,
    ← second_postcomp (e ▸ hg') hf hp hd hm, second_congr .rfl he]
  congr 1
  apply k
  have perp : (jacmat f x)ᵀ *ᵥ (g.mat (f x) *ᵥ g.normal (flat 3) f x) = 0 := by
    rw [Lor.normal, ← jacmat_eq_jac]
    exact (hg.normal_isUnitNormal pos).perp_zero
  rw [hm.eq_of_nhds, pullback, e, pull] at perp
  rw [← je, Matrix.transpose_mul]
  simpa only [← Matrix.mulVec_mulVec] using perp

namespace AlignedSetup

lemma orient [SurfaceAPI] {M : Mfd 4} {g : Lor M} {f : V 3 → M} {d : Data}
    (hg : (g.cone (f x)).Good) (hp : (d.h x).PosDef)
    (he : g.data f x = signed i d x) :
    (if i then g.reverse else g).data f x = d x := by
  cases i
  · exact he
  · obtain ⟨e₁,e₂⟩ :
        g.first (flat 3) f x = d.h x ∧
        g.dataK (flat 3) f x = -d.k x := Prod.mk.inj he
    change (g.first (flat 3) f x, g.reverse.dataK (flat 3) f x) = _
    rw [Lor.reverse_dataK hg (e₁.symm ▸ hp), e₁, e₂, neg_neg]

variable [SurfaceAPI] [SecondAPI] (k : AlignedSetup s i b c)
include k

lemma data_inner (hx : rad x ≤ b.R) :
    (phys c).data (base b) x = signed i s.d x := by
  have e := k.base_inner hx
  have hp := k.inner hx
  have hm := (k.box hp).physical
  have hs := (k.leg.vacuum hp).self_of_nhds.sliced.self_of_nhds
  obtain ⟨hz, hd⟩ := (k.leg.inner hp hx).self_of_nhds
  have hsl : Sliced (b.c.physical (tx 0 x)) := by simpa [Cartan.Cap.physical, hz]
  rw [← hd, sliceData_eq_induced hsl]
  have he : (phys c).cone =ᶠ[𝓝 (base b x)] (phys b.c).cone := by
    rw [e.eq_of_nhds]
    exact hm.mono (fun _ e => congrArg Cone.ofSlice e)
  exact Prod.ext (Lor.first_congr he e) (Lor.dataK_congr he e)

lemma data [Static.API] [EdgeAPI]
    (hg : ((phys c).cone (base b x)).Good) :
    (bulk i c).data (base b) x = s.d x := by
  refine orient (i := i) hg (k.seed.vac x).pos ?_
  rcases le_total (rad x) b.R with hx | hx
  · exact k.data_inner hx
  have tail := k.seed.tail x (k.radius.trans hx)
  have o := k.outer hx
  have e : bend 1 b.R ∘ base b =ᶠ[𝓝 x] Static.bottom 1 := by
    filter_upwards [o.eventually] with y oy
    rw [Function.comp_apply, k.base_outer oy, bend_bend]
  have op : Outer 1 (sp (base b x)) := by simpa
  have hm := (k.edge_germ k.before (by simpa [radius] using hx)).physical
  rw [EdgeAPI.physical _ k.pos] at hm
  have posF : Static.bottom 1 x 0 ≠ 0 :=
    (lt_trans (by norm_num) o.outerFacts.F_lower).ne'
  have metric := o.outerFacts.bottom_zone.metric_phys posF
  have pb := o.bottomFacts.pull_bottom
  have pos := (k.seed.vac x).pos
  rw [Data.h, tail] at pos
  rw [zero_second hg (metric.of_le (by decide)) (k.cd.contDiffAt.of_le (by decide))
    ((API.bend_cd b.R op).of_le (by decide)) (API.bend_det _ op) hm e
    (by rw [pb]; exact pos) o.bottomFacts.second, pb]
  cases i
  · exact tail.symm
  · rw [signed, ite_eq_left rfl, Data.h, Data.h, Data.k, tail]
    exact Prod.ext rfl (neg_zero.symm)

end AlignedSetup

/-! ## Uniform band -/

structure Strip (b : Box) (c : Cartan.Cap) (p : V 4) : Prop where
  cont : ContinuousAt c.Ω p
  vac : 0 ≤ c.Ω p → ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q
  early : depth b p ≤ 0 → 0 < c.Ω p ∧ (conformal c).TemporalAt (depth b) p
  outflow : c.Ω p = 0 → Outflow c c.Ω p

namespace AlignedSetup
variable (k : AlignedSetup s i b c)
include k

lemma flat_time (hx : radius p ≤ b.R) :
    depth b =ᶠ[𝓝 p] fun q => q 0 := by
  filter_upwards [cont_sp.continuousAt.eventually (k.base_inner hx)] with q e
  rw [depth, e, tx_zero, sub_zero]

lemma inner_strip :
    ∃ ε > 0, ∀ p ∈ band b ε, radius p ≤ b.R → Strip b c p := by
  have full {x} (hx : rad x ≤ b.R) :
      ∀ᶠ p in 𝓝 (tx 0 x), (∀ᶠ q in 𝓝 p, c.Vacuum ∞ q) ∧ 0 < c.Ω p := by
    have hp := k.inner hx
    have hv := (k.box hp).vacuum (k.leg.vacuum hp)
    refine hv.eventually_nhds.and (hv.self_of_nhds.cd_Ω.continuousAt.eventually_const_lt ?_)
    rw [(k.box hp).Ω.eq_of_nhds, (k.leg.inner hp hx).self_of_nhds.1]
    exact zero_lt_one
  let D := (txCLE 3) '' (Icc (-1 : ℝ) 0 ×ˢ {x | rad x ≤ b.R})
  have compact : IsCompact D :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE _).continuous
  obtain ⟨e, he, fill⟩ := collar compact (continuous_apply 0).neg.continuousOn (a := 0)
    (P := fun p => (∀ᶠ q in 𝓝 p, c.Vacuum ∞ q) ∧ 0 < c.Ω p)
    (by
      rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩ le
      have : t = 0 := le_antisymm ht.2 (neg_nonpos.mp le)
      subst t
      exact full hx)
  refine ⟨min e 1, lt_min he zero_lt_one, fun p hp hx => ?_⟩
  have hd := hp.2.trans_eq (k.flat_time hx).eq_of_nhds
  have mem : p ∈ D := ⟨(p 0, sp p), ⟨⟨(neg_le_neg (min_le_right ..)).trans hd, hp.1⟩, hx⟩,
    show tx _ _ = p by simp⟩
  obtain ⟨hv, hz⟩ := fill p mem ((neg_le.mp hd).trans (min_le_left ..))
  refine ⟨hv.self_of_nhds.cd_Ω.continuousAt, fun _ => hv, fun _ => ⟨hz, ?_⟩,
    fun e => (hz.ne' e).elim⟩
  let τ := ContinuousLinearMap.proj (φ := fun _ : Fin 4 => ℝ) (R := ℝ) 0
  have eq : depth b =ᶠ[𝓝 p] τ := k.flat_time hx
  refine temporal_of (τ.contDiff.contDiffAt.congr_of_eventuallyEq eq) (fun v hv' ne => ?_)
  rw [eq.fderiv_eq, τ.hasFDerivAt.fderiv]
  exact hv.self_of_nhds.sliced.self_of_nhds.causal_pos hv' ne

lemma at_zero [EdgeAPI] (ht : p 0 = 0) (hz : 0 ≤ c.Ω p) : p ∈ b.K := by
  obtain ⟨x, rfl⟩ := represent ht
  rcases le_total (rad x) b.R with hx | hx
  · exact k.inner hx
  rw [(k.edge_germ ht.le (by simpa using hx)).Ω.eq_of_nhds] at hz
  refine k.bottom.mpr ?_
  rcases hz.eq_or_lt with e | pos
  · exact ((EdgeAPI.zero_bottom k.leg.radius (k.outer hx)).mp e.symm).le
  · exact ((EdgeAPI.pos_bottom k.leg.radius (k.outer hx)).mp pos).le

variable [Static.API] [EdgeAPI]

lemma outer_strip (hp : p ∈ band b (1 / 10)) (hx : b.R ≤ radius p) :
    Strip b c p ∧ (0 ≤ c.Ω p → Shore b c p) := by
  have o := k.outer hx
  have z := k.zone o hp.1 hp.2
  have e := k.edge_germ hp.1 hx
  have mk : 0 ≤ c.Ω p → Shore b c p := by
    intro hz
    refine ⟨k.pos, e, z, hp.1, ?_⟩
    rw [e.Ω.eq_of_nhds] at hz
    rcases hz.eq_or_lt with eq | pos
    · exact ((EdgeAPI.Ω_zero_iff _ k.pos _).mp eq.symm).ge
    · exact ((EdgeAPI.Ω_pos_iff _ k.pos _).mp pos).le
  refine ⟨⟨?_, fun a => (mk a).vac, fun hd => ?_, fun a => (mk a.ge).outflow a⟩, mk⟩
  · have hy := ((Far.contDiffAt_y z.sp_ne).comp p (API.bend_cd _ o)).continuousAt
    exact (((EdgeAPI.contDiff_edgeWeight _).continuous.continuousAt.comp hy).mul hy).congr e.Ω.symm
  · have pos : 0 < c.Ω p := by
      rw [e.Ω.eq_of_nhds, EdgeAPI.Ω_pos_iff _ k.pos]
      rw [k.depth_outer o] at hd
      rarith [o.outerFacts.F_lower, hd]
    exact ⟨pos, (mk pos.le).temporal k.toSetup hd⟩

lemma course [SurfaceAPI] [SecondAPI] : ∃ δ, Course s i b c δ := by
  obtain ⟨ε, hε, inner⟩ := k.inner_strip
  let δ := min ε (1 / 10)
  have pos : 0 < δ := lt_min hε (by norm_num)
  have wide : band b δ ⊆ band b (1 / 10) :=
    fun _ hp => ⟨hp.1, (neg_le_neg (min_le_right ..)).trans hp.2⟩
  have ok {p} (hp : p ∈ band b δ) : Strip b c p := by
    rcases le_total (radius p) b.R with hx | hx
    · exact inner p ⟨hp.1, (neg_le_neg (min_le_left ..)).trans hp.2⟩ hx
    · exact (k.outer_strip (wide hp) hx).1
  refine ⟨δ, k, pos, k.cd, fun _ => k.before, k.at_zero, fun _ hp =>
    (ok hp).cont.continuousWithinAt, fun hp => (ok hp).early,
    fun hp => (ok hp.1).vac hp.2, fun hp => (ok hp.1).outflow, ?_, ?_⟩
  · exact ⟨_, k.pos, _, fun _ hp hx => ((k.outer_strip (wide hp.1) hx).2 hp.2.le).optics hp.2⟩
  · funext x
    have hs := ok ⟨k.before (x := x), by rw [depth_base]; exact neg_nonpos.mpr pos.le⟩
    have hz := (hs.early (depth_base _).le).1
    exact k.data (((hs.vac hz.le).self_of_nhds.sliced.self_of_nhds.smul
      (pow_pos (inv_pos.mpr hz) 2)).good)

end AlignedSetup

lemma Setup.fits [Lor.PathTheory] [Lor.LimitAPI] [Cau.DevAPI] [ConformalAPI]
    [EdgeAPI] [WeylAPI] [Static.API] [SurfaceAPI] [SecondAPI]
    (h : Setup s i b) : Fits s i b := by
  obtain ⟨_, k⟩ := h.glue
  obtain ⟨_, course⟩ := k.course
  obtain ⟨_, _, scene⟩ := course.exists_scene
  exact scene.fits h.seed

end

/-!
# Nonempty test

Also the provider for the whole Arc statement, `BoxArc.proof`.

To get a short test box, one wants some future (outward time) solution
through a neighborhood of the slice that has a static collar matching
the bent compactification out to Scri. Here we use the recoloring
lemma. Build the inside from a new quiet box, turning its time over.
We arrange beforehand that this turn matches the original box at
a sphere slightly in from the bend radius R. Since both the horizontal
data and the static model are matched around that radius, the
horizontal data there are time symmetric. This permits the match
(a "chamber" prescription). Thus for the outside we can copy
the original box, now as a future solution.

The original region cut off shortly after time zero serves for the
resulting test: on it the pasted solution matches or has strictly
positive defining function (as does the original solution in the
second case).
-/

section

/-! ## Turning a cap over -/

def reflect : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp ((-(ContinuousLinearMap.proj 0)).prod (spCLM 3))

def turn (c : Cartan.Cap) := c.pull reflect (fun _ => 1)

variable {p : V 4} {x : V 3} {c c' : Cartan.Cap}

lemma reflect_reflect (p) : reflect (reflect p) = p := by
  change tx (- - p 0) (sp (tx (- p 0) (sp p))) = p
  simp

lemma j_reflect (p) :
    jacmat reflect (reflect p) * jacmat reflect p = 1 := by
  rw [← jacmat_comp reflect.differentiableAt reflect.differentiableAt,
    show _ ∘ _ = id from funext reflect_reflect, jacmat_id]

lemma det_reflect (p) : (jacmat reflect p).det ≠ 0 := by
  have h := congrArg Matrix.det (j_reflect p)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

lemma j_time (p v) : (jacmat reflect p *ᵥ v) 0 = -v 0 := by
  rw [jacmat_mulVec, reflect.hasFDerivAt.fderiv]
  rfl

lemma reflect_slice (x) : reflect (tx 0 x) = tx 0 x := by
  change tx (-0) (sp (tx 0 x)) = _
  simp

lemma reflect_at (x) : Tendsto reflect (𝓝 (tx 0 x)) (𝓝 (tx 0 x)) := by
  simpa only [reflect_slice] using reflect.continuous.tendsto (tx 0 x)

lemma g_turn : (turn c).g = pullback reflect c.g := by
  funext p
  simp [turn, Cartan.Cap.pull]

lemma phys_turn : (turn c).physical = pullback reflect c.physical :=
  funext fun _ => c.pull_physical reflect one_ne_zero

lemma Ω_turn : (turn c).Ω p = c.Ω (reflect p) := one_mul _

lemma Ω_slice : (turn c).Ω (tx 0 x) = c.Ω (tx 0 x) := by rw [Ω_turn, reflect_slice]

def sound (c : Cartan.Cap) (p : V 4) :=
  ∀ᶠ q in 𝓝 p, c.Vacuum ∞ q

lemma sound_turn [CurvatureAPI] (h : sound c (tx 0 x)) : sound (turn c) (tx 0 x) := by
  filter_upwards [(reflect_at x).eventually h] with q hv
  have hs : Sliced ((turn c).g q) := by
    rw [g_turn]
    exact hv.sliced.self_of_nhds.pull_of_zero (det_reflect _) (fun v he => by rw [j_time, he, neg_zero])
  exact hv.pull (by decide) reflect.contDiff.contDiffAt (det_reflect _)
    contDiffAt_const one_ne_zero hs

lemma slice_turn [SecondAPI] (hv : c.Vacuum ∞ (tx 0 x)) (hz : c.Ω (tx 0 x) ≠ 0) :
    sliceData (turn c).physical 0 x = (sliceData c.physical 0).flipK x := by
  have time : jacmat reflect (tx 0 x) 0 0 < 0 := by
    simpa using (j_time (tx 0 x) (Pi.single 0 1)).trans_lt (by simp)
  rw [phys_turn, sliceData_pullback_neg (ψ := id)
    ((hv.toRegular.physical_isMetricAt hz).of_le (by decide))
    (hv.toRegular.physical_sliced hz) reflect.contDiff.contDiffAt (.of_forall reflect_slice)
    (det_reflect _) time, Data.pullback_id]

variable {d : Data}

structure Foot (c : Cartan.Cap) (d : Data) (x : V 3) : Prop where
  sound : sound c (tx 0 x)
  data : ∀ᶠ y in 𝓝 x, c.Ω (tx 0 y) = 1 ∧ sliceData c.physical 0 y = d y

lemma tendsto_slice : Tendsto (tx 0) (𝓝 x) (𝓝 (tx 0 x)) :=
  (continuous_const.tx continuous_id').tendsto _

lemma Foot.pos (h : Foot c d x) : 0 < c.Ω (tx 0 x) := by
  rw [h.data.self_of_nhds.1]
  exact zero_lt_one

lemma Foot.turn [SecondAPI] [CurvatureAPI] (h : Foot c d x) : Foot (turn c) d.flipK x := by
  refine ⟨sound_turn h.sound, ?_⟩
  filter_upwards [h.data, tendsto_slice.eventually h.sound] with y e hv
  exact ⟨Ω_slice.trans e.1,
    (slice_turn hv (by rw [e.1]; exact one_ne_zero)).trans (Data.flipK_congr e.2)⟩

lemma Foot.congr [SecondAPI] (h : Foot c' d x) (e : Germs c c' (tx 0 x)) : Foot c d x := by
  refine ⟨e.vacuum h.sound, ?_⟩
  filter_upwards [h.data, tendsto_slice.eventually e.near] with y hd e
  rwa [e.Ω.eq_of_nhds, sliceData_congr e.physical]

variable {b : Box}

structure Calm (b : Box) (d : Data) : Prop
    extends Quiet.Past ∞ 1 b.R d b.c b.K b.v where
  aligned : Aligned 1 b.R b.c

namespace Calm
variable (h : Calm b d)
include h

lemma pos : 0 < b.R := by rarith [h.radius]

lemma low (hx : rad x ≤ b.R) : rad x ≤ 10 * b.R := by rarith [hx, h.pos]

lemma foot (hx : rad x ≤ b.R) : Foot b.c d x :=
  let hp := h.bottom.mpr (h.low hx)
  ⟨h.vacuum hp, h.inner hp hx⟩

/-! ## Recolor at a sphere just in from radius R -/

omit h in
def Level (b : Box) (d : Data) (x : V 3) : Prop :=
  (∀ᶠ q in 𝓝 (tx 0 x), b.c.Ω q = 1) ∧ d =ᶠ[𝓝 x] d.flipK

lemma level [EdgeAPI] (e : rad x = b.R) : Level b d x := by
  have o : Static.Outer 1 x := ⟨zero_le_one, h.radius.trans_eq e.symm⟩
  have hx : rad x < 2 * b.R := by rarith [e, h.pos]
  have z := (EdgeAPI.inner h.radius o hx).1
  refine ⟨?_, ?_⟩
  · filter_upwards [z, h.aligned e.ge (h.low e.le)] with q hz h using h.2.trans hz
  · filter_upwards [(h.foot e.le).data, h.outer (h.bottom.mpr (h.low e.le)) e.ge,
      o.eventually, continuous_rad.continuousAt.eventually_lt_const hx] with y hy out oy hr
    have e : d y = Data.schwarzschild 1 y :=
      hy.2.symm.trans ((out.2 (hy.1.symm ▸ one_ne_zero)).trans (EdgeAPI.inner h.radius oy hr).2)
    rw [Data.flipK, Data.h, Data.k, e]
    exact Prod.ext rfl neg_zero.symm

lemma annulus [EdgeAPI] : ∃ r < b.R, ∀ x, r ≤ rad x → rad x ≤ b.R → Level b d x := by
  obtain ⟨a, ha, good⟩ := collar (isCompact_rad_le b.R) continuous_rad.neg.continuousOn
    (P := Level b d) (a := -b.R)
    (fun x hx le => by
      obtain ⟨e, g⟩ := h.level (le_antisymm hx (neg_le_neg_iff.mp le))
      exact (tendsto_slice.eventually e.eventually_nhds).and g.eventuallyEq_nhds)
  exact ⟨-a, neg_lt.mp ha, fun x hx hx' => good x hx' (neg_le.mp hx)⟩

lemma flat (hx : rad x ≤ b.R) (hl : Level b d x) : Foot b.c d.flipK x := by
  refine ⟨(h.foot hx).sound, ?_⟩
  filter_upwards [(h.foot hx).data, hl.2] with y e l using ⟨e.1, e.2.trans l⟩

variable [SecondAPI] [CurvatureAPI]

lemma chamber {r : ℝ} (hr : r < b.R) (hl : ∀ x, rad x = r → Level b d x) :
    Chamber ∞ b.R d b.K {x | rad x = r} (turn b.c).physical where
  compact := (isCompact_rad_le r).of_isClosed_subset (isClosed_eq continuous_rad continuous_const)
    (fun _ e => e.le)
  inner e :=
    let lt := e.trans_lt hr
    ⟨h.bottom.mpr (h.low lt.le), lt⟩
  vacuum {x} e := by
    have f := (h.foot (e.le.trans hr.le)).turn
    have hc := f.sound.self_of_nhds.cd_Ω.continuousAt
    filter_upwards [f.sound, hc.eventually_ne f.pos.ne'] with q hv hz
    exact ⟨(hv.toRegular.physical_isMetricAt hz).contDiffAt,
      hv.toRegular.physical_sliced hz, hv.ricci.self_of_nhds hz⟩
  data {x} e := by
    have f := (h.flat (e.le.trans hr.le) (hl _ e)).turn
    rw [Data.flipK_flipK] at f
    exact f.data.mono (fun _ => And.right)

end Calm

/-- Where a recolored cap c matches the chamber, turn c back. -/
lemma unturn (l : Calm.Level b d x)
    (hm : ∀ᶠ q in 𝓝 (tx 0 x), c.g q = (turn b.c).physical q ∧ c.Ω q = 1) :
    ∀ᶠ q in 𝓝 (tx 0 x), (turn c).g q = b.c.g q ∧ (turn c).Ω q = b.c.Ω q := by
  filter_upwards [l.1, (reflect_at x).eventually hm] with q eq e
  refine ⟨?_, Ω_turn.trans (e.2.trans eq.symm)⟩
  rw [g_turn, pullback, e.1, phys_turn, pullback, reflect_reflect, ← pull_mul, j_reflect, pull_one]
  simp [Cartan.Cap.physical, eq]

structure Fresh (b : Box) (d : Data) (c : Cartan.Cap) : Prop where
  foot {x : V 3} : rad x ≤ b.R → Foot c d.flipK x
  outer {x : V 3} : b.R ≤ rad x → Germs c b.c (tx 0 x)

namespace Calm

lemma fresh [EdgeAPI] [WeylAPI] [SecondAPI] [CurvatureAPI] [Recolor]
    (h : Calm b d) : ∃ c, Fresh b d c := by
  obtain ⟨r, hr, hl⟩ := h.annulus
  obtain ⟨c, K, v, past, aligned, matched⟩ :=
    Recolor.past (k := ∞) (by decide) le_rfl h.toPast
      (h.chamber hr (fun _ e => hl _ e.ge (e.le.trans hr.le)))
  have inside {x} (hx : rad x ≤ b.R) : Foot (turn c) d.flipK x :=
    let h' : Calm { b with c, K, v } d := ⟨past, aligned⟩
    (h'.foot hx).turn
  let S := {p : V 4 | p 0 = 0 ∧ radius p ≤ r}
  let T := {p : V 4 | p 0 = 0 ∧ r ≤ radius p}

  have ht : IsClosed {p : V 4 | p 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
  have hs : IsClosed S := ht.inter (isClosed_le cont_radius continuous_const)
  have ht : IsClosed T := ht.inter (isClosed_le continuous_const cont_radius)
  have overlap : ∀ p ∈ S, p ∈ T → Germs (turn c) b.c p := by
    intro p a b'
    obtain ⟨x, rfl⟩ := represent a.1
    have e : rad x = r := by simpa using le_antisymm a.2 b'.2
    have hx := e.le.trans hr.le
    exact germs (inside hx).sound (h.foot hx).sound
      (unturn (hl _ e.ge hx) (matched x e))
  obtain ⟨u, hm, hn⟩ := paste hs ht overlap
  refine ⟨u, ?_, fun hx => hn _ ⟨rfl, by rw [radius_tx]; exact hr.le.trans hx⟩⟩
  intro x hx
  rcases le_total (rad x) r with lt | gt
  · exact (inside hx).congr (hm _ ⟨rfl, by simpa⟩)
  · exact (h.flat hx (hl x gt hx)).congr (hn _ ⟨rfl, by simpa⟩)

end Calm

/-! ## Short box -/

def clock (t : ℝ) (p : V 4) := t - p 0

lemma clock_cd (t) : ContDiff ℝ ∞ (clock t) := contDiff_const.sub (contDiff_apply ..)

lemma clock_top (hs : Sliced (c.g p)) (t) :
    let v := gradUp c.g (clock t) p
    0 < v 0 ∧ bil (c.g p) v v < 0 := by
  have dc (w) : fderiv ℝ (clock t) p w = -w 0 := by
    let τ : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    rw [show clock t = fun q => t - τ q from rfl, (τ.hasFDerivAt.const_sub t).fderiv]
    rfl
  intro v
  have pos : 0 < v 0 := by
    have e : (fun i => pd i (clock t) p) = -(Pi.single 0 1) := by
      funext i; simp [pd, dc, Pi.single_apply, eq_comm]
    unfold v gradUp
    rw [e, Matrix.mulVec_neg, Matrix.mulVec_single_one]
    exact neg_pos.mpr hs.inv_neg
  exact ⟨pos, (df hs (clock t) v).symm.trans_lt ((dc v).trans_lt (neg_neg_of_pos pos))⟩

def short (b : Box) (c : Cartan.Cap) (t : ℝ) : Box :=
  { b with
    c
    K := b.K ∩ {p | p 0 ≤ t}
    w := clock t }

namespace Calm
variable (h : Calm b d) (f : Fresh b d c)
include h f

structure Here (b : Box) (c : Cartan.Cap) (p : V 4) : Prop where
  sound : sound c p
  same : Germs c b.c p ∨ (0 < c.Ω p ∧ 0 < b.c.Ω p)

lemma here (hp : p ∈ b.K) (ht : p 0 ≤ 0) : ∀ᶠ q in 𝓝 p, Here b c q := by
  have ne : p ≠ b.v := by rintro rfl; exact h.time_pos.not_ge ht
  obtain ⟨x, rfl⟩ := represent
    (le_antisymm ht ((h.local_iff hp ne).self_of_nhds.mp hp).1)
  rcases le_total b.R (rad x) with hx | hx
  · have e := f.outer hx
    filter_upwards [(e.vacuum (h.vacuum hp)).eventually_nhds, e.near] with q hv eq
    exact ⟨hv, .inl eq⟩
  · have a := f.foot hx
    have o := h.foot hx
    filter_upwards [a.sound.eventually_nhds,
      a.sound.self_of_nhds.cd_Ω.continuousAt.eventually_const_lt a.pos,
      o.sound.self_of_nhds.cd_Ω.continuousAt.eventually_const_lt o.pos] with q hv pa po
    exact ⟨hv, .inr ⟨pa, po⟩⟩

omit h f in
lemma Here.nonneg (he : Here b c p) : 0 ≤ b.c.Ω p ↔ 0 ≤ c.Ω p := by
  rcases he.same with e | ⟨a, b⟩
  · rw [e.Ω.eq_of_nhds]
  · exact iff_of_true b.le a.le

lemma future [SecondAPI] :
    ∃ b', Box.Future b' d.flipK ∧ b'.R = b.R := by
  obtain ⟨a, ha, wide⟩ := collar h.compact (continuous_apply 0).continuousOn (a := 0)
    (P := fun p => ∀ᶠ q in 𝓝 p, Here b c q)
    (fun _ hp ht => (h.here f hp ht).eventually_nhds)
  obtain ⟨t, pos, ht⟩ := exists_between (lt_min ha h.time_pos)
  have ok {p} (hp : p ∈ (short b c t).K) := wide p hp.1 (hp.2.trans (lt_min_iff.mp ht).1.le)
  have ne {p} (hp : p ∈ (short b c t).K) : p ≠ b.v := by
    rintro rfl
    exact (lt_min_iff.mp ht).2.not_ge hp.2
  have hv {p} (hp : p ∈ (short b c t).K) := (ok hp).self_of_nhds.sound
  refine ⟨short b c t, ⟨⟨fun hp => hv hp, h.mass, h.radius,
    fun _ hx => (f.foot hx).data, ?_⟩, ?_, ?_⟩, rfl⟩
  · intro x hp hx
    filter_upwards [h.outer hp.1 hx, tendsto_slice.eventually (f.outer hx).near] with y ho e
    change c.Ω _ = _ ∧ (c.Ω _ ≠ _ → sliceData c.physical _ _ = _)
    rw [e.Ω.eq_of_nhds, sliceData_congr e.physical]
    exact ho
  · intro x hx hx'
    filter_upwards [h.aligned hx hx', (f.outer hx).g, (f.outer hx).Ω] with q ha g z
    exact ⟨g.trans ha.1, z.trans ha.2⟩
  · refine ⟨h.compact.inter_right (isClosed_le (continuous_apply _) continuous_const), ?_, ?_,
      fun _ => .of_forall (fun _ => (clock_cd t).contDiffAt), ?_, ?_⟩
    · intro p hp
      filter_upwards [h.local_iff hp.1 (ne hp), ok hp] with q e k
      change q ∈ b.K ∧ q 0 ≤ t ↔ _ ∧ 0 ≤ c.Ω q ∧ 0 ≤ t - q 0
      rw [e, k.nonneg, and_assoc, sub_nonneg]
    · intro p hp hz
      rcases (ok hp).self_of_nhds.same with e | e
      · exact e.outflow (h.scri hp.1 (ne hp) (e.Ω.eq_of_nhds.symm.trans hz))
      · exact (e.1.ne' hz).elim
    · intro p hp hz
      exact ⟨pos.trans_eq (sub_eq_zero.mp hz),
        clock_top (hv hp).self_of_nhds.sliced.self_of_nhds t⟩
    · intro x
      change _ ∧ 0 ≤ t ↔ _
      rw [and_iff_left pos.le]
      exact h.bottom

end Calm

public theorem proof
    [Lor.PathTheory] [Lor.LimitAPI] [Cau.DevAPI] [ConformalAPI]
    [EdgeAPI] [WeylAPI] [Static.API] [SurfaceAPI] [SecondAPI]
    [CurvatureAPI] [Recolor] : ArcAPI where
  quiet hs h := (setup_quiet hs h).fits
  window hs h := (setup_test hs h).fits
  early_metric := Early.info
  exists_test {s} hs := by
    obtain ⟨b, ⟨past, aligned⟩, hr⟩ := hs.2
    have h : Calm b s.d.flipK := ⟨past, aligned⟩
    obtain ⟨c, fresh⟩ := h.fresh
    obtain ⟨b', future, e⟩ := h.future fresh
    rw [Data.flipK_flipK] at future
    exact ⟨b', future, hr.trans_eq e.symm⟩

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.BoxArc.proof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.BoxArc
