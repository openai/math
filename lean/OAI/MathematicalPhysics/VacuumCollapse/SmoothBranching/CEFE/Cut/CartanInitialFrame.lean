module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Slice frames and gauges

Spacelike spatial legs, canonical Cauchy data readout, choice of physical gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Matrix
open Cartan

open SmoothBranching.Extensions
open scoped PolyFamily VRing

/-! ## Legs -/

lemma m_comm (u v : V 4) : mdot u v = mdot v u := by vring

lemma m_smul (c : ℝ) (u v : V 4) : mdot u (c • v) = c * mdot u v := by vring

lemma m_smul_left (c : ℝ) (u v : V 4) : mdot (c • u) v = c * mdot u v := by vring

lemma m_add (u v w : V 4) : mdot u (v + w) = mdot u v + mdot u w := by vring

lemma m_sub (u v w : V 4) : mdot u (v - w) = mdot u v - mdot u w := by vring

lemma m_tx (a b : ℝ) (v w : V 3) : mdot (tx a v) (tx b w) = -(a*b) + v ⬝ᵥ w := by
  rw [dotProduct, Fin.sum_univ_three]; vring

def T : V 4 := tx 1 0

lemma T_axis : T = Pi.single 0 1 := by ext i; fin_cases i <;> rfl

lemma time_T : timelike T := T_axis ▸ timelike_axis

lemma m_T (u : V 4) : mdot T u = -u 0 := by vring

def columns (l : Sp3 (V 4)) : Mat 4 3 := Matrix.of fun j i => l i j

lemma columns_col (l : Sp3 (V 4)) (i : Fin 3) : (columns l).col i = l i := rfl

lemma column_gram (l : Sp3 (V 4)) (i j : Fin 3) :
    pull (eta 4) (columns l) i j = mdot (l i) (l j) := by
  rw [pull_apply, columns_col, columns_col, mdot_eq_bil]

lemma col_T (n : V 4) (l : Sp3 (V 4)) : (columns3 n l).col 0 = n := rfl

lemma col_S (n : V 4) (l : Sp3 (V 4)) (i : Fin 3) : (columns3 n l).col i.succ = l i := by
  fin_cases i <;> rfl

lemma gram_leg (a : RawSp) (i j : Fin 3) :
    a.gram i j = mdot (a.leg i) (a.leg j) :=
  column_gram _ i j

structure Legs (h : Mat 3 3) (n : V 4) (l : Sp3 (V 4)) : Prop where
  pos : h.PosDef
  gram (i j : Fin 3) : mdot (l i) (l j) = h i j
  time : timelike n
  unit : mdot n n = -1
  perp (i : Fin 3) : mdot n (l i) = 0

local notation "cone" => Cone.minkowski 4

variable {h : Mat 3 3} {n : V 4} {l : Sp3 (V 4)} {a : RawSp}

lemma cone_ok : (cone).Good := Cone.good_minkowski 4

lemma normal_eq (ha : a.Spacelike) : a.N = (cone).normal a.mat := by
  rw [cone_ok.normal_eq ha (timelike_iff_time.mp time_T), projPerp_mulVec]
  simp only [RawSp.N, timeUnit, proj, ← mulVec_mulVec, mdot_eq_bil]; rfl

lemma legs_raw (ha : a.Spacelike) : Legs a.gram a.N a.leg := by
  rw [normal_eq ha]
  exact ⟨ha, fun i j => (gram_leg a i j).symm,
    timelike_iff_time.mpr (cone_ok.normal_time ha),
    (mdot_eq_bil ..).trans (cone_ok.normal_unit ha),
    fun i => (mdot_eq_bil ..).trans (cone_ok.normal_perp_col ha i)⟩

lemma legs_adm (hh : h.PosDef) : Legs h T (admLeg h) := by
  refine ⟨hh, fun i j => ?_, time_T, m_T T, fun i => ?_⟩
  · rw [admLeg, admLeg, m_tx, zero_mul, neg_zero, zero_add]
    exact congrFun (congrArg (· i) (cholesky_spec hh)) j
  · rw [m_T, admLeg, tx_zero, neg_zero]

namespace Legs

variable (g : Legs h n l)
include g

lemma perp' (i : Fin 3) : mdot (l i) n = 0 := (m_comm ..).trans (g.perp i)

lemma pull_eq : pull (eta 4) (columns l) = h := by ext; rw [column_gram, g.gram]

lemma pos_pull : (pull (eta 4) (columns l)).PosDef := g.pull_eq.symm ▸ g.pos

lemma det : (columns3 n l).det ≠ 0 := by
  have he : columns3 n l = prependCol n (columns l) := by
    ext i j; fin_cases j <;> rfl
  rw [he]
  exact transversality_of_spacelike g.pos_pull
    (by rw [← mdot_eq_bil, g.unit]; norm_num)
    (by intro hn; exact (show (0:ℝ) ≠ -1 by norm_num) (by
      rw [← g.unit, hn, mdot_eq_bil, bil_zero_right]))

lemma normal : n = (cone).normal (columns l) := by
  refine cone_ok.normal_unique g.pos_pull (timelike_iff_time.mp g.time)
    ((mdot_eq_bil ..).symm.trans g.unit) ?_
  intro v
  change bil (eta 4) _ _ = 0
  have he : columns l *ᵥ v = ∑ i, v i • l i := by
    ext j
    rw [Finset.sum_apply, mulVec, dotProduct]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  rw [he]
  simp only [bil_sum_right, bil_smul_right, ← mdot_eq_bil, g.perp, mul_zero,
    Finset.sum_const_zero]

lemma raw_gram (e : a.leg = l) : a.gram = h := by
  ext; rw [gram_leg, e, g.gram]

lemma raw_space (e : a.leg = l) : a.Spacelike := by
  rw [RawSp.Spacelike, g.raw_gram e]; exact g.pos

lemma raw_N (e : a.leg = l) : a.N = n := by
  rw [normal_eq (g.raw_space e), g.normal, ← e]; rfl

lemma matrix_ext {P Q : Mat 4 4}
    (e : P *ᵥ n = Q *ᵥ n) (b : ∀ i, P *ᵥ l i = Q *ᵥ l i) : P = Q := by
  have cm (m : Mat 4 4) (i) : (m * columns3 n l).col i = m *ᵥ (columns3 n l).col i := rfl
  have hm : P * columns3 n l = Q * columns3 n l := by
    refine Matrix.ext fun i j => congrFun (show (P * _).col j = (Q * _).col j from ?_) i
    rw [cm, cm]
    cases j using Fin.cases
    · exact e
    · rw [col_S, b]
  simpa only [Matrix.mul_assoc, mat_mul_inv g.det, mul_one] using congrArg (· * (columns3 n l)⁻¹) hm

end Legs

/-! ## Aligning a frame -/

lemma sign_mul {f : ℝ} (hf : f ≠ 0) : f / |f| * f = |f| := by
  rw [div_mul_eq_mul_div, ← sq, ← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hf)]

lemma sign_sq {f : ℝ} (hf : f ≠ 0) : (f / |f|) ^ 2 = 1 := by
  rw [div_pow, sq_abs, div_self (pow_ne_zero _ hf)]

lemma pos_scale (hh : h.PosDef) {f : ℝ} (hf : f ≠ 0) : (f^2 • h).PosDef := hh.smul (by positivity)

namespace Legs

variable {f : ℝ} (g : Legs h n l)
include g

local notation "Q" => legLor f n l h

lemma lor_mul :
    Q * columns3 n l =
      columns3 ((f / |f|) • T) (fun i => f⁻¹ • admLeg (f^2 • h) i) := by
  rw [legLor, Matrix.mul_assoc, mat_inv_mul g.det, mul_one]
  congr 1
  ext i; cases i using Fin.cases <;> simp [T]

lemma lor_n : Q *ᵥ n = (f / |f|) • T :=
  congrArg (fun A => A.col 0) g.lor_mul

lemma lor_leg (i : Fin 3) : Q *ᵥ l i = f⁻¹ • admLeg (f^2 • h) i := by
  rw [← col_S n l i]
  change (Q * columns3 n l).col i.succ = _
  rw [g.lor_mul, col_S]

lemma lor_iso (hf : f ≠ 0) : pull (eta 4) Q = eta 4 := by
  have gg := legs_adm (pos_scale g.pos hf)
  have hm : pull (pull (eta 4) Q) (columns3 n l) = pull (eta 4) (columns3 n l) := by
    ext i j
    rw [pull_apply, bil_pull, ← mdot_eq_bil, pull_apply, ← mdot_eq_bil]
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [col_T, col_S, g.lor_n, g.lor_leg, m_smul, m_smul_left, gg.gram, gg.perp, gg.unit,
        gg.perp', g.gram, g.unit, g.perp, g.perp', mul_zero, Matrix.smul_apply, smul_eq_mul]
    · rw [← mul_assoc, ← sq, sign_sq hf, one_mul]
    · field_simp
  have hh := congrArg (fun a => pull a (columns3 n l)⁻¹) hm
  simpa only [pull_pull_inv _ g.det] using hh

lemma future (hf : f ≠ 0) (b : V 4) : FutureGauge (parabolic f Q b) := by
  refine futureGauge_of_time (isGauge_parabolic b hf (g.lor_iso hf)) g.time ?_
  rw [gaugeM, parabolic_factor, parabolic_quotientMap, smul_mulVec, g.lor_n, smul_smul, mul_comm,
    sign_mul hf]
  exact time_T.smul (abs_pos.mpr hf)

end Legs

/-! ## Smoothness -/

variable {k : ℕ∞ω}

def slotsLeg : RawSp →L[ℝ] Sp3 (V 4) :=
  LinearMap.toContinuousLinearMap ⟨⟨RawSp.leg, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def legCL (j : Fin 3) : RawSp →L[ℝ] V 4 :=
  (ContinuousLinearMap.proj j).comp slotsLeg

lemma cd_leg : ContDiff ℝ k RawSp.leg := slotsLeg.contDiff

lemma cd_mat : ContDiff ℝ k RawSp.mat :=
  (LinearMap.toContinuousLinearMap
    (⟨⟨RawSp.mat, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : RawSp →ₗ[ℝ] Mat 4 3)).contDiff

lemma cd_gram : ContDiff ℝ k RawSp.gram :=
  (cd_mat.matrix_transpose.matrix_mul contDiff_const).matrix_mul cd_mat

lemma cd_I : ContDiff ℝ k RawSp.I := contDiff_fst
lemma cd_Ω : ContDiff ℝ k (fun a : RawSp => a.I.Ω) := cd_I.fst

lemma open_spacelike : IsOpen {a : RawSp | a.Spacelike} :=
  isOpen_iff_mem_nhds.mpr fun _ ha =>
    (cd_gram (k := 0)).continuous.continuousAt.tendsto.eventually_posDef ha
      (Eventually.of_forall fun _ => (isSymm_eta _).pull _)

lemma open_inside : IsOpen {a : RawSp | a.Inside} :=
  open_spacelike.inter (isOpen_ne_fun (cd_Ω (k := 0)).continuous continuous_const)

lemma cd_N (ha : a.Spacelike) : ContDiffAt ℝ k RawSp.N a := by
  have c : ContDiffAt ℝ k (fun a : RawSp => (cone).normal a.mat) a :=
    Cone.contDiffAt_normal continuousAt_const contDiffAt_const cd_mat.contDiffAt cone_ok ha
  exact c.congr_of_eventuallyEq (Eventually.mono (open_spacelike.mem_nhds ha) fun _ => normal_eq)

lemma cd_admLeg (hp : h.PosDef) : ContDiffAt ℝ k admLeg h :=
  contDiffAt_pi.mpr fun i =>
    contDiffAt_const.tx ((contDiffAt_cholesky hp).matrix_col i)

section

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {x : S}

lemma cd_columns {n : S → V 4} {l : S → Sp3 (V 4)}
    (hn : ContDiffAt ℝ k n x) (hl : ContDiffAt ℝ k l x) :
    ContDiffAt ℝ k (fun z => columns3 (n z) (l z)) x := by
  refine contDiffAt_matrix.mpr fun i j => ?_
  cases j using Fin.cases
  · exact contDiffAt_pi.mp hn i
  · rename_i j
    simp only [show ∀ z, columns3 (n z) (l z) i j.succ = _ from
      fun z => congrFun (col_S (n z) (l z) j) i]
    exact contDiffAt_pi.mp (contDiffAt_pi.mp hl j) i

lemma cd_abs {f : S → ℝ} (hf : ContDiffAt ℝ k f x) (hne : f x ≠ 0) :
    ContDiffAt ℝ k (fun z => |f z|) x := by
  simpa only [Real.sqrt_sq_eq_abs] using (hf.pow 2).sqrt (pow_ne_zero 2 hne)

lemma cd_lor {f : S → ℝ} {n : S → V 4} {l : S → Sp3 (V 4)} {h : S → Mat 3 3}
    (hf : ContDiffAt ℝ k f x) (hne : f x ≠ 0)
    (hn : ContDiffAt ℝ k n x) (hl : ContDiffAt ℝ k l x) (hh : ContDiffAt ℝ k h x)
    (g : Legs (h x) (n x) (l x)) :
    ContDiffAt ℝ k (fun z => legLor (f z) (n z) (l z) (h z)) x := by
  refine (cd_columns ((hf.div (cd_abs hf hne) (abs_ne_zero.mpr hne)).tx contDiffAt_const)
    (contDiffAt_pi.mpr fun i => (hf.inv hne).smul ?_)).matrix_mul
      ((cd_columns hn hl).matrix_inv g.det)
  exact contDiffAt_pi.mp ((cd_admLeg (pos_scale g.pos hne)).comp x ((hf.pow 2).smul hh)) i

lemma cd_parts3 {u : V 3 → S} {z : V 3} (hu : ContDiffAt ℝ (k+1) u z) :
    ContDiffAt ℝ k (parts3 u) z :=
  contDiffAt_pi.mpr fun i => hu.pd i le_rfl

lemma cd_bend {a : S → RawSp} {da : S → Sp3 RawSp}
    (ha : ContDiffAt ℝ k a x) (hp : (a x).Spacelike)
    (hd : ContDiffAt ℝ k da x) :
    ContDiffAt ℝ k (fun z => bend (a z) (da z)) x := by
  have aux : ContDiff ℝ k (fun z : V 4 × RawSp × Sp3 RawSp =>
      Matrix.of fun i j => -mdot z.1 ((z.2.2 i).leg j + (z.2.1.A i).γ.act (z.2.1.leg j))) := by
    poly_fam
  exact aux.contDiffAt.comp x (((cd_N hp).comp x ha).prodMk (ha.prodMk hd))

lemma cd_mdot {v w : S → V 4} (hv : ContDiffAt ℝ k v x) (hw : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (fun z => mdot (v z) (w z)) x := by poly_fam <;> assumption

end

def readB (a : RawSp) (da : Sp3 RawSp) :=
  bend a da - (mdot a.N a.I.n / a.I.Ω) • a.gram

lemma selectorSlot_eq (a : RawSp) (da : Sp3 RawSp) :
    selectorSlot a da =
      ((a.I.Ω⁻¹ ^ 2) • a.gram, (|a.I.Ω|⁻¹ / 2) • (readB a da + (readB a da)ᵀ)) := rfl

attribute [local irreducible] RawSp.gram
lemma cd_selectorSlot (ha : a.Inside) (da : Sp3 RawSp) :
    ContDiffAt ℝ k (fun z => selectorSlot z.1 z.2) (a,da) := by
  have hi := (cd_I (k := k)).contDiffAt.fun_comp (a,da) contDiffAt_fst
  have cg := (cd_gram (k := k)).contDiffAt.fun_comp (a,da) contDiffAt_fst
  have cb : ContDiffAt ℝ k (fun z => readB z.1 z.2) (a,da) := (cd_bend contDiffAt_fst ha.1
    contDiffAt_snd).sub
      (((cd_mdot ((cd_N ha.1).fun_comp _ contDiffAt_fst) hi.snd.fst).div hi.fst ha.2).smul cg)
  simp only [selectorSlot_eq]
  exact (((hi.fst.inv ha.2).pow _).smul cg).prodMk
    ((((cd_abs hi.fst ha.2).inv (abs_ne_zero.mpr ha.2)).div_const _).smul (cb.add cb.matrix_transpose))

variable {u : V 3 → RawSp} {x : V 3}

lemma selector_h (u : V 3 → RawSp) (x : V 3) :
    (selector u).h x = (u x).I.Ω⁻¹ ^ 2 • (u x).gram := rfl

lemma selector_valid (hi : (u x).Inside) : (selector u).ValidAt x := by
  have hh := pos_scale hi.1 (inv_ne_zero hi.2)
  refine ⟨hh, Matrix.IsSymm.smul ?_ _⟩
  exact (transpose_add ..).trans (by rw [transpose_transpose, add_comm])

lemma near_inside (hu : ContinuousAt u x) (hi : (u x).Inside) :
    ∀ᶠ z in 𝓝 x, (u z).Inside := hu (open_inside.mem_nhds hi)

lemma cd_selector (hu : ContDiffAt ℝ (k+1) u x) (hi : (u x).Inside) :
    DataAt k (selector u) x :=
  ⟨(cd_selectorSlot hi _).comp₂ (hu.of_le le_self_add) (cd_parts3 hu),
   (near_inside hu.continuousAt hi).mono fun _ => selector_valid⟩

/-! ## Gauge transformations -/

lemma cd_gaugeSpAt (h : Mat 6 6) (hg : IsGauge h) (dh : Sp3 (Mat 6 6)) (a : RawSp) :
    ContDiffAt ℝ k (fun z => gaugeSpAt z.1 z.2.1 z.2.2) (h,dh,a) := by
  have hc : ContDiffAt ℝ k Prod.fst (h,dh,a) := contDiffAt_fst
  have hd : ContDiffAt ℝ k Prod.snd (h,dh,a) := contDiffAt_snd
  exact (cd_gaugeI hc hd.snd.fst).prodMk
    ((contDiffAt_pi.mpr fun i =>
        cd_gaugeA hc hg.det_ne (contDiffAt_pi.mp hd.fst i)
          (contDiffAt_pi.mp hd.snd.snd.fst i)).prodMk
      (contDiffAt_pi.mpr fun i =>
        cd_gaugeR hc hg (contDiffAt_pi.mp hd.snd.snd.snd i)))

variable {H G : V 3 → Mat 6 6}

lemma cd_gaugeSp (hu : ContDiffAt ℝ k u x) (hh : ContDiffAt ℝ (k+1) H x)
    (hg : IsGauge (H x)) : ContDiffAt ℝ k (gaugeSp u H) x :=
  (cd_gaugeSpAt _ hg _ _).comp₂ (hh.of_le le_self_add) ((cd_parts3 hh).prodMk hu)

lemma diff_gaugeSp (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
    (hg : IsGauge (H x)) : DifferentiableAt ℝ (gaugeSp u H) x := by
  have dp := (cd_parts3 (k := 1) hh).differentiableAt (by decide)
  have da := (cd_gaugeSpAt (k := 1) _ hg (parts3 H x) (u x)).differentiableAt (by decide)
  exact da.comp x ((hh.differentiableAt (by decide)).prodMk (dp.prodMk hu))

lemma gaugeSp_leg (hh : DifferentiableAt ℝ H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (u : V 3 → RawSp) (i : Fin 3) :
    (gaugeSp u H x).leg i = gaugeM (H x) *ᵥ (u x).leg i :=
  (Cov.gaugeA_slots hh hg ((u x).A i) i).2.1

lemma gaugeSp_one (u : V 3 → RawSp) : gaugeSp u (fun _ => 1) = u := by
  funext x
  simp only [gaugeSp, gaugeSpAt, parts3, pd_const, Cov.gaugeI_one, Cov.gaugeA_one, Cov.gaugeR_one]
  rfl

lemma gaugeSp_comp (hh : DifferentiableAt ℝ H x)
    (hhg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
    (hg : DifferentiableAt ℝ G x) (hgg : ∀ᶠ z in 𝓝 x, IsGauge (G z))
    (u : V 3 → RawSp) :
    gaugeSp (gaugeSp u H) G x = gaugeSp u (fun z => G z * H z) x :=
  Prod.ext (Cov.gaugeI_mul ..).symm
    (Prod.ext (funext fun _ => Cov.gaugeA_comp hh hg hhg ..)
      (funext fun _ => (Cov.gaugeR_mul hgg.self_of_nhds hhg.self_of_nhds ..).symm))

lemma gaugeSp_inv (hh : DifferentiableAt ℝ H x) (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    gaugeSp (gaugeSp u H) (fun z => (H z)⁻¹) x = u x := by
  rw [gaugeSp_comp hh hg (hh.matrix_inv hg.self_of_nhds.det_ne) (hg.mono fun _ h => h.inv),
    gaugeSp_congr rfl (hg.mono fun _ h => mat_inv_mul h.det_ne), gaugeSp_one]

lemma unsplitSpAt_congr {v : V 3 → RawSp} (he : u =ᶠ[𝓝 x] v) (y : V 4) :
    unsplitSpAt u x y = unsplitSpAt v x y := by
  rw [unsplitSpAt, unsplitSpAt, he.eq_of_nhds, parts3_congr (he.mono fun _ => congrArg RawSp.I),
    parts3_congr (he.mono fun _ => congrArg RawSp.A), parts3_congr (he.mono fun _ => congrArg RawSp.r)]

def cylinder (u : V 3 → RawSp) (z : V 4) : Raw := (u (sp z)).incl

lemma diff_cylinder (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (cylinder u) (tx 0 x) := by
  have ci : ContDiff ℝ 1 RawSp.incl := by poly_fam
  have du : DifferentiableAt ℝ u (sp (tx 0 x)) := by simpa
  exact (ci.differentiable (by decide) _).comp _ (du.comp _ differentiableAt_id.sp)

lemma cut_cylinder (u : V 3 → RawSp) : cutSp (cylinder u) 0 = u := by
  funext x
  simp only [cutSp, cylinder, sp_tx]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  fin_cases i <;> rfl

lemma unsplit_gaugeSp [TransformAPI]
    (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) (y : V 4) :
    unsplitSpAt (gaugeSp u H) x (gaugeY (H x) y) =
      gaugeResSp (H x) (unsplitSpAt u x y) := by
  let G := H ∘ sp (n := 3)
  let Y : Current := fun _ => y
  have gc : ContDiffAt ℝ 2 G (tx 0 x) :=
    ContDiffAt.comp _ (by simpa) contDiffAt_id.sp
  have tsp : Tendsto sp (𝓝 (tx 0 x)) (𝓝 x) := by
    simpa using (continuousAt_id (x := tx 0 x)).sp.tendsto
  have gg : ∀ᶠ z in 𝓝 (tx 0 x), IsGauge (G z) :=
    tsp.eventually hg
  have gu : (fun z => G (tx 0 z)) = H := by simp [G]
  have e : cutSp (gaugeRaw (cylinder u) G) 0 =ᶠ[𝓝 x] gaugeSp u H := by
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually
      (gc.eventually (by decide))] with z cz
    simp only [id_eq] at cz
    rw [cut_gaugeRaw _ (cz.differentiableAt (by decide)), cut_cylinder, gu]
  have h := congrArg Res.spatial (unsplit_gaugeRaw (diff_cylinder hu) gc gg Y)
  have d := Cov.diff_gaugeRaw (diff_cylinder hu) gc gg
  rw [← unsplitSpAt_cut d, unsplitSpAt_congr e] at h
  have aux := unsplitSpAt_cut (diff_cylinder hu) Y
  rw [cut_cylinder] at aux
  rw [show y = Y 0 from rfl, ← congrFun gu x, aux]
  exact h

lemma gaugeResSp_zero [TransformAPI] (h : Mat 6 6) : gaugeResSp h 0 = 0 :=
  congrArg Res.spatial (linear_gaugeRes h).map_zero

lemma exact_gaugeSp [TransformAPI] {κ : ℝ} {y : V 4}
    (hu : DifferentiableAt ℝ u x) (hh : ContDiffAt ℝ 2 H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z))
    (h : ExactSp u κ x y) :
    ExactSp (gaugeSp u H) κ x (gaugeY (H x) y) :=
  ⟨(gaugeI_dot _ hg.self_of_nhds _).trans h.normEq, by
    rw [← unsplitSpAt_zero_iff, unsplit_gaugeSp hu hh hg, unsplitSpAt_zero_iff.mpr h.cons,
      gaugeResSp_zero]⟩

/-! ## Bend transformation -/

def legD (u : V 3 → RawSp) (x : V 3) (i j : Fin 3) :=
  pd i (fun z => (u z).leg j) x + ((u x).A i).γ.act ((u x).leg j)

def bent (u : V 3 → RawSp) (x : V 3) := bend (u x) (parts3 u x)

lemma bent_apply (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    bent u x i j = -mdot (u x).N (legD u x i j) := by
  have e : pd i (fun z => (u z).leg j) x = (parts3 u x i).leg j :=
    pd_clm_comp (legCL j) hu
  rw [legD, e]
  rfl

structure Change (H : V 3 → Mat 6 6) (x : V 3) : Prop where
  cd : ContDiffAt ℝ 2 H x
  fg : ∀ᶠ z in 𝓝 x, FutureGauge (H z)

namespace Change

local notation "v" => gaugeSp u H
local notation "f" => factor (H x)
local notation "Q" => quotientMap (H x)
local notation "b" => shift (H x)

variable (c : Change H x)
include c

lemma gs : ∀ᶠ z in 𝓝 x, IsGauge (H z) := c.fg.mono fun _ => FutureGauge.gauge

lemma g : IsGauge (H x) := c.gs.self_of_nhds

lemma ne : f ≠ 0 := c.g.factor_ne

lemma near : ∀ᶠ z in 𝓝 x, Change H z :=
  ((c.cd.eventually (by decide)).and c.fg.eventually_nhds).mono fun _ h => ⟨h.1,h.2⟩

lemma diff : DifferentiableAt ℝ H x := c.cd.differentiableAt (by decide)

lemma map (r s : V 4) : mdot (Q *ᵥ r) (Q *ᵥ s) = mdot r s :=
  Cov.mdot_map c.g.quotientMap_pull ..

lemma omega : (v x).I.Ω = f * (u x).I.Ω := gaugeI_Ω _ c.g

lemma leg (j : Fin 3) : (v x).leg j = f • (Q *ᵥ (u x).leg j) :=
  (gaugeSp_leg c.diff c.gs u j).trans (smul_mulVec ..)

lemma gram : (v x).gram = f^2 • (u x).gram := by
  ext
  rw [gram_leg, c.leg, c.leg, m_smul, m_smul_left, c.map, Matrix.smul_apply, gram_leg,
    smul_eq_mul, sq, mul_assoc]

lemma space (hs : (u x).Spacelike) : (v x).Spacelike := by
  rw [RawSp.Spacelike, c.gram]
  exact pos_scale hs c.ne

lemma inside (hi : (u x).Inside) : (v x).Inside :=
  ⟨c.space hi.1, by rw [c.omega]; exact mul_ne_zero c.ne hi.2⟩

lemma N (hs : (u x).Spacelike) : (v x).N = (f / |f|) • (Q *ᵥ (u x).N) := by
  have gl := legs_raw hs
  refine Legs.raw_N (h := (v x).gram)
    ⟨c.space hs, fun i j => (gram_leg _ i j).symm, ?_, ?_, ?_⟩ rfl
  · rw [div_eq_inv_mul, mul_smul, ← smul_mulVec]
    exact (c.fg.self_of_nhds.future _ gl.time).smul (inv_pos.mpr (abs_pos.mpr c.ne))
  · rw [m_smul, m_smul_left, c.map, gl.unit, ← mul_assoc, ← sq, sign_sq c.ne, one_mul]
  · intro i
    rw [c.leg, m_smul, m_smul_left, c.map, gl.perp, mul_zero, mul_zero]

lemma legD_eq (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    legD v x i j = pd i (fun z => factor (H z)) x • (Q *ᵥ (u x).leg j) +
      f • (Q *ᵥ (legD u x i j + (skew ((u x).leg i) b).act ((u x).leg j))) := by
  have dl : DifferentiableAt ℝ (fun z => (u z).leg j) x :=
    (legCL j).differentiableAt.comp x hu
  have de : (fun z => (v z).leg j) =ᶠ[𝓝 x]
      fun z => factor (H z) • (quotientMap (H z) *ᵥ (u z).leg j) :=
    c.near.mono fun _ cz => cz.leg j
  have dg : ((v x).A i).γ.mat * Q =
      Q * (((u x).A i).γ + skew ((u x).leg i) b).mat - pd i (fun z => quotientMap (H z)) x :=
    (Cov.gaugeA_slots c.diff c.gs _ _).2.2.2
  have dq := (cd_quotientMap c.cd).differentiableAt (by decide)
  rw [legD, legD, de.pd_eq, pd_fun_smul ((cd_factor c.cd c.ne).differentiableAt (by decide))
    (dq.matrix_mulVec dl), pd_matrix_mulVec dq dl, c.leg, ← LorAlg.mat_mulVec,
    mulVec_smul, mulVec_mulVec, dg, sub_mulVec, ← mulVec_mulVec, LorAlg.mat_add, add_mulVec]
  simp only [LorAlg.mat_mulVec, mulVec_add, smul_add, smul_sub]
  abel

lemma bent_eq (hu : DifferentiableAt ℝ u x) (hs : (u x).Spacelike) :
    bent v x = |f| • (bent u x + mdot (u x).N b • (u x).gram) := by
  ext i j
  rw [bent_apply (diff_gaugeSp hu c.cd c.g), Matrix.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, bent_apply hu, c.N hs, c.legD_eq hu,
    m_smul_left, m_add, m_smul, c.map, (legs_raw hs).perp, mul_zero, zero_add,
    m_smul, c.map, ← mul_assoc, sign_mul c.ne, m_add, Cov.skew_act, m_sub, m_smul,
    (legs_raw hs).perp, m_smul, gram_leg, smul_eq_mul, smul_eq_mul]
  ring

lemma readB_eq (hu : DifferentiableAt ℝ u x) (hi : (u x).Inside) :
    readB (v x) (parts3 v x) = |f| • readB (u x) (parts3 u x) := by
  have hn : (v x).I.n = Q *ᵥ ((u x).I.n + (u x).I.Ω • b) := gaugeI_n _ c.g
  have aux : mdot (v x).N (v x).I.n / (v x).I.Ω * f^2 =
      |f| * (mdot (u x).N b + mdot (u x).N (u x).I.n / (u x).I.Ω) := by
    rw [c.N hi.1, hn, m_smul_left, c.map, c.omega, m_add, m_smul]
    have ho := hi.2
    have hf := c.ne
    field_simp
    rw [sq_abs]; ring
  rw [readB, readB, ← bent, ← bent, c.bent_eq hu hi.1, c.gram, smul_smul, aux]
  module

end Change

lemma selector_gauge
    (hu : DifferentiableAt ℝ u x) (hi : (u x).Inside)
    (hh : ContDiffAt ℝ 2 H x) (hg : ∀ᶠ z in 𝓝 x, FutureGauge (H z)) :
    (gaugeSp u H x).Inside ∧ selector (gaugeSp u H) x = selector u x := by
  have c : Change H x := ⟨hh,hg⟩
  have hf := c.ne
  have ho := hi.2
  refine ⟨c.inside hi, ?_⟩
  rw [selector, selector, selectorSlot_eq, selectorSlot_eq, c.gram, c.omega,
    c.readB_eq hu hi, transpose_smul, ← smul_add, abs_mul, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-! ## Aligned gauges -/

def Aligned (a : RawSp) := a.Spacelike ∧ a.leg = admLeg a.gram

lemma Aligned.N (ha : Aligned a) : a.N = T := (legs_adm ha.1).raw_N ha.2

lemma Aligned.zero (ha : Aligned a) (i : Fin 3) : a.leg i 0 = 0 := by
  rw [ha.2, admLeg, tx_zero]

lemma aligned_can (ha : CanonicalSp a) : Aligned a := ⟨ha.spacelike,ha.leg⟩

lemma aligned_leg (hh : h.PosDef) (e : a.leg = admLeg h) : Aligned a := by
  have g := legs_adm hh
  exact ⟨g.raw_space e, by rw [g.raw_gram e]; exact e⟩

lemma bent_aligned (hu : DifferentiableAt ℝ u x) (ha : ∀ᶠ z in 𝓝 x, Aligned (u z)) :
    bent u x = (u x).boost := by
  ext i j
  have dl : DifferentiableAt ℝ (fun z => (u z).leg j) x :=
    (legCL j).differentiableAt.comp x hu
  have de : (fun z => (u z).leg j 0) =ᶠ[𝓝 x] fun _ => 0 :=
    ha.mono fun _ h => h.zero j
  rw [bent_apply hu, ha.self_of_nhds.N, m_T, neg_neg, legD, Pi.add_apply,
    ← pd_apply dl, de.pd_eq, pd_const, zero_add]
  rfl

def sym (b : Mat 3 3) := (2:ℝ)⁻¹ • (b + bᵀ)

lemma sym_self {b : Mat 3 3} (hb : b.IsSymm) : sym b = b := by
  rw [sym, hb.eq]; module

lemma sym_apply (b : Mat 3 3) (i j : Fin 3) :
    sym b i j = 2⁻¹ * (b i j + b j i) := rfl

lemma sym_diag (b : Mat 3 3) (i : Fin 3) : sym b i i = b i i := by
  rw [sym_apply]; ring

lemma selector_k (u : V 3 → RawSp) (x : V 3) :
    (selector u).k x = |(u x).I.Ω|⁻¹ • sym (readB (u x) (parts3 u x)) := by
  rw [sym, smul_smul, ← div_eq_mul_inv]
  rfl

structure Seated (a : RawSp) : Prop where
  aligned : Aligned a
  omega : a.I.Ω = 1
  zero : a.I.n = 0

lemma Seated.inside (ha : Seated a) : a.Inside := ⟨ha.aligned.1, ha.omega.symm ▸ one_ne_zero⟩

lemma selector_seated (hu : DifferentiableAt ℝ u x)
    (ha : ∀ᶠ z in 𝓝 x, Seated (u z)) :
    selector u x = ((u x).gram, sym (u x).boost) := by
  have g := ha.self_of_nhds
  rw [selector, selectorSlot_eq, g.omega, readB, ← bent,
    bent_aligned hu (ha.mono fun _ => Seated.aligned),
    g.aligned.N, g.zero, m_T, Pi.zero_apply, neg_zero, zero_div, zero_smul, sub_zero,
    abs_one, inv_one, one_pow, one_smul, one_div]
  rfl

lemma physicalGauge_future (ha : a.Inside) : FutureGauge (physicalGauge a) :=
  (legs_raw ha.1).future (inv_ne_zero ha.2) _

lemma physicalGauge_factor (a : RawSp) : factor (physicalGauge a) = a.I.Ω⁻¹ :=
  parabolic_factor ..

lemma physicalQ (a : RawSp) :
    quotientMap (physicalGauge a) = legLor a.I.Ω⁻¹ a.N a.leg a.gram :=
  parabolic_quotientMap ..

lemma physical_b (ha : a.Inside) :
    shift (physicalGauge a) = (-a.I.Ω⁻¹) • a.I.n := by
  apply parabolic_shift
  rw [← physicalQ]
  exact (physicalGauge_future ha).gauge.det_quotientMap

lemma cd_physicalGauge (ha : a.Inside) : ContDiffAt ℝ k physicalGauge a := by
  have cf := (cd_Ω (k := k)).contDiffAt.inv ha.2
  have hf := inv_ne_zero ha.2
  exact cd_parabolic cf hf
    (cd_lor cf hf (cd_N ha.1) cd_leg.contDiffAt cd_gram.contDiffAt (legs_raw ha.1))
    (cf.neg.smul cd_I.contDiffAt.snd.fst)

def physGauge (u : V 3 → RawSp) (z : V 3) := physicalGauge (u z)

def seat (u : V 3 → RawSp) := gaugeSp u (physGauge u)

structure Input (u : V 3 → RawSp) (x : V 3) : Prop where
  cd : ContDiffAt ℝ 2 u x
  inside : (u x).Inside

namespace Input

variable (hu : Input u x)
include hu

lemma near : ∀ᶠ z in 𝓝 x, Input u z :=
  ((hu.cd.eventually (by decide)).and (near_inside hu.cd.continuousAt hu.inside)).mono
    fun _ ho => ⟨ho.1,ho.2⟩

lemma diff : DifferentiableAt ℝ u x := hu.cd.differentiableAt (by decide)

lemma change : Change (physGauge u) x :=
  ⟨(cd_physicalGauge hu.inside).comp x hu.cd, hu.near.mono fun _ hz => physicalGauge_future hz.inside⟩

lemma diff_seat : DifferentiableAt ℝ (seat u) x :=
  diff_gaugeSp hu.diff hu.change.cd hu.change.g

lemma data : DataAt 1 (selector u) x := cd_selector hu.cd hu.inside

lemma seated : Seated (seat u x) := by
  have g := legs_raw hu.inside.1
  have ho := hu.inside.2
  have hf := inv_ne_zero ho
  constructor
  · refine aligned_leg (pos_scale g.pos hf) (funext fun j => ?_)
    rw [seat, hu.change.leg, physGauge, physicalQ, physicalGauge_factor, g.lor_leg, smul_inv_smul₀ hf]
  · rw [seat, hu.change.omega, physGauge, physicalGauge_factor, inv_mul_cancel₀ ho]
  · rw [seat, gaugeSp_I, gaugeI_n _ hu.change.g, physGauge, physical_b hu.inside,
      neg_smul, smul_neg, smul_inv_smul₀ ho, add_neg_cancel, mulVec_zero]

lemma seat_data : selector u x = ((seat u x).gram, sym (seat u x).boost) :=
  (selector_gauge hu.diff hu.inside hu.change.cd hu.change.fg).2.symm.trans
    (selector_seated hu.diff_seat (hu.near.mono fun _ => seated))

end Input

/-! ## Adapted spacetime coframes -/

lemma spatial_mat (a : Raw) : a.spatial.mat = a.cof * sliceIncl 3 := by
  ext; rw [mul_sliceIncl_apply]; rfl

lemma spatial_N {a : Raw} (ht : TimeFrame a.cof) :
    a.spatial.N = a.cof *ᵥ sliceNormal a.metric := by
  rw [normal_eq ht.spacelike, spatial_mat, ← cone_ok.normal_pull ht.det, ← ht.cone,
    ht.sliced.normal_sliceIncl]
  · rfl
  · have hs := ht.spacelike
    rw [RawSp.Spacelike, RawSp.gram, spatial_mat] at hs
    exact hs

lemma canonical_of_cof
    {a : Raw} {g : Mat 4 4} (hg : Sliced g) (he : a.cof = sliceCoframe g)
    (hl : ∀ i : Fin 3, (a.A i.succ).lam = 0) :
    CanonicalSp a.spatial := by
  have al : Aligned a.spatial := aligned_leg hg.sliceMetric_posDef <| funext fun i => by
    change a.cof.col i.succ = _
    rw [he, sliceCoframe_spatial]; rfl
  exact ⟨al.1,al.2,hl⟩

lemma cof_of_canonical {a : Raw} (ht : TimeFrame a.cof) (hc : CanonicalSp a.spatial) :
    a.cof = sliceCoframe a.metric := by
  have g : Sliced a.metric := ht.sliced
  have hm : a.cof * sliceIncl 3 = sliceCoframe a.metric * sliceIncl 3 := by
    ext i j
    rw [mul_sliceIncl_apply, mul_sliceIncl_apply]
    change a.spatial.leg j i = (sliceCoframe a.metric).col j.succ i
    rw [hc.leg, spatial_gram, sliceCoframe_spatial]; rfl
  let P := prependCol (sliceNormal a.metric) (sliceIncl 3)
  have hd : P.det ≠ 0 := g.isUnitNormal.prependCol_det_ne
  have he : a.cof * P = sliceCoframe a.metric * P := by
    unfold P
    rw [mul_prependCol, mul_prependCol, g.sliceCoframe_normal, hm, ← spatial_N ht,
      (aligned_can hc).N, T_axis]
  simpa only [Matrix.mul_assoc, mat_mul_inv hd, mul_one] using congrArg (· * P⁻¹) he

lemma make_lam [BridgeAPI] {c : Cap} {m : V 4 → Mat 4 4} {z : V 4}
    (hg : Framed c.g m 1 z) (s : V 4 → Mat 4 4) (i : Fin 4) :
    ((make c m s z).A i).lam = 0 := by
  have he : ((make c m s z).A i).mat *ᵥ X = frameMid (m z) i := by
    change e (make c m s z).conn i = _
    rw [make_conn hg, hg.build_e]
  rw [TAlg.mulVec_X] at he
  exact neg_eq_zero.mp (congrFun he 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut
