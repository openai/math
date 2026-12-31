module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Disk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Jets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart

/-!
# Cutting traces

Common operators for the steps in the Ri proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Micro Stat Ultra Stat.Rf
open Stat.D Bichar

/-- Spatial cutoff on the disk. Identically one through the retained region.
Here and below, coordinates are those of the slab torus (unless noted). -/
def seat : V 3 → ℝ := lpLowSym 0.01

/-- A way to extend macro fields. The spatial argument will be periodic. -/
def retract : V 3 → V 3 := Cyl.wrapFun fun x => lpLowSym 0.03 x • x

def site (P : Plan) (ℓ : ℝ) (i : Side) (x : V 3) : V 4 :=
  P.cut ℓ i (tx 0 x)

def pane (P : Plan) (ℓ : ℝ) (i : Side) (x : V 3) : Mat 4 4 :=
  jacmat (P.cut ℓ i) (tx 0 x)

def rise (P : Plan) (i : Side) (x : V 3) : ℝ :=
  (site P 0 i x 0)

/-- A pullback as a linear map. -/
def frame (M : Mat 4 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  LinearMap.toContinuousLinearMap {
    toFun h := pull h M
    map_add' _ _ := by rw [pull, pull, pull, Matrix.mul_add, Matrix.add_mul]
    map_smul' _ _ := by rw [pull, pull, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  }

theorem frame_apply (M h : Mat 4 4) : frame M h = pull h M := rfl

section
variable (P : Plan) (ℓ : ℝ) (i : Side)
local notation "T" => (V 4 → EAlg.Ten ℝ)

/-- Trace of a compactly cut-off metric perturbation, in physical space.
Already periodized. -/
def traceBase : T →ₗ[ℝ] (V 3 → Mat 4 4) where
  toFun h := Cyl.wrapFun fun x =>
    seat x • frame (pane P ℓ i x) (EAlg.mat (h (site P ℓ i x)))
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, Cyl.wrapFun, map_add, smul_add]
  map_smul' c _ := funext fun _ => by
    simp only [Pi.smul_apply, Cyl.wrapFun, map_smul, RingHom.id_apply]
    rw [smul_comm _ c]

def qdiff : T →ₗ[ℝ] T where
  toFun h := hpds 1 [0] h
  map_add' _ _ := funext fun _ => hpds_add ..
  map_smul' c h := funext fun z => hpds_map 1 [0] h z (c • LinearMap.id)

/-- Corresponding time derivative. -/
def traceDt : T →ₗ[ℝ] (V 3 → Mat 4 4) :=
  i.sign • (traceBase P ℓ i).comp qdiff

theorem traceBase_eq (h : T) :
    traceBase P ℓ i h = Cyl.wrapFun fun x =>
      seat x • frame (pane P ℓ i x) (EAlg.mat (h (site P ℓ i x))) := rfl

theorem qdiff_eq (h : T) : qdiff h = hpds 1 [0] h := rfl

theorem traceDt_eq (h : T) : traceDt P ℓ i h = i.sign • traceBase P ℓ i (qdiff h) := rfl

/-- Pack a pair of metrics for the raw slots. -/
def rawSlots : Mat 4 4 × Mat 4 4 →ₗ[ℝ] (RawIx → ℂ) where
  toFun z
    | .inl (bit,u,v) => Complex.ofReal ((if bit then z.1 else z.2) u v)
    | .inr _ => 0
  map_add' z w := by
    funext j; rcases j with (⟨b,u,v⟩|_)
    · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
      split <;> rw [Matrix.add_apply, Complex.ofReal_add]
    · simp only [Pi.add_apply, zero_add]
  map_smul' c z := by
    funext j; rcases j with (⟨b,u,v⟩|_)
    · simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
      split <;> rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    · simp only [Pi.smul_apply, smul_zero]

theorem rawSlots_left (z : Mat 4 4 × Mat 4 4) (b u v) :
    rawSlots z (.inl (b,u,v)) = Complex.ofReal ((if b then z.1 else z.2) u v) := rfl
theorem rawSlots_right (z : Mat 4 4 × Mat 4 4) (w) :
    rawSlots z (.inr w) = 0 := rfl

def traceSlots : T →ₗ[ℝ] (V 3 → RawIx → ℂ) where
  toFun h x := rawSlots (traceBase P ℓ i h x, traceDt P ℓ i h x)
  map_add' _ _ := funext fun _ => by
    simp only [map_add, Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' _ _ := funext fun _ => by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    rfl

theorem traceSlots_apply (h : T) (x) :
    traceSlots P ℓ i h x = rawSlots (traceBase P ℓ i h x, traceDt P ℓ i h x) := rfl

def order : RawIx → ℝ
  | .inl (b,_) => if b then 1 else 0
  | .inr _ => 0

def liftRaw : FOp 3 RawIx RawIx :=
  diagOp fun k => sob (order k.2) k.1

theorem liftRaw_apply (y : Report) (k) : liftRaw y k = sob (order k.2) k.1 * y k := rfl

/-- Raw Fourier report (weighted) on a metric perturbation. -/
def traceRaw : T →ₗ[ℝ] Report :=
  ((liftRaw ∘ₗ vanalyze).restrictScalars ℝ).comp (traceSlots P ℓ i)

theorem traceRaw_apply (h : T) :
    traceRaw P ℓ i h = liftRaw (vanalyze (traceSlots P ℓ i h)) := rfl

theorem traceRaw_pr (h : T) (u) :
    pr u (traceRaw P ℓ i h) =
      weightOp (sob (order u)) (analyze fun x => traceSlots P ℓ i h x u) := rfl

/-- Cropped to a smooth hard annulus. -/
def crop (c : Chart) (N : ℝ) : T →ₗ[ℝ] Report :=
  ((buf c.buffer N).restrictScalars ℝ).comp (traceRaw P ℓ i)

theorem crop_apply (c : Chart) (N : ℝ) (h : T) :
    crop P ℓ i c N h = buf c.buffer N (traceRaw P ℓ i h) := rfl

end

def backdrop (P : Plan) (ℓ : ℝ) (i : Side) (g : Met) (x : V 3) : Mat 4 4 :=
  P.cutMetric ℓ i g (tx 0 (retract x))

/-- Choice of offset geometry admissible for tracing. -/
structure Room (P : Hy Plan) (ℓ : Hy ℝ) : Prop where
  plan : Std 2 P
  large : Huge 1 P.B
  room : Ev (20 * P.D < P.R)
  offset : Ev (|ℓ| < 0.001)

/-! ## Geometric facts used throughout -/

open Attach.Door _root_.Filter _root_.Set Topology Ultra.Budget
open scoped _root_.ContDiff

theorem eucl_rad {n} (x : V n) : eucl x = rad x := by
  simp only [eucl, rad, dotProduct, pow_two]

theorem cd_seat : ContDiff ℝ ∞ seat := contDiff_lpLowSym _

theorem seat_one {x} (h : rad x ≤ 0.01) : seat x = 1 :=
  lpLowSym_eq_one (by norm_num) ((eucl_rad x).le.trans h)

theorem seat_zero {x} (h : 0.02 ≤ rad x) : seat x = 0 :=
  lpLowSym_eq_zero (by norm_num) ((by norm_num : (2:ℝ) * 0.01 = 0.02).le.trans
    (h.trans (eucl_rad x).ge))

theorem ρ_small {P : Plan} (hP : 0 < P.R) {x} (hx : P.ρ x ≤ P.R) :
    rad x ≤ 0.01 := by
  refine le_of_mul_le_mul_left ?_ (P.W_pos hP)
  rw [← P.ρ_mul hP]
  exact hx.trans (le_of_eq (by unfold Plan.W; ring))

theorem per_retract : TPer retract := Cyl.tPer_wrapFun _

theorem retract_id {x} (h : rad x ≤ 0.03) : retract x = x := by
  have hx : ‖x‖ < 1 / 2 := lt_of_le_of_lt ((norm_le_rad _).trans h) (by norm_num)
  rw [retract, Cyl.wrapFun_eq _ hx, lpLowSym_eq_one (by norm_num)
    ((eucl_rad x).le.trans h), one_smul]

theorem cd_retract : ContDiff ℝ ∞ retract := by
  apply Cyl.Short.contDiff_wrap _ ((contDiff_lpLowSym _).smul contDiff_id)
  intro x h
  by_contra! hn
  have hs : 2 * 0.03 ≤ eucl x := calc
    _ ≤ 1/4 := by norm_num
    _ ≤ _ := hn.le.trans ((norm_le_rad x).trans (eucl_rad x).ge)
  exact h (by change lpLowSym 0.03 x • x = 0; rw [lpLowSym_eq_zero (by norm_num) hs, zero_smul])

theorem per_jet {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → E} (hp : TPer f) (hf : ContDiff ℝ ∞ f)
    {b : Budget} (x : Hy (V n)) : AllJetAt b 1 f x := by
  have hk : Ev (∃ k : Λ n, grid k + x = Cyl.wrap x) := .of_forall fun [_] => by
    obtain ⟨j, hj⟩ := Cyl.exists_wrap_grid x
    exact ⟨j, (add_comm ..).trans hj⟩
  obtain ⟨k, he⟩ := ev_exists.mp hk
  have hb : AllJetAt b 1 f (grid k + x) := by
    apply AllJetAt.of_compact (isCompact_closedBall 0 (1/2)) (fun _ _ => hf.contDiffAt)
    exact he.mono fun hh => by rw [hh, Metric.mem_closedBall, dist_zero_right]; exact Cyl.norm_wrap x
  exact (hb.comp_add_left (grid k)).congr (.of_forall <|
    Eventually.of_forall fun y => by beta_reduce; rw [add_comm, hp])

theorem retract_jet (x : Hy (V 3)) : AllJetAt sharp 1 retract x :=
  per_jet per_retract cd_retract x

theorem vary_halo {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {l : ℕ}
    {s : Set E} {t : Set F} {x : Hy E} {f : Hy (E → F)}
    (hf : Std l f) (hc : Ev (∀ y ∈ s, ContinuousAt f y))
    (ht : Ev (MapsTo f s t)) (hx : Halo l s x) : Halo l t (f x) := by
  obtain ⟨a, ha, hm, hx⟩ := hx
  exact ⟨f a, by ustd [hf, ha], (ht.and hm).mono (fun h => h.1 h.2),
    hx.map hf ((hc.and hm).mono fun h => h.1 _ h.2)⟩

theorem vary_jet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℕ} {x : Hy E} {f : Hy (E → F)}
    (hf : Std l f) (hc : Ev (ContDiff ℝ ∞ f)) (hx : ‖x‖ ≲[level l] 1) :
    AllJetAt (level l) 1 f x := by
  intro j
  have hd : Ev (ContDiff ℝ j f) := hc.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hd.mono fun h => h.contDiffAt, ?_⟩
  have h : Halo l univ (jnorm j f x) :=
    vary_halo (hf.map (jnorm j))
      (hd.mono fun hd _ _ => hd.continuous_jnorm.continuousAt)
      (.of_forall (fun [_] {x} _ => mem_univ _)) (.univ_of_norm hx)
  simpa only [Real.norm_of_nonneg (jnorm_nonneg ..)] using h.bound

section
variable (P : Plan) (ℓ : ℝ) (i : Side)

theorem rise_eq (x : V 3) : rise P i x = i.sign * bump P.B (P.W • x) := by
  cases i <;> simp [rise, site, Plan.cut_tx, Side.sign, Side.chart, Pattern.minusChart,
    Pattern.plusChart, Pattern.plus, Pattern.minus, Plan.pat]

theorem rise_le_one (x) : |rise P i x| ≤ 1 := by
  rw [rise_eq, abs_mul, abs_of_nonneg (bump_nonneg ..)]
  rw [show |i.sign| = 1 from by cases i <;> simp [Side.sign], one_mul]
  exact bump_le_one ..

theorem rise_inner (h : 0 < P.B) {x} (hx : P.ρ x ≤ P.B) : rise P i x = i.sign := by
  rw [rise_eq, bump_one h hx, mul_one]

theorem rise_outer (h : 0 < P.B) {x} (hx : 2 * P.B ≤ P.ρ x) : rise P i x = 0 := by
  rw [rise_eq, bump_zero h hx, mul_zero]

theorem cd_rise (h : 0 < P.B) : ContDiff ℝ ∞ (rise P i) := by
  rw [funext (rise_eq P i)]
  exact contDiff_const.mul ((cd_bump h).comp (by fun_prop))

theorem cut_eq (z : V 4) :
    P.cut ℓ i z = tx (ℓ + rise P i (sp z) + i.sign * z 0) (P.W • sp z) := by
  rw [rise_eq]
  cases i <;> simp [Plan.cut, Side.sign, Side.chart, Pattern.plusChart, Pattern.minusChart,
    Pattern.plus, Pattern.minus, Plan.pat, sub_eq_add_neg]

theorem site_eq (x) : site P ℓ i x = tx (ℓ + rise P i x) (P.W • x) := by
  simp [site, cut_eq]

theorem cut_mulVec (h : 0 < P.B) (z v) :
    jacmat (P.cut ℓ i) z *ᵥ v =
      tx (fderiv ℝ (rise P i) (sp z) (sp v) + i.sign * v 0) (P.W • sp v) := by
  have ha := ((cd_rise P i h).differentiable (by simp) (sp z)).hasFDerivAt
    |>.comp z (spCLM 3).hasFDerivAt
  have hb := (ha.const_add ℓ).add ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)
    |>.hasFDerivAt |>.const_smul i.sign)
  have hc := hb.prodMk ((spCLM 3).hasFDerivAt.const_smul P.W)
  rw [jacmat_mulVec, funext (cut_eq P ℓ i)]
  exact DFunLike.congr_fun ((txCLE 3).hasFDerivAt.comp z hc).fderiv v

theorem pane_mulVec (h : 0 < P.B) (x v) :
    pane P ℓ i x *ᵥ v =
      tx (fderiv ℝ (rise P i) x (sp v) + i.sign * v 0) (P.W • sp v) := by
  rw [pane, cut_mulVec P ℓ i h, sp_tx]

theorem jac_cut (h : 0 < P.B) (z) :
    jacmat (P.cut ℓ i) z = pane P ℓ i (sp z) := by
  exact Matrix.ext_of_mulVec_single (fun _ => by rw [cut_mulVec P ℓ i h, pane_mulVec P ℓ i h])

end

private theorem slope_bound (i : Side) :
    ∃ C : ℝ, ∀ P : Plan, 0 < P.B → 0 < P.W → ∀ x,
      ‖fderiv ℝ (rise P i) x‖ ≤ P.W * (P.B⁻¹ * C) := by
  let f (x) := i.sign * bump 1 x
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_rad_le (2*1))
    intro x hx
    exact le_of_not_gt fun hn => hx (by dsimp [f]; rw [bump_zero zero_lt_one hn.le, mul_zero])
  have hc : ContDiff ℝ ∞ f := contDiff_const.mul (cd_bump zero_lt_one)
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv (by simp))
  refine ⟨C, fun P hB hW x => ?_⟩
  have he : rise P i = fun y => f ((P.W * P.B⁻¹) • y) := by
    funext y
    rw [rise_eq]
    have he' := bump_scale (inv_pos.mpr hB) P.B (P.W • y)
    rw [inv_mul_cancel₀ hB.ne', smul_smul, mul_comm] at he'
    exact congrArg _ he'.symm
  have hwb := mul_pos hW (inv_pos.mpr hB)
  rw [he, fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hwb.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) hwb.le

theorem site_floor {P : Plan} {ℓ : ℝ} (h : 2 < P.B)
    (ho : |ℓ| ≤ 0.001) (i : Side) (x) : 0.9 ≤ ‖site P ℓ i x‖ := by
  rw [site_eq, norm_tx]
  rcases le_or_gt (P.ρ x) P.B with hx|hx
  · apply le_max_of_le_left
    rw [rise_inner P i (by linarith only [h]) hx, Real.norm_eq_abs]
    have ha : |i.sign| = 1 := by cases i <;> simp [Side.sign]
    linarith only [ho, ha, abs_add_le (ℓ + i.sign) (-ℓ),
      abs_neg ℓ, show |ℓ+i.sign+-ℓ| = |i.sign| by ring_nf]
  · apply le_max_of_le_right
    have hs : √(↑(3:ℕ)) ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hh := ((h.trans hx).trans_le (rad_le _)).trans_le
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
    linarith only [hh]

namespace Room
open scoped Ultra.Grow

variable {P : Hy Plan} {ℓ : Hy ℝ} (h : Room P ℓ)

include h

theorem big : Ev (2 < P.B) := h.large _ (.const _)

theorem bpos : Ev (0 < P.B) := h.large.pos

theorem good : Ev ((P.pat ℓ).Good) :=
  (h.big.and h.offset).mono fun hx => P.pat_good hx.1 hx.2

theorem w_large : Huge 1 P.W := by
  apply h.large.mono
  filter_upwards [h.bpos, h.room] with _ hb hr
  unfold Plan.W
  unfold Plan.D at hr
  linarith only [hb,hr]

theorem wpos : Ev (0 < P.W) := h.w_large.pos

theorem rpos : Ev (0 < P.R) := by
  filter_upwards [h.wpos] with _ hw
  unfold Plan.W at hw
  linarith only [hw]

theorem wSharp : P.W ≐[sharp] 1 := by
  have hstd := (h.plan.map Plan.W).level_bound
  ugrow [hstd, h.w_large.one_lt]

theorem bSharp : P.B ≐[sharp] 1 := by
  have hstd := (h.plan.map Plan.B).level_bound
  ugrow [hstd, h.large.one_lt]

theorem rise_small (i : Side) (x : Hy (V 3)) :
    ‖fderiv ℝ (rise P i) x‖ ≺[level 1] P.W := by
  obtain ⟨C, hC⟩ := slope_bound i
  have he : Ev (‖fderiv ℝ (rise P i) x‖ ≤ P.W * (P.B⁻¹ * C)) :=
    (h.bpos.and h.wpos).mono fun hs => hC _ hs.1 hs.2 _
  have hh : 1 ≺[level 1] P.B := by
    apply strict_level_iff.mpr
    intro ε hs hp
    filter_upwards [hp, h.bpos, h.large _ (hs.map (1 / ·))] with _ hp hb hh
    rw [abs_one, abs_of_pos hb]
    exact (div_lt_iff₀' hp).mp hh
  ugrow [hh, h.wpos, he]

variable (i : Side) {x : Hy (V 3)} (hx : ‖x‖ ≲[sharp] 1)

include hx

theorem rise_jet : AllJetAt sharp 1 (rise P i) x :=
  vary_jet (h.plan.map (fun P => rise P i)) (h.bpos.mono fun hs => cd_rise _ i hs) hx

omit hx in
theorem cut_jet {z : Hy (V 4)} (hz : ‖z‖ ≲[sharp] 1) :
    AllJetAt sharp 1 (fun y : ℝ × V 4 => P.cut y.1 i y.2) (ℓ,z) := by
  apply vary_jet (by ustd [h.plan]) (h.big.mono fun hs => Plan.cd_cut_joint hs i)
  change max |ℓ| ‖z‖ ≲[level 2] 1
  exact (.max (by ugrow [h.offset]) hz)

theorem site_jet : AllJetAt sharp 1 (site P ℓ i) x := by
  have ht : AllJetAt sharp 1 (tx 0) x :=
    vary_jet (.const _) (.of_forall (contDiff_const.tx contDiff_id)) hx
  have ho : AllJetAt sharp 1 (fun _ => ℓ) x := .const (by ugrow [h.offset])
  exact (ho.prodMk ht).comp_left (h.cut_jet i ht.val)

theorem site_rad : rad (site P ℓ i x) ≐[sharp] 1 := by
  have hlo : Ev (0.9 ≤ rad (site P ℓ i x)) := by
    filter_upwards [h.big, h.offset] with _ hb ho
    exact (site_floor hb ho.le i x).trans (norm_le_rad _)
  have hhi := (h.site_jet i hx).val
  have hi : Ev (rad (site P ℓ i x) ≤ √(↑(4 : ℕ)) * ‖site P ℓ i x‖) :=
    .of_forall (rad_le _)
  ugrow [hlo, hhi, hi]

omit hx in
private theorem pane_std : Std 2 (pane P ℓ i) := by
  refine (h.plan.map (fun P => pane P 0 i)).congr (.of_forall ?_)
  intro; funext x; unfold pane; rw [Plan.jac_cut_eq P ℓ i]
theorem pane_jet : AllJetAt sharp 1 (pane P ℓ i) x := by
  apply vary_jet (h.pane_std i) _ hx
  filter_upwards [h.big] with _ hb
  exact (Plan.cd_jac_cut hb i).comp (contDiff_const.prodMk (contDiff_const.tx contDiff_id))

theorem pane_halo : Halo 2 {F | F.det ≠ 0} (pane P ℓ i x) := by
  apply vary_halo (h.pane_std i) _ _ (.univ_of_norm hx)
  · filter_upwards [h.big] with _ hb y _
    exact ((Plan.cd_jac_cut hb i).comp (contDiff_const.prodMk
      (contDiff_const.tx contDiff_id))).continuous.continuousAt
  · filter_upwards [h.good, h.rpos] with _ hp hr y _
    exact Plan.det_cut hp i hr _

theorem pane_det : (pane P ℓ i x).det ≐[sharp] 1 := by
  have hh := h.pane_halo i hx
  have hd := (hh.map (fun _ _ => continuous_id.matrix_det.continuousAt)
    (mapsTo_univ ..)).bound
  have hi := (hh.map (fun _ hz => (continuous_id.matrix_det.continuousAt.inv₀ hz))
    (mapsTo_univ ..)).bound
  have he : Ev ((pane P ℓ i x).det ≠ 0) :=
    hh.mem (isOpen_ne_fun continuous_id.matrix_det continuous_const)
  simp only [id_eq, Pi.inv_apply, Real.norm_eq_abs] at hd hi
  ugrow [hd, hi, he]

end Room

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
