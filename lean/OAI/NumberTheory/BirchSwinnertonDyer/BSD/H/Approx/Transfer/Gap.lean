module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Ramp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Sector.Slab
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer

open _root_.Filter Filter MeasureTheory Topology Packet P2 Model
open scoped RealInnerProductSpace NumberField
open scoped Classical

variable {F : Level}

/-- All geometric data at a given frame; `e z` rotated north and east. -/
structure Gap (F : Level) where
  D : Shade F
  e : Axis
  z : Axis
  ortho : ⟪e.val,z.val⟫ = 0
  d : ℝ
  d_pos : 0 < d
  L : ℝ
  L_pos : 0 < L
  ε : ℝ
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  B : FreqBox
  P : Ramp B
  m : ℕ
  M : ℕ
  Mpos : 0 < M

namespace Gap
variable (g : Gap F)

instance : NeZero g.M := ⟨g.Mpos.ne'⟩

def κ := g.ε ^ 2 / 2
def left := -(2 * g.ε) * g.L / g.d
def right := (1 + g.ε) * g.L / g.d
def slab := Sector.slab g.e g.z g.left g.right
def wedge := g.slab.region
def band : Set Plane := horizontal g.e ⁻¹' g.B.asBand.range
def req : Request := ⟨g.slab, ⟨g.B.asBand,g.m⟩,g.M⟩

def A : Base := (-g.d) • g.z.val
def tap : Base := g.ε • (g.A + g.L • g.e.val)
def T : Base := g.A + (2*g.L) • g.e.val

def J (q : Plane) := pitch g.A q + g.L * g.P.ψ (horizontal g.e q)
def primary (c : ℝ) : Stain := ⟨fun q => c*pitch g.A q, fun q => c*g.J q⟩

/-- Before adding the Long box. -/
def back (c : ℝ) : Stain := ⟨fun q => c*pitch g.A q, fun q =>
  c * g.band.piecewise (fun x => max (pitch g.A x) (pitch g.tap x)) (pitch g.A) q⟩

/-- Before adding the sum record. -/
def before : Stain :=
  ⟨g.wedge.piecewise (pitch g.A) (pitch g.tap),
   g.wedge.piecewise (g.band.piecewise (fun q => max (pitch g.A q) (g.κ*g.J q))
     (pitch g.A)) (pitch g.tap)⟩

/-- Before adding the forward copy. -/
def copyOld (c : ℝ) : Stain :=
  ⟨fun q => c * g.wedge.piecewise (fun q => max (pitch g.A q) (pitch g.tap q)) (pitch g.T) q,
   fun q => c * g.wedge.piecewise (g.band.piecewise (pitch g.T)
     (fun q => max (pitch g.A q) (pitch g.tap q))) (pitch g.T) q⟩

lemma ε_lt : g.ε < 1 := g.ε_le.trans_lt (by norm_num)

lemma κ_pos : 0 < g.κ := div_pos (pow_pos g.ε_pos _) (by norm_num)
lemma κ_lt : g.κ < g.ε := by unfold κ; nlinarith [g.ε_pos, g.ε_lt]

lemma wedge_meas : MeasurableSet g.wedge := g.slab.measurableSet_region

lemma band_meas : MeasurableSet g.band :=
  measurableSet_Ioo.preimage (horizontal g.e).measurable

variable {q : Plane}

lemma band_pos (hb : q ∈ g.band) : 0 < horizontal g.e q := g.B.a_pos.trans hb.1

lemma tap_pitch (q : Plane) :
    pitch g.tap q = g.ε * (pitch g.A q + g.L * horizontal g.e q) := by simp [tap,mul_add]

lemma A_J (q : Plane) : pitch g.A q ≤ g.J q :=
  le_add_of_nonneg_right (mul_nonneg g.L_pos.le (g.P.nonneg _))

lemma J_off (hb : q ∉ g.band) : g.J q = pitch g.A q := by
  rw [J,g.P.off _ hb, mul_zero,add_zero]

lemma tap_band (hb : q ∈ g.band) : g.ε * g.J q ≤ pitch g.tap q := by
  rw [g.tap_pitch,J]
  gcongr
  · exact g.ε_pos.le
  · exact g.L_pos.le
  · exact g.P.le _ (g.band_pos hb).le

lemma mem_wedge :
    q ∈ g.wedge ↔ 0 < horizontal g.e q ∧
      -(1+g.ε)*(g.L*horizontal g.e q) ≤ pitch g.A q ∧
      pitch g.A q ≤ 2*g.ε*(g.L*horizontal g.e q) := by
  rw [wedge, slab, Sector.mem_slab]
  refine and_congr_right fun h => ?_
  rw [Set.mem_Icc, le_div_iff₀ h, div_le_iff₀ h, left, right, A, pitch_smul,pitch_axis,
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ g.d_pos,le_div_iff₀ g.d_pos]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma wedge_forward (hw : q ∈ g.wedge) : max (pitch g.A q) (pitch g.tap q) ≤ pitch g.T q := by
  rw [T,pitch_add,pitch_smul,pitch_axis,g.tap_pitch,mul_assoc]
  obtain ⟨p,l,_⟩ := g.mem_wedge.mp hw
  have hn := mul_pos g.L_pos p
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · have e : (1-g.ε)*(1+g.ε)+g.ε ≤ 2 := by linarith [g.ε_lt,sq_nonneg g.ε]
    linarith [mul_le_mul_of_nonneg_right e hn.le, mul_le_mul_of_nonneg_left l (sub_nonneg.mpr g.ε_lt.le)]

lemma off_wedge (hw : q ∉ g.wedge) :
    pitch g.tap q ≤ max (pitch g.A q) (g.κ * pitch g.A q) := by
  rw [g.tap_pitch]
  rw [g.mem_wedge] at hw
  by_cases hp : 0 < horizontal g.e q
  · have hn := mul_pos g.L_pos hp
    rw [and_iff_right hp] at hw
    rcases not_and_or.mp hw with hl|hr
    · apply le_max_of_le_right
      have e : g.ε ≤ (g.ε-g.κ)*(1+g.ε) := by
        unfold κ
        linarith [mul_le_mul_of_nonneg_left g.ε_lt.le (sq_nonneg g.ε)]
      linarith [mul_le_mul_of_nonneg_left (not_le.mp hl).le (sub_nonneg.mpr g.κ_lt.le),
        mul_le_mul_of_nonneg_right e hn.le]
    · apply le_max_of_le_left
      have e : g.ε ≤ (1-g.ε)*(2*g.ε) := by nlinarith [g.ε_pos,g.ε_le]
      linarith [mul_le_mul_of_nonneg_left (not_le.mp hr).le (sub_nonneg.mpr g.ε_lt.le),
        mul_le_mul_of_nonneg_right e hn.le]
  · refine le_trans (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos g.L_pos.le (not_lt.mp hp))) g.ε_pos.le) ?_
    rcases le_total 0 (pitch g.A q) with p|p
    · exact le_max_of_le_left (mul_le_of_le_one_left p g.ε_lt.le)
    · exact le_max_of_le_right (mul_le_mul_of_nonpos_right g.κ_lt.le p)

def box (v : FPlace F) := form g.D g.B g.m v g.e

variable {c : ℝ} (v : FPlace F)

lemma intJ : Integrable g.J (g.box v).shell.μ := by
  refine ((g.box v).shell.integrable_pitch _).add (Integrable.const_mul ?_ _)
  refine (g.box v).shell.integrable_norm.mono' (g.P.continuous.comp
    (horizontal g.e).continuous).aestronglyMeasurable (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (g.P.nonneg _)]
  by_cases h : q ∈ g.band
  · refine (g.P.le _ (g.band_pos h).le).trans ((le_abs_self _).trans ?_)
    simpa [g.e.property] using abs_pitch_le g.e.val q
  · rw [g.P.off _ h]; exact norm_nonneg _

lemma primary_fit (hc : 0 ≤ c) : (g.primary c).Fit (g.box v).shell :=
  ⟨((g.box v).shell.integrable_pitch _).const_mul _, (g.intJ v).const_mul _,
    .of_forall fun q => mul_le_mul_of_nonneg_left (g.A_J q) hc⟩

private lemma pieces {μ : Measure Plane} {s : Set Plane} {f h : Plane → ℝ}
    (hs : MeasurableSet s) (hf : Integrable f μ) (hh : Integrable h μ) :
    Integrable (s.piecewise f h) μ :=
  Integrable.piecewise hs hf.integrableOn hh.integrableOn

lemma back_fit (hc : 0 ≤ c) : (g.back c).Fit (g.box v).shell := by
  have i := (g.box v).shell.integrable_pitch
  refine ⟨(i _).const_mul _, (pieces g.band_meas ((i _).sup (i _)) (i _)).const_mul _,
    .of_forall fun q => ?_⟩
  exact mul_le_mul_of_nonneg_left (by by_cases h : q ∈ g.band <;> simp [h]) hc

lemma before_fit : g.before.Fit (g.box v).shell := by
  have i := (g.box v).shell.integrable_pitch
  refine ⟨pieces g.wedge_meas (i _) (i _), pieces g.wedge_meas
    (pieces g.band_meas ((i _).sup ((g.intJ v).const_mul _)) (i _)) (i _),
    .of_forall fun q => ?_⟩
  by_cases h : q ∈ g.band <;> by_cases w : q ∈ g.wedge <;> simp [before,h,w]

lemma copyOld_fit (hc : 0 ≤ c) : (g.copyOld c).Fit (g.box v).shell := by
  have i := (g.box v).shell.integrable_pitch
  refine ⟨(pieces g.wedge_meas ((i _).sup (i _)) (i _)).const_mul _,
    (pieces g.wedge_meas (pieces g.band_meas (i _) ((i _).sup (i _))) (i _)).const_mul _,
    .of_forall fun q => mul_le_mul_of_nonneg_left ?_ hc⟩
  by_cases hw : q ∈ g.wedge
  · rw [Set.piecewise_eq_of_mem _ _ _ hw,Set.piecewise_eq_of_mem _ _ _ hw]
    by_cases hb : q ∈ g.band
    · rw [Set.piecewise_eq_of_mem _ _ _ hb]
      exact g.wedge_forward hw
    · rw [Set.piecewise_eq_of_notMem _ _ _ hb]
  · simp [hw]

/-! ### Shell integral calculus -/

structure Weighs (f : Plane → ℝ) (x : ℝ) : Prop where
  int : Integrable f (g.box v).shell.μ
  eqn : ∫ q, f q ∂(g.box v).shell.μ = x

section
variable {g v} {f h : Plane → ℝ} {x y : ℝ}

lemma Weighs.le (a : g.Weighs v f x) (b : g.Weighs v h y) (cmp : ∀ q, f q ≤ h q) : x ≤ y := by
  rw [← a.eqn, ← b.eqn]
  exact integral_mono a.int b.int cmp

lemma Weighs.congr (a : g.Weighs v f x) (cmp : ∀ q, f q = h q) (val : x = y) :
    g.Weighs v h y := funext cmp ▸ val ▸ a

lemma Weighs.add (a : g.Weighs v f x) (b : g.Weighs v h y) :
    g.Weighs v (fun q => f q + h q) (x+y) :=
  ⟨a.int.add b.int, by rw [integral_add a.int b.int,a.eqn,b.eqn]⟩

lemma Weighs.sub (a : g.Weighs v f x) (b : g.Weighs v h y) :
    g.Weighs v (fun q => f q - h q) (x-y) :=
  ⟨a.int.sub b.int, by rw [integral_sub a.int b.int,a.eqn,b.eqn]⟩

lemma Weighs.mul (a : g.Weighs v f x) (r : ℝ) :
    g.Weighs v (fun q => r * f q) (r*x) :=
  ⟨a.int.const_mul _, by rw [integral_const_mul,a.eqn]⟩

end

lemma band_subset : g.band ⊆ (g.box v).shell.region := by
  intro q h
  rw [Shell.mem]
  change |horizontal g.e q| ∈ Set.Ioo _ _
  rw [abs_of_pos (g.band_pos h)]
  exact ⟨h.1, h.2.trans (g.B.b_lt v.p)⟩

def slopes := Set.Icc g.left g.right

def whole : Band := ⟨g.B.a, (g.box v).shell.b, g.B.a_pos, (g.box v).shell.lt⟩

lemma whole_len : (g.whole v).len = Real.log v.p := by
  simp [Band.len,whole,Shell.b,box,form,mul_div_cancel_right₀ _ g.B.a_pos.ne']

private lemma slice (I : Band) {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    {u : Plane → ℝ}
    (on_ : ∀ q ∈ g.wedge, u q = f (horizontal g.e q) * h (horizontal g.z q / horizontal g.e q)) :
    ∫ q in g.wedge ∩ horizontal g.e ⁻¹' I.range, u q ∂Lam =
      (∫ x in I.range, f x ∂Lam) * (∫ y in g.slopes, h y ∂SlopeLaw.law) := by
  let π := fun q => (horizontal g.e q, horizontal g.z q / |horizontal g.e q|)
  let W := I.range ×ˢ g.slopes
  have mW : MeasurableSet W := measurableSet_Ioo.prod measurableSet_Icc
  have eq : g.wedge ∩ horizontal g.e ⁻¹' I.range = π ⁻¹' W := by
    ext q
    simp only [wedge,slab,Set.mem_inter_iff,Sector.mem_slab,Set.mem_preimage,π,W,Set.mem_prod]
    rw [and_comm]
    exact and_congr_right fun h => by
      rw [and_iff_right (I.pos.trans h.1), abs_of_pos (I.pos.trans h.1)]
      rfl
  calc
    _ = ∫ q in π ⁻¹' W, f (π q).1 * h (π q).2 ∂Lam := by
      rw [← eq]
      refine setIntegral_congr_fun (g.wedge_meas.inter
        (measurableSet_Ioo.preimage (horizontal g.e).measurable)) ?_
      intro q hq
      rw [on_ q hq.1]
      simp only [π, abs_of_pos (g.mem_wedge.mp hq.1).1]
    _ = ∫ p in W, f p.1 * h p.2 ∂Lam.prod SlopeLaw.law := by
      have mp := (SlopeLaw.horizontal_mp g.ortho).restrict_preimage mW
      rw [← mp.map_eq]
      exact (integral_map mp.measurable.aemeasurable
        ((hf.comp measurable_fst).mul (hh.comp measurable_snd)).aestronglyMeasurable).symm
    _ = _ := by
      unfold W
      have : SFinite (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance
      rw [← Measure.prod_restrict,integral_prod_mul]

private lemma wedge_all {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    {u : Plane → ℝ} (hu : Integrable u (g.box v).shell.μ)
    (on_ : ∀ q ∈ g.wedge, u q = f (horizontal g.e q) * h (horizontal g.z q / horizontal g.e q)) :
    g.Weighs v (g.wedge.indicator u)
      ((∫ x in (g.whole v).range, f x ∂Lam) * ∫ y in g.slopes, h y ∂SlopeLaw.law) := by
  refine ⟨hu.indicator g.wedge_meas, ?_⟩
  rw [Shell.μ,setIntegral_indicator g.wedge_meas,Set.inter_comm,← g.slice _ hf hh on_]
  congr 1
  congr 1
  ext q
  simp only [Set.mem_inter_iff,Shell.mem,Set.mem_preimage]
  apply and_congr_right
  intro w
  rw [abs_of_pos (show 0 < horizontal (g.box v).shell.axis q from (g.mem_wedge.mp w).1)]
  rfl

private lemma wedge_band {f h : ℝ → ℝ} (hf : Measurable f) (hh : Measurable h)
    {u : Plane → ℝ} (hu : Integrable u (g.box v).shell.μ)
    (on_ : ∀ q ∈ g.wedge, u q = f (horizontal g.e q) * h (horizontal g.z q / horizontal g.e q)) :
    g.Weighs v ((g.wedge ∩ g.band).indicator u)
      ((∫ x in g.B.asBand.range, f x ∂Lam) * ∫ y in g.slopes, h y ∂SlopeLaw.law) := by
  have hm := g.wedge_meas.inter g.band_meas
  refine ⟨hu.indicator hm, ?_⟩
  rw [Shell.μ,setIntegral_indicator hm, Set.inter_eq_self_of_subset_right
    (Set.inter_subset_right.trans (g.band_subset v))]
  exact g.slice _ hf hh on_

def rate (q : Plane) :=
  if q ∈ g.wedge then
    (g.box v).γ (2*g.M) + (if q ∈ g.band then 0 else (g.m:ℝ))
  else 0

def capacity := g.D.deg * Real.log (2*g.M) - g.m * g.B.asBand.len

lemma γ_total (m : ℕ) :
    ((g.box v).γ m + g.m) * Real.log v.p = g.D.deg * Real.log m :=
  congrArg (· * Real.log v.p) ((g.box v).gamma_add m)
    |>.trans (div_mul_cancel₀ _ (Model.log_pos _).ne')

private lemma rate_eq {h : ℝ → ℝ} (hh : Measurable h)
    {u : Plane → ℝ} (hu : Integrable u (g.box v).shell.μ)
    (on_ : ∀ q ∈ g.wedge, u q = horizontal g.e q * h (horizontal g.z q / horizontal g.e q)) :
    g.Weighs v (fun q => g.rate v q * u q)
      (g.capacity * ∫ y in g.slopes, h y ∂SlopeLaw.law) := by
  apply (((g.wedge_all v measurable_id' hh hu on_).mul ((g.box v).γ (2*g.M)+g.m)).sub
    ((g.wedge_band v measurable_id' hh hu on_).mul g.m)).congr
  · intro q
    by_cases w : q ∈ g.wedge <;> by_cases b : q ∈ g.band <;> simp [rate,Set.indicator,w,b]
    ring
  · rw [Sector.integral_lam_len,Sector.integral_lam_len,g.whole_len,← mul_assoc,g.γ_total,capacity]
    push_cast
    ring

lemma slope_one : (∫ _ in g.slopes, (1:ℝ) ∂SlopeLaw.law) = g.slab.share := by
  rw [setIntegral_const,smul_eq_mul,mul_one,slab,Sector.share_slab g.ortho]
  rfl

def bar := g.capacity * g.slab.share

lemma bar_weighs : g.Weighs v (fun q => g.rate v q * horizontal g.e q) g.bar := by
  rw [bar,← g.slope_one]
  exact g.rate_eq v measurable_const ((g.box v).shell.integrable_horizontal _) (fun _ _ => (mul_one _).symm)

def rent := g.capacity *
  ∫ y in g.slopes, max (g.ε*(-g.d*y+g.L)- -g.d*y) 0 ∂SlopeLaw.law

lemma rent_weighs : g.Weighs v
    (fun q => g.rate v q * max (pitch g.tap q - pitch g.A q) 0) g.rent := by
  have i := (g.box v).shell.integrable_pitch
  apply g.rate_eq
  · fun_prop
  · exact ((i _).sub (i _)).sup (integrable_zero ..)
  intro q w
  have h := (g.mem_wedge.mp w).1
  rw [mul_max_of_nonneg _ _ h.le,mul_zero,g.tap_pitch,A,pitch_smul,pitch_axis]
  congr 1
  field_simp

end Gap

def loss {B : FreqBox} (p : Ramp B) := ∫ x in B.asBand.range, x - p.ψ x ∂Lam

lemma loss_nonneg {B : FreqBox} (p : Ramp B) : 0 ≤ loss p :=
  setIntegral_nonneg measurableSet_Ioo
    (fun x h => sub_nonneg.mpr (p.le x (B.a_pos.trans h.1).le))

lemma loss_limit {B : FreqBox} {p : ℕ+ → Ramp B} (hp : Sharpens p) :
    Tendsto (fun i => loss (p i)) atTop (𝓝 0) := by
  have ae : ∀ᵐ x ∂Lam.restrict B.asBand.range, x ∈ Set.Ioo B.a B.b :=
    ae_restrict_mem measurableSet_Ioo
  rw [← show (∫ _ in B.asBand.range, (0:ℝ) ∂Lam) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => x)
    (.of_forall fun i => (continuous_id'.sub (p i).continuous).aestronglyMeasurable) ?_
    ((integrable_Lam B.a_pos B.b).mono_set Set.Ioo_subset_Ioc_self) ?_
  · refine .of_forall fun i => ae.mono fun x h => ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ((p i).le x (B.a_pos.trans h.1).le))]
    exact sub_le_self _ ((p i).nonneg _)
  · exact ae.mono fun x h => by simpa using (hp x h).const_sub x

namespace Gap
variable (g : Gap F)

def err := (g.m:ℝ) * (g.ε * g.L * loss g.P * g.slab.share)

def peel := g.D.deg * Real.log g.M * ‖g.A‖ + (g.m:ℝ) *
  ∫ q in g.band, max (max (pitch g.A q) 0) (g.ε*g.J q) - max (pitch g.A q) 0 ∂Lam

variable (v : FPlace F)

lemma err_weighs : g.Weighs v
    (fun q => g.m * (g.wedge ∩ g.band).indicator
      (fun x => pitch g.tap x - g.ε*g.J x) q) g.err := by
  rw [err,loss,← g.slope_one,← integral_const_mul (g.ε*g.L)]
  apply Weighs.mul
  refine g.wedge_band v (f := fun x => g.ε*g.L*(x-g.P.ψ x)) (measurable_const.mul (measurable_id'.sub g.P.continuous.measurable))
    measurable_const (((g.box v).shell.integrable_pitch _).sub ((g.intJ v).const_mul _)) ?_
  intro q _
  rw [g.tap_pitch,J]
  ring

lemma peel_weighs : g.Weighs v
    (fun q => (g.box v).γ g.M * max (pitch g.A q) 0 +
      g.m * max (max (pitch g.A q) 0) (g.ε*g.J q)) g.peel := by
  have ia : g.Weighs v (fun q => max (pitch g.A q) 0) (Real.log v.p * ‖g.A‖) :=
    ⟨((g.box v).shell.integrable_pitch _).sup (integrable_zero ..), Shell.integral_pitch_pos ..⟩
  let f := fun q => max (max (pitch g.A q) 0) (g.ε*g.J q) - max (pitch g.A q) 0
  have ib : g.Weighs v f (∫ q in g.band, f q ∂Lam) := by
    refine ⟨(ia.int.sup ((g.intJ v).const_mul _)).sub ia.int, ?_⟩
    rw [Shell.μ, ← integral_indicator (g.box v).shell.measurableSet, ← integral_indicator g.band_meas]
    refine integral_congr_ae (.of_forall fun q => ?_)
    by_cases h : q ∈ g.band
    · simp [h,g.band_subset v h]
    have e : f q = 0 := by
      unfold f
      rw [g.J_off h,sub_eq_zero,max_eq_left_iff]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) g.ε_pos.le).trans
        (mul_le_of_le_one_left (le_max_right _ _) g.ε_lt.le)
    simp [Set.indicator,e]
  refine (((ia.mul ((g.box v).γ g.M + g.m)).add (ib.mul g.m))).congr ?_ ?_
  · intro q; unfold f; ring
  · rw [← mul_assoc,g.γ_total]; rfl

end Gap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Transfer
