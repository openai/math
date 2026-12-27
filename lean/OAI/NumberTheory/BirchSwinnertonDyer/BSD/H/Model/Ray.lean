module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.SlopeLaw.SlopeLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Area
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
import Mathlib.MeasureTheory.Order.Group.Lattice


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace

def Expands (B E : ℝ) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun H => 4*H*(f H-B*H)) atTop (𝓝 E)

namespace Expands

variable {B C E F : ℝ} {f g : ℝ → ℝ}

lemma congr (h : Expands B E f) (he : ∀ H : ℝ, 0 < H → f H = g H) : Expands B E g :=
  Tendsto.congr' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH; rw [he H hH]) h

lemma add (h : Expands B E f) (k : Expands C F g) :
    Expands (B+C) (E+F) (fun H => f H + g H) :=
  (Tendsto.add h k).congr (fun _ => by ring)

lemma cmul (h : Expands B E f) (c : ℝ) : Expands (c*B) (c*E) (fun H => c*f H) :=
  (Tendsto.const_mul c h).congr (fun _ => by ring)

lemma scale {ι : Type*} {N U : ι → ℝ} {l : Filter ι} {J S : ℝ} (h : Expands B E f)
    (hu : Tendsto U l atTop) (hs : ∀ i, N i / U i ^ 2 = 2 / S) (hj : 0 < J) :
    Tendsto (fun i => N i / U i * (f (U i * J) - B * (U i * J)))
      l (𝓝 ((E / S) / (2*J))) := by
  refine (((Tendsto.comp h (hu.atTop_mul_const' hj)).div_const S).div_const _).congr'
    ?_
  filter_upwards [hu.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  dsimp
  rw [show N i / U i = (2/S)*U i by rw [← hs]; field_simp]
  field_simp
  ring

end Expands

local instance : NullSingletonClass (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance
local instance : SFinite (Lam : Measure ℝ) := by rw [Lam_real]; infer_instance

private lemma mp_neg : MeasurePreserving Neg.neg (Lam : Measure ℝ) Lam := by
  have h : ‖(-1:ℝ)‖ = 1 := by simp
  have he : (Neg.neg : ℝ → ℝ) = ⇑(adj (rayIso h)) := by ext; simp
  rw [he]
  exact mp_Lam _

structure Collar (p : Nat.Primes) where
  a : ℝ
  pos : 0 < a

namespace Collar
variable {p : Nat.Primes} (C : Collar p)

abbrev b := (p:ℝ) * C.a

lemma lt : C.a < C.b := lt_mul_of_one_lt_left C.pos (p_one p)

/-- Positive half (half-open). -/
def sun : Measure ℝ := Lam.restrict (Ioc C.a C.b)

instance : IsFiniteMeasure C.sun :=
  ⟨by rw [sun, Measure.restrict_apply_univ]; exact Lam_finite_Ioc C.pos _⟩

lemma ae_sun : ∀ᵐ r ∂C.sun, 0 < r :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h => C.pos.trans h.1

lemma sun_integrable : Integrable (fun r => r) C.sun := integrable_Lam C.pos _

lemma sun_integral : ∫ r, r ∂C.sun = Real.log p := by
  rw [sun, integral_Lam C.pos C.lt.le, b, Real.log_mul (p_pos p).ne' C.pos.ne']; ring

def unit (p : Nat.Primes) : Collar p := ⟨1,zero_lt_one⟩

@[simp] lemma sun_unit : (unit p).sun = ringMeasure p := by
  simp [sun, b, unit, ringMeasure, belt]

def strip : Set ℝ := {r | |r| ∈ Ioo C.a C.b}

lemma measurable_strip : MeasurableSet C.strip := measurableSet_Ioo.preimage measurable_id.abs

/-- Both halves (open). -/
def radial := Lam.restrict C.strip

lemma ae : ∀ᵐ r ∂C.radial, r ∈ C.strip := ae_restrict_mem C.measurable_strip

lemma ae_ne : ∀ᵐ r ∂C.radial, r ≠ 0 :=
  C.ae.mono fun _ h => abs_pos.mp (C.pos.trans h.1)

lemma radial_add : C.radial = C.sun + C.sun.map Neg.neg := by
  have ho : C.sun = Lam.restrict (Ioo C.a C.b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  let s := Ioo C.a C.b
  let t := Neg.neg ⁻¹' s
  have hd : Disjoint s t := disjoint_left.mpr fun _ h k =>
    (C.pos.trans h.1).asymm (neg_pos.mp (C.pos.trans k.1))
  have ht : MeasurableSet t := measurableSet_Ioo.preimage measurable_neg
  have h : C.strip = s ∪ t := by
    ext r
    change |r| ∈ s ↔ r ∈ s ∨ -r ∈ s
    constructor
    · rcases abs_choice r with e|e <;> rw [e] <;> tauto
    · rintro (hr|hr)
      · simpa [abs_of_pos (C.pos.trans hr.1)]
      · rwa [abs_of_neg (neg_pos.mp (C.pos.trans hr.1))]
  have e := (mp_neg.restrict_preimage ht).map_eq
  have eq : Neg.neg ⁻¹' t = s := by ext; simp [t]
  rw [eq] at e
  rw [ho, radial, h, Measure.restrict_union hd ht, ← e]

instance : IsFiniteMeasure C.radial := by rw [C.radial_add]; infer_instance

lemma abs_integrable : Integrable (fun r => |r|) C.radial :=
  (integrable_const C.b).mono' measurable_id.abs.aestronglyMeasurable
    (C.ae.mono fun _ hr => by simpa using hr.2.le)

lemma radial_integral {f : ℝ → ℝ} (hi : Integrable f C.radial) :
    ∫ r, f r ∂C.radial = (∫ r, f r ∂C.sun) + ∫ r, f (-r) ∂C.sun := by
  rw [C.radial_add, integrable_add_measure] at hi
  rw [C.radial_add, integral_add_measure hi.1 hi.2, integral_map
    measurable_neg.aemeasurable hi.2.aestronglyMeasurable]

lemma abs_integral : ∫ r, |r| ∂C.radial = 2 * Real.log p := by
  rw [C.radial_integral C.abs_integrable]
  simp_rw [abs_neg]
  rw [integral_congr_ae (C.ae_sun.mono fun _ h => abs_of_pos h), C.sun_integral, two_mul]

/-- Shell around the given axis. -/
def shell (e : Axis) := Lam.restrict ((horizontal e) ⁻¹' C.strip)

open SlopeLaw (law root)

variable {e f : Axis}

lemma mp (hef : ⟪(e:Base),(f:Base)⟫ = 0) :
    MeasurePreserving (fun q => (horizontal e q, horizontal f q / |horizontal e q|))
      (C.shell e) (C.radial.prod law) := by
  have h := (SlopeLaw.horizontal_mp hef).restrict_preimage
    (C.measurable_strip.prod MeasurableSet.univ)
  rw [← Measure.prod_restrict, Measure.restrict_univ] at h
  simpa [shell, radial, preimage] using h

/-- Transport a two-axis price from radius–slope coordinates. -/
lemma lift (hef : ⟪(e:Base),(f:Base)⟫ = 0) (V : ℝ → ℝ → ℝ)
    (hV : Integrable (fun ry => V ry.1 (|ry.1| * ry.2)) (C.radial.prod law)) :
    Integrable (fun q => V (horizontal e q) (horizontal f q)) (C.shell e) ∧
      ∫ q, V (horizontal e q) (horizontal f q) ∂C.shell e =
        ∫ ry, V ry.1 (|ry.1| * ry.2) ∂C.radial.prod law := by
  let F (ry : ℝ × ℝ) := V ry.1 (|ry.1| * ry.2)
  let π (q) := (horizontal e q, horizontal f q / |horizontal e q|)
  have hm : MeasurePreserving π _ _ := C.mp hef
  have eq : F ∘ π =ᵐ[C.shell e] fun q => V (horizontal e q) (horizontal f q) := by
    have hr : ∀ᵐ q ∂C.shell e, horizontal e q ∈ C.strip :=
      ae_restrict_mem (C.measurable_strip.preimage (by fun_prop))
    refine hr.mono fun q hq => ?_
    simp [F, π, mul_div_cancel₀ _ (C.pos.trans hq.1).ne']
  refine ⟨((hm.integrable_comp hV.aestronglyMeasurable).mpr hV).congr eq, ?_⟩
  rw [← integral_congr_ae eq, ← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (by rw [hm.map_eq]; exact hV.1)).symm

/-- The positive-side triangle multiplied by `4H`. -/
def square (ψ : ℝ → ℝ) : ℝ := ∫ r, ψ r ^ 2 / |r| ∂C.radial

structure Pulse (ψ : ℝ → ℝ) : Prop where
  measurable : Measurable ψ
  le (r : ℝ) : |ψ r| ≤ |r|

variable {ψ : ℝ → ℝ}

lemma Pulse.integrable (h : Pulse ψ) : Integrable ψ C.radial :=
  C.abs_integrable.mono' h.measurable.aestronglyMeasurable (Eventually.of_forall h.le)

lemma Pulse.sq_le (h : Pulse ψ) (r : ℝ) : ψ r ^ 2 / |r| ≤ |r| :=
  if hr : r = 0 then by simp [hr]
  else (div_le_iff₀ (abs_pos.mpr hr)).mpr (by nlinarith [h.le r, sq_abs (ψ r), abs_nonneg (ψ r)])

lemma Pulse.sq_integrable (h : Pulse ψ) :
    Integrable (fun r => ψ r ^ 2 / |r|) C.radial :=
  C.abs_integrable.mono' ((h.measurable.pow_const _).div
    measurable_id.abs).aestronglyMeasurable (Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h.sq_le r)

/-- Ray contraction, before constant scores. `x`, `y` include scale `k`. -/
def peak (γ m x y : ℝ) (ψ : ℝ → ℝ) (H r z : ℝ) :=
  γ * (H*z)⁺ + m * max (x * ψ r) (y * ψ r + H*z)

variable (γ m x y : ℝ)

lemma peak_integrable (h : Pulse ψ) (H : ℝ) :
    Integrable (fun ry => peak γ m x y ψ H ry.1 (|ry.1| * ry.2)) (C.radial.prod law) := by
  have hz := (C.abs_integrable.mul_prod SlopeLaw.integrable).const_mul H
  exact (hz.pos_part.const_mul γ).add (((((h.integrable C).comp_fst law).const_mul x).sup
    ((((h.integrable C).comp_fst law).const_mul y).add hz)).const_mul m)

private lemma peak_inner {H r : ℝ} (hH : 0 < H) (hr : r ≠ 0) :
    ∫ u, peak γ m x y ψ H r (|r| * u) ∂law =
      γ*(H*|r| /2) + m*((x*ψ r + y*ψ r)/2 +
        H*|r| * root ((x*ψ r-y*ψ r)/(H*|r|)) / 2) := by
  have hp : 0 < H * |r| := by positivity
  have hp' : ∫ u, (H*|r| *u)⁺ ∂law = H*|r| /2 := by
    simpa [posPart, max_comm] using SlopeLaw.hinge hp 0 0
  have hi := SlopeLaw.integrable.const_mul (H*|r|)
  simp only [peak, ← mul_assoc H]
  rw [integral_add, integral_const_mul, integral_const_mul, SlopeLaw.hinge hp, hp']
  · exact hi.pos_part.const_mul _
  · exact ((integrable_const _).sup ((integrable_const _).add hi)).const_mul _

private def excess (H r : ℝ) (ψ : ℝ → ℝ) :=
  (ψ r ^ 2 / |r|) * (2 / (root ((x*ψ r-y*ψ r)/(H*|r|)) + 1))

private lemma excess_eq {H r : ℝ} (hH : 0 < H) (hr : r ≠ 0) :
    4*H*((∫ u, peak γ m x y ψ H r (|r| * u) ∂law) - m*(x+y)/2 * ψ r -
      ((γ+m)*H/2) * |r|) = m * (x-y)^2 * excess x y H r ψ := by
  rw [peak_inner _ _ _ _ hH hr, excess]
  generalize hu : (x*ψ r-y*ψ r)/(H*|r|) = u
  have := SlopeLaw.root_pos u
  have ht := SlopeLaw.root_sq u
  field_simp at hu ⊢
  rw [← mul_pow, hu]
  linear_combination 4 * H^2 * |r|^2 * m * ht

private lemma excess_limit (h : Pulse ψ) :
    Tendsto (fun H => ∫ r, excess x y H r ψ ∂C.radial) atTop (𝓝 (C.square ψ)) := by
  unfold square
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (h.sq_integrable C) ?_
  · have := h.measurable
    exact Eventually.of_forall fun _ => by
      unfold excess SlopeLaw.root
      apply Measurable.aestronglyMeasurable; fun_prop
  · refine Eventually.of_forall fun H => Eventually.of_forall fun r => ?_
    unfold excess
    have := SlopeLaw.root_ge ((x*ψ r-y*ψ r)/(H*|r|))
    rw [Real.norm_of_nonneg]
    · exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    · exact mul_nonneg (by positivity) (div_nonneg (by norm_num) (by linarith))
  · filter_upwards [C.ae_ne] with r hr
    have hr := tendsto_id.atTop_mul_const (abs_pos.mpr hr)
    have hz := SlopeLaw.root_cont.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := x*ψ r-y*ψ r)).div_atTop hr)
    simpa [excess, Function.comp_def, one_add_one_eq_two] using
      ((tendsto_const_nhds (x := (2:ℝ))).div (hz.add_const 1) (by norm_num)).const_mul (ψ r ^ 2 / |r|)

lemma ray_expands (hef : ⟪(e:Base),(f:Base)⟫ = 0) (h : Pulse ψ) :
    Expands ((γ + m) * Real.log p) (m * (x-y)^2 * C.square ψ)
      (fun H => (∫ q, peak γ m x y ψ H (horizontal e q) (horizontal f q) ∂C.shell e) -
        m*(x+y)/2 * (∫ r, ψ r ∂C.radial)) := by
  refine ((C.excess_limit x y h).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  have hi := C.peak_integrable γ m x y h H
  rw [(C.lift hef _ hi).2, integral_prod _ hi]
  have hk : (γ + m) * Real.log p * H = ((γ + m)*H/2)*(∫ r, |r| ∂C.radial) := by
    rw [abs_integral]; ring
  rw [hk, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hi.integral_prod_left ((h.integrable C).const_mul _),
    ← integral_sub _ (C.abs_integrable.const_mul _), ← integral_const_mul]
  · exact integral_congr_ae (C.ae_ne.mono fun r hr => (excess_eq γ m x y hH hr).symm)
  · exact hi.integral_prod_left.sub ((h.integrable C).const_mul _)


lemma pulse_pos : Pulse (fun r => r⁺) where
  measurable := measurable_id.max measurable_const
  le r := by rw [abs_of_nonneg (posPart_nonneg _)]; exact max_le (le_abs_self _) (abs_nonneg _)

lemma pos_integral : ∫ r, r⁺ ∂C.radial = Real.log p := by
  rw [C.radial_integral (pulse_pos.integrable C),
    integral_congr_ae (C.ae_sun.mono fun _ h => posPart_eq_self.mpr h.le),
    integral_congr_ae (C.ae_sun.mono fun _ h => posPart_eq_zero.mpr (neg_nonpos.mpr h.le)),
    C.sun_integral, integral_zero, add_zero]

lemma pos_square : C.square (fun r => r⁺) = Real.log p := by
  have he (r : ℝ) : r⁺ ^ 2 / |r| = r⁺ := by
    rcases lt_or_ge 0 r with h|h
    · rw [posPart_eq_self.mpr h.le, abs_of_pos h]; field_simp
    · rw [posPart_eq_zero.mpr h]; simp
  rw [square]
  simp_rw [he, C.pos_integral]

lemma anchor_expands (B : ℝ) (hef : ⟪(e:Base),(f:Base)⟫ = 0) :
    Expands B (B*(x-y)^2)
      (fun H =>
        (∫ q, B/Real.log p *
          max (x * (horizontal e q)⁺) (y * (horizontal e q)⁺ + H * horizontal f q)
            ∂C.shell e) -
        B*(x+y)/2) := by
  have hp : Real.log p ≠ 0 := (Real.log_pos (p_one p)).ne'
  have h := C.ray_expands 0 (B/Real.log p) x y hef pulse_pos
  simp only [pos_square,pos_integral,zero_add,div_mul_cancel₀ _ hp,
    peak,zero_mul] at h
  rwa [show B/Real.log p * (x-y)^2 * Real.log p = B*(x-y)^2 by field_simp,
    show B/Real.log p * (x+y)/2 * Real.log p = B*(x+y)/2 by field_simp] at h

lemma radial_band {f : ℝ → ℝ} {S : Set ℝ} (h : S ⊆ C.strip) (hz : ∀ r ∉ S, f r = 0) :
    ∫ r, f r ∂C.radial = ∫ r in S, f r ∂Lam := by
  rw [radial, setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => hz r (mt (@h r) hr)),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

lemma square_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ψ : ι → ℝ → ℝ} (h : ∀ i, Pulse (ψ i))
    (I : Band) (hI : I.range ⊆ C.strip)
    (hz : ∀ i, ∀ r ∉ I.range, ψ i r = 0)
    (ht : ∀ r ∈ I.range, Tendsto (fun i => ψ i r) l (𝓝 r)) :
    Tendsto (fun i => C.square (ψ i)) l (𝓝 I.len) := by
  have eq i : C.square (ψ i) = ∫ r in I.range, (ψ i r)^2 / |r| ∂Lam :=
    C.radial_band hI fun r hr => by simp [hz i r hr]
  have hm : ∀ᵐ r ∂Lam.restrict I.range, r ∈ I.range := ae_restrict_mem measurableSet_Ioo
  have e : Lam.restrict I.range = Lam.restrict (Ioc I.a I.b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have ev : ∫ r in I.range, r ∂Lam = I.len := by
    rw [e, integral_Lam I.pos I.lt.le, Band.len, Real.log_div I.pos_b.ne' I.pos.ne']
  simp_rw [eq]
  rw [← ev]
  refine tendsto_integral_filter_of_dominated_convergence (fun r => |r|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun i =>
      (((h i).measurable.pow_const _).div measurable_id.abs).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun r => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact (h i).sq_le _
  · rw [e]
    exact (integrable_Lam I.pos _).abs
  · filter_upwards [hm] with r hr
    have hp := I.pos.trans hr.1
    simpa [abs_of_pos hp, sq, hp.ne'] using ((ht r hr).pow 2).div_const |r|

end Collar

/-! ## Two-gap price expansion -/
open SlopeLaw (density law)

private lemma integral_symm {g : ℝ → ℝ} (hg : Integrable g law) :
    ∫ y, g y ∂law = ∫ y in Ioi 0, g y + g (-y) ∂law := by
  have hn : Integrable (fun y => g (-y)) law :=
    (law.measurePreserving_neg.integrable_comp hg.1).mpr hg
  rw [integral_add hg.integrableOn hn.integrableOn, ← integral_add_compl
    (measurableSet_Ioi (a := (0:ℝ))) hg, compl_Ioi]
  congr 1
  rw [SlopeLaw.setIntegral measurableSet_Iic, SlopeLaw.setIntegral measurableSet_Ioi]
  simpa using integral_comp_neg_Iic 0 (fun y => density y * g (-y))

private lemma gap_limit {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun H => H * (∫ y in Ioi 0, g (H*y/k) ∂law))
      atTop (𝓝 (k*((1/2)*(∫ t in Ioi 0, g t)))) := by
  have h : Tendsto (fun H => ∫ t in Ioi 0, density (k*t/H) * g t)
      atTop (𝓝 ((1/2)*(∫ t in Ioi 0, g t))) := by
    rw [← integral_const_mul]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun _ =>
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.1
    · refine Eventually.of_forall fun _ => Eventually.of_forall fun t => ?_
      rw [norm_mul, Real.norm_of_nonneg (SlopeLaw.density_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) ((SlopeLaw.density_le _).trans (by norm_num))
    · refine Eventually.of_forall fun t => ?_
      rw [← SlopeLaw.density_zero]
      exact (SlopeLaw.density_cont.continuousAt.tendsto.comp
        (tendsto_const_nhds.div_atTop tendsto_id)).mul_const _
  refine (h.const_mul k).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  rw [SlopeLaw.setIntegral measurableSet_Ioi]
  have eq := integral_comp_mul_left_Ioi (fun t => density (k*t/H) * g t) 0 (div_pos hH hk)
  simp only [show ∀ y, k * (H*y/k) / H = y from fun y => by field_simp, mul_zero, zero_div, smul_eq_mul,
    show ∀ y, H/k*y = H*y/k from fun y => by ring] at eq
  rw [eq]
  field_simp

lemma gap_expands {B c k : ℝ} {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hk : 0 < k) (hf : IntegrableOn f (Ici 0)) (hg : IntegrableOn g (Ici 0))
    (hp : ∀ H, 0 < H → Integrable (p H) law)
    (h : ∀ H, 0 < H → ∀ y, 0 < y →
      p H y + p H (-y) = 2*B*H*y + c + f (H*y/k) + g (H*y/k)) :
    Expands B (k * area f g) (fun H => (∫ y, p H y ∂law) - c/2) := by
  have hl := gap_limit (g := fun t => f t + g t)
    ((hf.add hg).mono_set Ioi_subset_Ici_self) hk
  rw [← integral_Ici_eq_integral_Ioi, integral_add hf hg] at hl
  have he : k * area f g = 4*(k*((1/2)*((∫ t in Ici 0, f t)+(∫ t in Ici 0, g t)))) := by
    unfold area; ring
  rw [he]
  refine (hl.const_mul 4).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  have hi := hp H hH
  rw [integral_symm hi]
  have hn : Integrable (fun y => p H (-y)) law :=
    (law.measurePreserving_neg.integrable_comp hi.1).mpr hi
  have he' (y) (hy : y ∈ Ioi 0) : f (H*y/k) + g (H*y/k) =
      p H y + p H (-y) - 2*B*H*y - c := by rw [h H hH y hy]; ring
  have ha : Integrable (fun y => p H y + p H (-y)) law := hi.add hn
  have hb := SlopeLaw.integrable.const_mul (2*B*H)
  rw [setIntegral_congr_fun measurableSet_Ioi he', integral_sub, integral_sub ha.integrableOn hb.integrableOn,
    integral_const_mul, SlopeLaw.integral_Ioi, setIntegral_const, SlopeLaw.mass_pos, SlopeLaw.root_zero,
    inv_one, smul_eq_mul]
  · ring
  · exact (ha.sub hb).integrableOn
  · exact integrable_const _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
