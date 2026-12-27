module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum.Edge.Schedule
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Edge

open Press Gauss MeasureTheory Filter
open scoped Topology Classical

universe u v
variable {d : Type} [Fintype d]

/-!
# Limiting pressure measure: scaling and rectangle estimates
-/

def radius (x : Plane d) : ℝ := Real.sqrt (x.1^2 + ∑ i, (x.2 i)^2)

@[fun_prop] theorem continuous_radius : Continuous (radius (d := d)) := by
  unfold radius
  fun_prop

theorem radius_nonneg (x : Plane d) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem radius_smul {c : ℝ} (hc : 0 ≤ c) (x : Plane d) :
    radius (c • x) = c * radius x := by
  simp [radius, mul_pow, ← Finset.mul_sum, ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem fst_le_radius (x : Plane d) : |x.1| ≤ radius x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem snd_le_radius (x : Plane d) : ‖x.2‖ ≤ radius x := by
  rw [pi_norm_le_iff_of_nonneg (radius_nonneg x)]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun i => x.2 i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _)))

theorem norm_le_radius (x : Plane d) : ‖x‖ ≤ radius x :=
  max_le (fst_le_radius x) (snd_le_radius x)

theorem density_radius (x : Plane d) :
    density x = (radius x ^ (Fintype.card d + 2))⁻¹ := rfl

theorem density_nonneg (x : Plane d) : 0 ≤ density x :=
  inv_nonneg_of_nonneg (pow_nonneg (radius_nonneg x) _)

@[fun_prop] theorem measurable_density : Measurable (density (d := d)) := by
  unfold density
  fun_prop

theorem integral_lam (f : Plane d → ℝ) :
    ∫ x, f x ∂lam d = ∫ x, density x * f x := by
  rw [lam, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp [density_nonneg]

theorem setIntegral_lam {s : Set (Plane d)} (hs : MeasurableSet s) (f : Plane d → ℝ) :
    ∫ x in s, f x ∂lam d = ∫ x in s, density x * f x := by
  rw [← integral_indicator hs, integral_lam, ← integral_indicator hs]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem lam_real {s : Set (Plane d)} (hs : MeasurableSet s) :
    (lam d).real s = ∫ x in s, density x := by
  simpa using setIntegral_lam hs (fun _ => 1)

theorem lam_scale (f : Plane d → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x, f (c • x) ∂lam d = c * ∫ x, f x ∂lam d := by
  have := Dir.haar (d := d)
  have hr : Module.finrank ℝ (Plane d) = Fintype.card d + 1 := by
    simp [Plane, Module.finrank_prod, add_comm]
  rw [integral_lam, integral_lam]
  have e := Measure.integral_comp_smul_of_nonneg volume
    (fun x => density x * f x) c (hR := hc.le)
  simp only [density_radius, radius_smul hc.le, mul_pow, mul_inv, mul_assoc,
    integral_const_mul, hr, smul_eq_mul] at *
  rw [pow_succ c] at e
  field_simp at e ⊢
  exact e

variable {s t : Set (Plane d)} {c : ℝ}

theorem lam_set_scale (hc : 0 < c) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ x, c • x ∈ t ↔ x ∈ s) (f : Plane d → ℝ) :
    ∫ x in s, f (c • x) ∂lam d = c * ∫ x in t, f x ∂lam d := by
  rw [← integral_indicator hs, ← integral_indicator ht, ← lam_scale _ hc]
  congr 1
  ext x
  simp [Set.indicator,h]

theorem lam_real_scale (hc : 0 < c) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ x, c • x ∈ t ↔ x ∈ s) :
    (lam d).real s = c * (lam d).real t := by
  simpa using lam_set_scale hc hs ht h (fun _ => 1)

/-- Scale invariance of r dλ. -/
theorem rmass_scale (hc : 0 < c) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : ∀ x, c • x ∈ t ↔ x ∈ s) :
    Market.rmass s = Market.rmass t := by
  apply mul_left_cancel₀ hc.ne'
  simpa [integral_const_mul, Market.rmass] using lam_set_scale hc hs ht h Prod.fst

/-! ## Rectangle bounds -/

def rect (u : Dir d) (a b h : ℝ) : Set (Plane d) :=
  {x | x.1 ∈ Set.Ioc a b ∧ h ≤ u x}

variable {u : Dir d} {a b h : ℝ}

theorem measurable_rect : MeasurableSet (rect u a b h) :=
  (measurable_fst measurableSet_Ioc).inter (u.continuous.measurable measurableSet_Ici)

theorem lam_rect_lt (B : Basis d) (hh : 0 < h) :
    lam d (rect u a b h) < ⊤ := by
  apply B.lam_finite
  filter_upwards [u.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa : u 0 < h))] with x hx h using (not_lt_of_ge h.2) hx

theorem rect_scale (hc : 0 < c) :
    (lam d).real (rect u (c*a) (c*b) (c*h)) =
      (lam d).real (rect u a b h) / c := by
  rw [eq_div_iff hc.ne',mul_comm]
  symm
  apply lam_real_scale hc measurable_rect measurable_rect
  simp [rect,hc]

private theorem density_major (u : Dir d) :
    ∃ f : (d → ℝ) → ℝ, Integrable f ∧ (∀ y, 0 ≤ f y) ∧
      ∀ x : Plane d, 1 ≤ u x → density x ≤ f x.2 := by
  let n := Fintype.card d + 2
  let K := ‖dotL u.w‖ + 1
  have kp : 0 < K := by unfold K; positivity
  refine ⟨fun y => K^n * ((1+‖y‖)^n)⁻¹,?_,by intros; positivity,?_⟩
  · apply Integrable.const_mul
    have h : Integrable (fun y : d → ℝ => (1+‖y‖)^(-(n : ℝ))) :=
      integrable_one_add_norm (by simp [n])
    simpa [Real.rpow_neg (show 0 ≤ 1 + ‖_‖ from add_nonneg zero_le_one (norm_nonneg _))] using h
  intro x hx
  have e : 1 + ‖x.2‖ ≤ K * radius x := by
    rw [show K = ‖dotL u.w‖ + 1 from rfl, add_mul, one_mul]
    refine add_le_add (hx.trans ?_) (snd_le_radius x)
    exact (le_abs_self _).trans (((dotL u.w).le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (norm_le_radius x) (norm_nonneg _)))
  have hp : 0 < 1 + ‖x.2‖ := by positivity
  have rp : 0 < radius x := pos_of_mul_pos_right (hp.trans_le e) kp.le
  change (radius x ^ n)⁻¹ ≤ _
  field_simp
  simpa [mul_pow,mul_comm] using pow_le_pow_left₀ hp.le e n

private theorem rect_bound_one (u : Dir d) :
    ∃ C > (0 : ℝ), ∀ a b, a ≤ b → (lam d).real (rect u a b 1) ≤ (b-a)*C := by
  obtain ⟨f,fi,fp,hf⟩ := density_major u
  let C := ∫ y, f y
  have cp : 0 ≤ C := integral_nonneg fp
  refine ⟨C+1,by positivity,?_⟩
  intro a b hab
  let g := (Set.Ioc a b).indicator fun _ => (1 : ℝ)
  have gi : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have ge : ∫ x, g x = b-a := by
    simp [g,integral_indicator measurableSet_Ioc,hab]
  calc
    _ ≤ ∫ x, g x.1 * f x.2 ∂volume.prod volume := by
      rw [lam_real measurable_rect,← integral_indicator measurable_rect]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ =>
        Set.indicator_nonneg (fun _ _ => density_nonneg _) _) (gi.mul_prod fi)
          (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ rect u a b 1
      · simpa [hx,g,hx.1] using hf x hx.2
      · rw [Set.indicator_of_notMem hx]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (fp _)
    _ ≤ _ := by rw [integral_prod_mul,ge]; gcongr; exact le_add_of_nonneg_right zero_le_one

structure RectBound (u : Dir d) (C : ℝ) : Prop where
  pos : 0 < C
  rect_le : ∀ {a b h : ℝ}, a ≤ b → 0 < h →
    (lam d).real (rect u a b h) ≤ C * (b-a) / h^2

theorem rect_bound (u : Dir d) : ∃ C, RectBound u C := by
  obtain ⟨C,cp,hC⟩ := rect_bound_one u
  refine ⟨C,cp,?_⟩
  intro a b h hab hh
  calc
    _ = (lam d).real (rect u (a/h) (b/h) 1) / h := by
      rw [← rect_scale hh,mul_one,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne']
    _ ≤ ((b/h - a/h)*C) / h := by gcongr; exact hC _ _ (by gcongr)
    _ = _ := by ring

variable {C R w : ℝ}

theorem RectBound.tail (hb : RectBound u C) (hr : 0 ≤ R) (hh : 0 < h) :
    (lam d).real (rect u 0 R h) ≤ C * R / h^2 := by
  simpa using hb.rect_le hr hh

def sliver (u : Dir d) (R h w : ℝ) : Set (Plane d) :=
  rect u 0 R h \ rect u 0 R (h+w)

theorem measurable_sliver : MeasurableSet (sliver u R h w) :=
  measurable_rect.diff measurable_rect

/-- Extra factor O(w/h) for a thin slab. -/
theorem RectBound.sliver_le (hb : RectBound u C) (B : Basis d)
    (hr : 0 ≤ R) (hh : 0 < h) (hw : 0 < w) :
    (lam d).real (sliver u R h w) ≤ 2*C*R*w / h^3 := by
  rw [sliver, measureReal_sdiff _ measurable_rect (lam_rect_lt B hh).ne]
  swap
  · exact fun _ hx => ⟨hx.1,(by linarith : h ≤ h+w).trans hx.2⟩
  let t := h / (h+w)
  have tp : 0 < t := by unfold t; positivity
  have ts : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have rp : 0 ≤ t*R := by positivity
  have rs : t*R ≤ R := mul_le_of_le_one_left hr ts
  have hd : (lam d).real (rect u 0 R h) - (lam d).real (rect u 0 (t*R) h) ≤
      C*(R-t*R)/h^2 := by
    rw [← measureReal_sdiff _ measurable_rect (lam_rect_lt B hh).ne]
    · refine (measureReal_mono ?_ (lam_rect_lt B hh).ne).trans (hb.rect_le rs hh)
      exact fun x hx => ⟨⟨lt_of_not_ge fun h' =>
        hx.2 ⟨⟨hx.1.1.1,h'⟩,hx.1.2⟩, hx.1.1.2⟩,hx.1.2⟩
    · exact fun _ hx => ⟨⟨hx.1.1,hx.1.2.trans rs⟩,hx.2⟩
  have he : (lam d).real (rect u 0 R (h+w)) =
      t * (lam d).real (rect u 0 (t*R) h) := by
    have e := rect_scale (u := u) (a := 0) (b := R) (h := h+w) tp
    rw [mul_zero, show t * (h+w) = h from div_mul_cancel₀ _ (by positivity)] at e
    rw [e,mul_div_cancel₀ _ tp.ne']
  rw [he]
  have cp := hb.pos
  have hh' : 1-t ≤ w/h := calc
    _ = w/(h+w) := by unfold t; field_simp; ring
    _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ C*(R-t*R)/h^2 + (1-t)*(C*R/h^2) := by
      have hb' : (lam d).real (rect u 0 (t*R) h) ≤ C*R/h^2 :=
        (hb.tail rp hh).trans (by gcongr)
      linarith only [hd,mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr ts)]
    _ = (1-t)*(2*C*R/h^2) := by ring
    _ ≤ (w/h)*(2*C*R/h^2) := by gcongr
    _ = _ := by ring

/-! ## Tickets on thin regions -/

variable {S : Cell d} {L L' : Form} {z : ℝ}

/-- There is an integrable majorant at the given price. -/
def Ticket (p : Plane d → ℝ → Prop) (z : ℝ) : Prop :=
  ∃ f : Plane d → ℝ, Integrable f (lam d) ∧ (∫ x, f x ∂lam d) ≤ z ∧
    (∀ x, 0 ≤ f x) ∧ ∀ x r, p x r → r ≤ f x

variable {p : Plane d → ℝ → Prop}

theorem Ticket.covers (ht : Ticket p z) (hp : ∀ x ∈ region a S,
    0 < L'.level x - L.level x → p x (L'.level x - L.level x)) : Covers a S L L' z := by
  obtain ⟨f,fi,hz,h0,hf⟩ := ht
  refine Covers.of_bound fi (fun x => ?_) hz
  by_cases hx : x ∈ region a S
  · rw [gain, Set.indicator_of_mem hx]
    refine max_le ?_ (h0 _)
    rcases le_or_gt (L'.level x - L.level x) 0 with he|he
    · exact he.trans (h0 _)
    · exact hf x _ (hp x hx he)
  · simpa [gain,hx] using h0 x

theorem ticket_const (hs : MeasurableSet s) (hf : lam d s < ⊤) (hr : 0 ≤ R)
    (hz : (lam d).real s * R ≤ z) :
    Ticket (fun x r => x ∈ s ∧ r ≤ R) z := by
  refine ⟨s.indicator (fun _ => R), (integrable_indicator_iff hs).mpr
    (integrableOn_const hf.ne), ?_, Set.indicator_nonneg (fun _ _ => hr),
    fun x r h => by rw [Set.indicator_of_mem h.1]; exact h.2⟩
  simpa [integral_indicator hs] using hz

namespace RectBound

variable (hb : RectBound u C) (B : Basis d)
include hb B

theorem tail_ticket (hr : 0 ≤ R) (hh : 0 < h) :
    Ticket (fun x r => x ∈ rect u 0 R h ∧ r ≤ R) (C * (R/h)^2) :=
  ticket_const measurable_rect (lam_rect_lt B hh) hr
    ((mul_le_mul_of_nonneg_right (hb.tail hr hh) hr).trans (le_of_eq (by ring)))

theorem sliver_ticket (hr : 0 ≤ R) (hh : 0 < h) (hw : 0 < w) :
    Ticket (fun x r => x ∈ sliver u R h w ∧ r ≤ R) (2*C*R^2*w/h^3) :=
  ticket_const measurable_sliver
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lam_rect_lt B hh)) hr
    ((mul_le_mul_of_nonneg_right (hb.sliver_le B hr hh hw) hr).trans (le_of_eq (by ring)))

end RectBound

end Edge
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
