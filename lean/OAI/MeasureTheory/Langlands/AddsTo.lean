module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrability and integral in one

Convenient notation for real integrals. Also centering a signed-layer
integral.
-/

public section
noncomputable section

open MeasureTheory Set Filter

namespace OAI.MeasureTheory.Langlands

variable {α : Type*} [MeasurableSpace α]

/-- A real function has integral this real number (including integrability). -/
structure AddsTo (μ : Measure α) (f : α → ℝ) (a : ℝ) : Prop where
  integrable : Integrable f μ
  eq : ∫ x, f x ∂μ = a

namespace AddsTo

variable {μ : Measure α} {f g : α → ℝ} {a b : ℝ}

theorem of_integrable (h : Integrable f μ) : AddsTo μ f (∫ x, f x ∂μ) := ⟨h, rfl⟩

theorem zero (μ : Measure α) : AddsTo μ (fun _ => 0) 0 :=
  ⟨integrable_zero .., integral_zero ..⟩

theorem const (μ : Measure α) [IsFiniteMeasure μ] (x : ℝ) :
    AddsTo μ (fun _ => x) (μ.real univ * x) :=
  ⟨integrable_const _, integral_const x⟩

theorem congr_ae (h : AddsTo μ f a) (e : f =ᵐ[μ] g) : AddsTo μ g a :=
  ⟨h.integrable.congr e, (integral_congr_ae e.symm).trans h.eq⟩

theorem congr (h : AddsTo μ f a) (e : ∀ x, f x = g x) : AddsTo μ g a :=
  h.congr_ae (ae_of_all μ e)

theorem unique (h : AddsTo μ f a) (k : AddsTo μ f b) : a = b :=
  h.eq.symm.trans k.eq

theorem add (h : AddsTo μ f a) (k : AddsTo μ g b) :
    AddsTo μ (fun x => f x + g x) (a+b) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable, h.eq, k.eq]⟩

theorem sub (h : AddsTo μ f a) (k : AddsTo μ g b) :
    AddsTo μ (fun x => f x - g x) (a-b) :=
  ⟨h.integrable.sub k.integrable, by rw [integral_sub h.integrable k.integrable, h.eq, k.eq]⟩

theorem neg (h : AddsTo μ f a) : AddsTo μ (fun x => -f x) (-a) :=
  ⟨h.integrable.neg, by rw [integral_neg, h.eq]⟩

theorem const_mul (h : AddsTo μ f a) (c : ℝ) : AddsTo μ (fun x => c * f x) (c*a) :=
  ⟨h.integrable.const_mul c, by rw [integral_const_mul, h.eq]⟩

theorem mul_const (h : AddsTo μ f a) (c : ℝ) : AddsTo μ (fun x => f x * c) (a*c) :=
  ⟨h.integrable.mul_const c, by rw [integral_mul_const, h.eq]⟩

theorem div_const (h : AddsTo μ f a) (c : ℝ) : AddsTo μ (fun x => f x / c) (a/c) := by
  simpa only [div_eq_mul_inv] using h.mul_const c⁻¹

theorem finsetSum {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, AddsTo μ (f i) (a i)) :
    AddsTo μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero μ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem mono_ae (h : AddsTo μ f a) (k : AddsTo μ g b) (le : f ≤ᵐ[μ] g) : a ≤ b := by
  rw [← h.eq, ← k.eq]
  exact integral_mono_ae h.integrable k.integrable le

theorem mono (h : AddsTo μ f a) (k : AddsTo μ g b) (le : f ≤ g) : a ≤ b :=
  h.mono_ae k (ae_of_all μ le)

theorem abs_le (h : AddsTo μ f a) (k : AddsTo μ g b)
    (le : ∀ x, |f x| ≤ g x) : |a| ≤ b :=
  _root_.abs_le.mpr ⟨k.neg.mono h fun x => (_root_.abs_le.mp (le x)).1,
    h.mono k fun x => (_root_.abs_le.mp (le x)).2⟩

theorem of_indicator {s : Set α} (hs : MeasurableSet s)
    (h : AddsTo μ (s.indicator f) a) : AddsTo (μ.restrict s) f a :=
  ⟨(integrable_indicator_iff hs).mp h.integrable,
    (integral_indicator hs).symm.trans h.eq⟩

theorem indicator {s : Set α} (hs : MeasurableSet s)
    (h : AddsTo (μ.restrict s) f a) : AddsTo μ (s.indicator f) a :=
  ⟨(integrable_indicator_iff hs).mpr h.integrable,
    (integral_indicator hs).trans h.eq⟩

theorem restrict {s : Set α} (hs : MeasurableSet s)
    (h : AddsTo μ f a) (hz : ∀ x ∉ s, f x = 0) : AddsTo (μ.restrict s) f a := by
  refine of_indicator hs (h.congr fun x => ?_)
  by_cases hx : x ∈ s
  · exact (indicator_of_mem hx f).symm
  · rw [indicator_of_notMem hx, hz x hx]

theorem prod {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} {g : β → ℝ}
    (hf : Integrable f (μ.prod ν))
    (hx : ∀ y, AddsTo μ (fun x => f (x,y)) (g y)) (hy : AddsTo ν g a) :
    AddsTo (μ.prod ν) f a :=
  ⟨hf, (integral_prod_symm f hf).trans
    ((integral_congr_ae (ae_of_all _ fun y => (hx y).eq)).trans hy.eq)⟩

end AddsTo

/-- Lebesgue measure on (-M,M]. -/
@[expose] def bandVol (M : ℝ) : Measure ℝ := volume.restrict (Ioc (-M) M)

instance (M : ℝ) : IsFiniteMeasure (bandVol M) := by
  unfold bandVol; infer_instance

theorem bandVol_mass {M : ℝ} (hm : 0 ≤ M) : (bandVol M).real univ = 2*M := by
  simp [bandVol, Real.volume_real_Ioc, two_mul, hm]

/-- Centering for signed layer-cake formulas. -/
theorem AddsTo.center {M : ℝ} (hm : 0 ≤ M)
    {f : ℝ → ℝ} {c a : ℝ}
    (h : AddsTo volume (fun t => f t - if t ≤ 0 then c else 0) a)
    (hl : ∀ t, t ≤ -M → f t = c) (hr : ∀ t, M < t → f t = 0) :
    AddsTo (bandVol M) (fun t => f t - c/2) a := by
  have h' : AddsTo (bandVol M) (fun t => f t - if t ≤ 0 then c else 0) a := by
    refine h.restrict measurableSet_Ioc fun t ht => ?_
    rcases le_or_gt t (-M) with hlo|hlo
    · rw [hl t hlo, ite_eq_left (hlo.trans (by simpa)), sub_self]
    · have hhi : M < t := lt_of_not_ge fun u => ht ⟨hlo,u⟩
      rw [hr t hhi, ite_eq_right (hm.trans_lt hhi).not_ge, sub_self]
  have hc : AddsTo (bandVol M) (fun t => if t ≤ 0 then c else 0) (M * c) := by
    change AddsTo _ ((Iic 0).indicator (fun _ => c)) _
    apply AddsTo.indicator measurableSet_Iic
    have e : Iic 0 ∩ Ioc (-M) M = Ioc (-M) 0 := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hm⟩⟩
    simpa [bandVol, Measure.restrict_restrict, e, Real.volume_real_Ioc, hm] using
      const ((bandVol M).restrict (Iic 0)) c
  have hc' : AddsTo (bandVol M) (fun _ => c/2) (M * c) := by
    convert const (bandVol M) (c/2) using 1
    rw [bandVol_mass hm]
    ring
  simpa using (h'.add hc).sub hc'

end OAI.MeasureTheory.Langlands
