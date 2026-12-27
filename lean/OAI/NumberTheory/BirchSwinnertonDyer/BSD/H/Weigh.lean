module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Profile
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.RowLen

/-! Lengths for digit tests; measurability, products, and the pointwise shift formula. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.H
open Ink MeasureTheory Filter Model

namespace Tests

variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]

section
variable {T : Type*}

def prod (F : Tests p D T) (G : Tests p E T) : Tests p (D × E) T :=
  (F.comp (.fst ..)).concat (G.comp (.snd ..))

lemma threshold_full [Finite D] (t : T → ℝ) : ∀ i, (full p D t).threshold i = t := by
  unfold full
  by_cases h : Dies p D
  · rw [_root_.dite_eq_left h]; intro; rfl
  · rw [_root_.dite_eq_right h]; exact fun i => Empty.elim i

variable [MeasurableSpace T] {F G : Tests p D T} {μ : Measure T} {t : T → ℝ}

/-- Integrable majorant. -/
structure Tame (F : Tests p D T) (μ : Measure T) : Prop where
  meas (i) : AEMeasurable (F.threshold i) μ
  upper : ∃ b, Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ i, F.threshold i x ≤ b x

lemma Tame.concat (h : F.Tame μ) (g : G.Tame μ) : Tame (F.concat G) μ where
  meas
    | .inl i => h.meas i
    | .inr i => g.meas i
  upper := by
    obtain ⟨_,hi,hb⟩ := h.upper
    obtain ⟨_,gi,gb⟩ := g.upper
    refine ⟨_,hi.sup gi,?_⟩
    filter_upwards [hb,gb] with x hx gx
    rintro (i|i)
    exact le_sup_of_le_left (hx i)
    exact le_sup_of_le_right (gx i)

lemma Tame.boost (h : F.Tame μ) (ht : Integrable t μ) : Tame (F.boost t) μ where
  meas i := (h.meas i).add ht.aestronglyMeasurable.aemeasurable
  upper := by
    obtain ⟨_,hi,hb⟩ := h.upper
    exact ⟨_,hi.add ht,hb.mono fun _ hh i => add_le_add_left (hh i) _⟩

lemma tame_of_integrable (h : ∀ i, Integrable (F.threshold i) μ) : F.Tame μ where
  meas i := (h i).aestronglyMeasurable.aemeasurable
  upper := by
    let := Fintype.ofFinite F.ι
    refine ⟨fun x => ∑ i, |F.threshold i x|, integrable_finsetSum _ (fun i _ => (h i).abs), ?_⟩
    filter_upwards with x i
    refine (le_abs_self _).trans ?_
    exact Finset.single_le_sum (f := fun i => |F.threshold i x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

variable [Finite D]

lemma tame_full (ht : Integrable t μ) : Tame (full p D t) μ :=
  tame_of_integrable fun i => by rwa [threshold_full]

lemma Tame.shift (h : F.Tame μ) (ht : Integrable t μ) : Tame (F.shift t) μ :=
  (h.boost ht).concat (tame_full ht)

end

/-- Tests of bounded duration on the positive belt. -/
structure Ribbon (F : Tests p D ℝ) (m : ℝ) : Prop where
  nn : 0 ≤ m
  meas (i) : Measurable (F.threshold i)
  bound (i) : ∀ r ∈ belt p, F.threshold i r ≤ m*r

/-- No nontrivial tests on the negative half-axis. -/
def Dim (F : Tests p D ℝ) : Prop := ∀ i, ∀ r : ℝ, r ≤ 0 → F.threshold i r ≤ 0

variable {F G : Tests p D ℝ} {m : ℝ}

lemma Ribbon.mono (h : F.Ribbon m) {n} (hn : m ≤ n) : F.Ribbon n where
  nn := h.nn.trans hn
  meas := h.meas
  bound i r hr := (h.bound i r hr).trans (mul_le_mul_of_nonneg_right hn (belt_pos _ hr).le)

lemma Ribbon.concat (h : F.Ribbon m) (g : G.Ribbon m) : Ribbon (F.concat G) m where
  nn := h.nn
  meas
    | .inl i => h.meas i
    | .inr i => g.meas i
  bound
    | .inl i => h.bound i
    | .inr i => g.bound i

lemma Dim.concat (h : F.Dim) (g : G.Dim) : Dim (F.concat G)
  | .inl i => h i
  | .inr i => g i

lemma Ribbon.comp (h : F.Ribbon m) (e : E →+ D) : Ribbon (F.comp e) m :=
  ⟨h.nn,h.meas,h.bound⟩

lemma Dim.comp (h : F.Dim) (e : E →+ D) : Dim (F.comp e) := h

lemma Ribbon.prod {G : Tests p E ℝ} (h : F.Ribbon m) (g : G.Ribbon m) :
    Ribbon (F.prod G) m := (h.comp _).concat (g.comp _)

lemma Dim.prod {G : Tests p E ℝ} (h : F.Dim) (g : G.Dim) :
    Dim (F.prod G) := (h.comp _).concat (g.comp _)

lemma Dim.kernel (h : F.Dim) {r} (hr : r ≤ 0) : F.kernel r = ⊤ :=
  F.kernel_eq_top fun i => h i r hr

lemma Ribbon.slide_le (h : F.Ribbon m) {r} (hr : r ∈ belt p) :
    slide (m*r) ⊤ ≤ F.kernel r := F.slide_le_kernel fun i => h.bound i r hr

lemma Ribbon.tame (h : F.Ribbon m) : F.Tame (ringMeasure p) where
  meas i := (h.meas i).aemeasurable
  upper := ⟨_,(ring_integrable p).const_mul m,(belt_ae p).mono fun _ hr i => h.bound i _ hr⟩

lemma Ribbon.tame_signed (h : F.Ribbon m) (d : F.Dim)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {g : T → ℝ}
    (hg : Integrable g μ) (hr : ∀ᵐ x ∂μ, |g x| ∈ belt p) :
    Tame (F.reindex g) μ where
  meas i := (h.meas i).comp_aemeasurable hg.1.aemeasurable
  upper := by
    refine ⟨_,hg.abs.const_mul m,?_⟩
    filter_upwards [hr] with x hx i
    change F.threshold i (g x) ≤ m * |g x|
    rcases le_total (g x) 0 with ha|ha
    · exact (d i _ ha).trans (mul_nonneg h.nn (abs_nonneg _))
    · rw [abs_of_nonneg ha] at hx ⊢
      exact h.bound i _ hx

end Tests

lemma Model.Profile.Cap.ribbon {p : Nat.Primes} {D : Type} [AddCommGroup D]
    {f : Profile p D} {k t : ℝ} (h : f.Cap t) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    (f.tests k).Ribbon (k*t) where
  nn := mul_nonneg hk ht
  meas := f.threshold_measurable k
  bound i r hr := by
    have hr' := (belt_pos _ hr).le
    simp only [tests, Set.indicator]
    split
    · rw [mul_right_comm k t]
      exact mul_le_mul_of_nonneg_left (h i) (mul_nonneg hk hr')
    · exact mul_nonneg (mul_nonneg hk ht) hr'

end BSD.H

namespace BSD.H
open Ink MeasureTheory Filter Model

namespace Tests

variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {T : Type*} (F G : Tests p D T)

def weight (x : T) : ℝ := len ⊤ (F.kernel x)

lemma weight_nonneg (x : T) : 0 ≤ F.weight x := len_nonneg ..

@[simp] lemma thin (x : T) : Thin (F.kernel x) :=
  Thin.iInf fun _ => DRow.ker_thin _ _

lemma weight_anti {x y : T} (h : G.kernel y ≤ F.kernel x) : F.weight x ≤ G.weight y :=
  len_mono (G.thin y) le_rfl h

lemma weight_concat (x : T) : (F.concat G).weight x =
    F.weight x + len (F.kernel x) (G.kernel x) := by
  rw [weight,kernel_concat,len_top_inf (F.thin x) (G.thin x),weight]

@[simp] lemma weight_empty (x : T) : (empty : Tests p D T).weight x = 0 := by simp [weight]

section
variable [Fintype F.ι]

lemma weight_le (x : T) : F.weight x ≤ ∑ i, (F.row i).k * (F.threshold i x)⁺ :=
  le_trans (len_iInf_le _ (fun _ => DRow.ker_thin _ _))
    (Finset.sum_le_sum fun _ _ => DRow.len_ker_le _ _)

lemma len_le (x y : T) : len (F.kernel y) (F.kernel x) ≤
    ∑ i, (F.row i).k * (F.threshold i x - F.threshold i y)⁺ :=
  le_trans (len_iInf_iInf_le _ (fun _ => DRow.ker_thin _ _))
    (Finset.sum_le_sum fun _ _ => DRow.len_ker_ker_le' _ _ _)

lemma weight_sub (x y : T) : F.weight x - F.weight y ≤
    ∑ i, (F.row i).k * (F.threshold i x - F.threshold i y)⁺ :=
  le_trans (sub_le_iff_le_add'.mpr (len_triangle ⊤ (F.thin y) (F.thin x))) (F.len_le x y)

end

open Topology

lemma continuous_weight [TopologicalSpace T] (h : ∀ i, Continuous (F.threshold i)) :
    Continuous F.weight := by
  let := Fintype.ofFinite F.ι
  rw [continuous_iff_continuousAt]
  intro x
  let d (x y : T) := ∑ i, (F.row i).k * (F.threshold i x - F.threshold i y)⁺
  have h₁ : Continuous (fun y => F.weight x - d x y) := by unfold d; fun_prop
  have h₂ : Continuous (fun y => F.weight x + d y x) := by unfold d; fun_prop
  have h0 : d x x = 0 := by simp [d]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun y => F.weight x - d x y) (𝓝 x) (𝓝 (F.weight x)) by
      simpa only [h0,sub_zero] using h₁.tendsto x)
    (show Tendsto (fun y => F.weight x + d y x) (𝓝 x) (𝓝 (F.weight x)) by
      simpa only [h0,add_zero] using h₂.tendsto x)
    (fun y => sub_le_comm.mp (F.weight_sub x y))
    (fun y => sub_le_iff_le_add'.mp (F.weight_sub y x))

private lemma measurable_aux :
    Measurable (F.retune fun i (x : F.ι → ℝ) => x i).weight :=
  (continuous_weight _ (fun i => continuous_apply i)).measurable

section
variable [MeasurableSpace T] {μ : Measure T}

lemma measurable_weight (h : ∀ i, Measurable (F.threshold i)) : Measurable F.weight :=
  F.measurable_aux.comp (_root_.Measurable.of_eval (f := fun x i => F.threshold i x) h)

lemma aemeasurable_weight (h : ∀ i, AEMeasurable (F.threshold i) μ) : AEMeasurable F.weight μ :=
  F.measurable_aux.comp_aemeasurable
    (_root_.AEMeasurable.of_eval (f := fun x i => F.threshold i x) h)

variable {F G} in
lemma Tame.integrable (h : F.Tame μ) : Integrable F.weight μ := by
  let := Fintype.ofFinite F.ι
  obtain ⟨b,hi,hb⟩ := h.upper
  have hh : Integrable (fun x => ∑ i, (F.row i).k * (b x)⁺) μ :=
    integrable_finsetSum _ fun _ _ => hi.pos_part.const_mul _
  refine hh.mono' (F.aemeasurable_weight h.meas).aestronglyMeasurable ?_
  filter_upwards [hb] with x hx
  rw [Real.norm_of_nonneg (F.weight_nonneg x)]
  exact (F.weight_le x).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (posPart_mono (hx i)) (Nat.cast_nonneg _))

lemma integrable_weight (h : ∀ i, Integrable (F.threshold i) μ) : Integrable F.weight μ :=
  (tame_of_integrable h).integrable

variable {F G} in
lemma Tame.integrable_len (h : F.Tame μ) (g : G.Tame μ) :
    Integrable (fun x => len (F.kernel x) (G.kernel x)) μ :=
  ((h.concat g).integrable.sub h.integrable).congr (Eventually.of_forall fun x =>
    sub_eq_of_eq_add' (F.weight_concat G x))

end

lemma weight_comp_le (e : E →+ D) (x : T) : (F.comp e).weight x ≤ F.weight x := by
  rw [weight,kernel_comp]
  exact len_top_comap_le _ (F.thin x)

lemma weight_comp_of_surj {e : E →+ D} (he : Function.Surjective e) (x : T) :
    (F.comp e).weight x = F.weight x := by
  rw [weight,kernel_comp]
  exact len_top_comap_surj (Bits.map_surjective p he) _

lemma kernel_prod (G : Tests p E T) (x : T) :
    (F.prod G).kernel x =
      ((F.kernel x).prod (G.kernel x)).comap
        (Bits.prod p D E : _ →ₗ[Ink p] _) := by
  rw [prod,kernel_concat,kernel_comp,kernel_comp]
  ext; simp [Submodule.mem_prod,Bits.prod_fst,Bits.prod_snd]

lemma weight_prod (G : Tests p E T) (x : T) :
    (F.prod G).weight x = F.weight x + G.weight x := by
  rw [weight,kernel_prod,len_top_comap_equiv]
  exact len_top_prod (F.thin _) (G.thin _)

def loss (x : T) (t : ℝ) : ℝ := len (slide t (G.kernel x)) (F.kernel x)

lemma loss_nonneg (x : T) (t : ℝ) : 0 ≤ F.loss G x t := len_nonneg ..

lemma loss_le_weight (x : T) (t : ℝ) : F.loss G x t ≤ F.weight x :=
  len_le_top _ (F.thin x)

lemma loss_zero (x : T) : F.loss G x 0 = len (G.kernel x) (F.kernel x) := by simp [loss]

lemma loss_anti (x : T) : Antitone (F.loss G x) :=
  fun _ _ h => len_mono (F.thin x) (slide_anti h _) le_rfl

lemma loss_of_le {x : T} (h : G.kernel x ≤ F.kernel x) (t : ℝ) : F.loss G x t = 0 :=
  len_zero ((slide_le ..).trans h)

lemma loss_vanish {x : T} {t} (h : slide t ⊤ ≤ F.kernel x) : F.loss G x t = 0 :=
  len_zero ((slide_mono _ le_top).trans h)

variable [Finite D] (hd : Dies p D)
include hd

lemma loss_sub (x : T) (s t : ℝ) :
    F.loss G x s - F.loss G x t ≤ Real.log (Nat.card D) / Real.log p * (t⁺ - s⁺)⁺ := by
  rw [sub_le_iff_le_add, ← Bits.len_slide_slide hd (G.thin x)]
  exact len_triangle _ ((Bits.thin_slide_iff hd).mpr (G.thin x)) (F.thin x)

lemma weight_bound {x : T} {t} (h : slide t ⊤ ≤ F.kernel x) :
    F.weight x ≤ Real.log (Nat.card D) / Real.log p * t⁺ := by
  rw [← Bits.len_slide_top hd]
  exact len_mono (Bits.thin_slide hd t) le_rfl h

lemma weight_full (t : T → ℝ) (x : T) :
    (full p D t).weight x = Real.log (Nat.card D) / Real.log p * (t x)⁺ := by
  rw [weight,kernel_full hd,Bits.len_slide_top hd]

lemma weight_shift {t : T → ℝ} {x} (h : 0 ≤ t x) :
    (F.shift t).weight x = Real.log (Nat.card D) / Real.log p * t x + F.weight x := by
  rw [weight,kernel_shift _ hd h,Bits.len_top_slide hd (F.thin _),posPart_of_nonneg h,weight]

lemma forward {t : T → ℝ} {x} (h : 0 ≤ t x) :
    (F.concat (G.shift t)).weight x =
      Real.log (Nat.card D) / Real.log p * t x + G.weight x + F.loss G x (t x) := by
  rw [← weight_shift G hd h,weight,kernel_concat,inf_comm,
    len_top_inf ((G.shift t).thin x) (F.thin x),weight,loss,kernel_shift _ hd h]

lemma backward {t : T → ℝ} {x} (h : t x ≤ 0) :
    (F.concat (G.shift t)).weight x = F.weight x + G.loss F x (-t x) := by
  have hs := Bits.len_top_slide hd ((F.thin x).inf ((G.shift t).thin x)) (-t x)
  rw [F.slide_joint G hd h, len_top_inf ((Bits.thin_slide_iff hd).mpr (F.thin x)) (G.thin x),
    Bits.len_top_slide hd (F.thin x), add_assoc] at hs
  rw [weight,kernel_concat]
  exact add_left_cancel hs.symm

lemma integrable_loss [MeasurableSpace T] {μ : Measure T}
    (hf : F.Tame μ) (hg : G.Tame μ) {t : T → ℝ} (ht : Integrable t μ) :
    Integrable (fun x => F.loss G x (t x)) μ := by
  refine ((hg.shift ht.pos_part).integrable_len hf).congr (Eventually.of_forall fun x => ?_)
  change len ((G.shift fun x => (t x)⁺).kernel x) _ = F.loss G x (t x)
  rw [kernel_shift G hd (t := fun x => (t x)⁺) (posPart_nonneg _),slide_posPart,loss]

end Tests

namespace Tests
variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  (F G : Tests p D ℝ)

def bill : ℝ := ∫ r, F.weight r ∂ringMeasure p

lemma bill_nonneg : 0 ≤ F.bill := integral_nonneg F.weight_nonneg

lemma bill_eq (h : ∀ r ∈ belt p, F.kernel r = G.kernel r) : F.bill = G.bill :=
  integral_congr_ae ((belt_ae p).mono fun r hr => by rw [weight,weight,h r hr])

lemma bill_comp_of_surj {e : E →+ D} (he : Function.Surjective e) :
    (F.comp e).bill = F.bill :=
  integral_congr_ae (Eventually.of_forall (F.weight_comp_of_surj he))

variable {F G} {m n : ℝ}

lemma bill_prod {G : Tests p E ℝ} (hf : F.Ribbon m) (hg : G.Ribbon n) :
    (F.prod G).bill = F.bill + G.bill := by
  unfold bill
  simp_rw [weight_prod]
  exact integral_add hf.tame.integrable hg.tame.integrable

lemma bill_le (hf : F.Ribbon m) (hg : G.Ribbon n)
    (h : ∀ r ∈ belt p, G.kernel r ≤ F.kernel r) : F.bill ≤ G.bill :=
  integral_mono_ae hf.tame.integrable hg.tame.integrable
    ((belt_ae p).mono fun r hr => F.weight_anti G (h r hr))

lemma linear_integral (p : Nat.Primes) (b m : ℝ) :
    ∫ r, b / Real.log p * (m*r) ∂ringMeasure p = b*m := by
  have hp := Real.log_pos (p_one p)
  rw [integral_const_mul,integral_const_mul,ring_integral]
  field_simp

variable [Finite D] (hd : Dies p D)
include hd

lemma Ribbon.weight_le (hf : F.Ribbon m) {r} (hr : r ∈ belt p) :
    F.weight r ≤ Real.log (Nat.card D) / Real.log p * (m*r) := by
  simpa only [posPart_of_nonneg (mul_nonneg hf.nn (belt_pos p hr).le)] using
    F.weight_bound hd (hf.slide_le hr)

lemma Ribbon.bill_le (hf : F.Ribbon m) :
    F.bill ≤ Real.log (Nat.card D) * m := by
  rw [← linear_integral p]
  exact integral_mono_ae hf.tame.integrable (((ring_integrable p).const_mul _).const_mul _)
    ((belt_ae p).mono fun _ hr => hf.weight_le hd hr)

lemma bill_of_slide (hm : 0 ≤ m)
    (h : ∀ r ∈ belt p, F.kernel r = slide (m*r) ⊤) :
    F.bill = Real.log (Nat.card D) * m := by
  rw [← linear_integral p]
  refine integral_congr_ae ((belt_ae p).mono fun r hr => ?_)
  rw [weight,h r hr,Bits.len_slide_top hd,posPart_of_nonneg (mul_nonneg hm (belt_pos p hr).le)]

lemma bill_full (hm : 0 ≤ m) {t : ℝ → ℝ} (ht : ∀ r ∈ belt p, t r = m*r) :
    (full p D t).bill = Real.log (Nat.card D) * m :=
  bill_of_slide hd hm fun r hr => by rw [kernel_full hd,ht r hr]

lemma bill_of_shift (hf : F.Ribbon n) (hm : 0 ≤ m)
    (h : ∀ r ∈ belt p, G.kernel r = slide (m*r) (F.kernel r)) :
    G.bill = Real.log (Nat.card D) * m + F.bill := by
  rw [← linear_integral p, bill,bill, ← integral_add
    (((ring_integrable p).const_mul _).const_mul _) hf.tame.integrable]
  refine integral_congr_ae ((belt_ae p).mono fun r hr => ?_)
  rw [weight,h r hr,Bits.len_top_slide hd (F.thin _),
    posPart_of_nonneg (mul_nonneg hm (belt_pos p hr).le)]
  rfl
end BSD.H.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
