module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.Calculus.RightDerivative.Calculus

/-!
# History spaces

A convenient choice for working with fields depending on time, with
possible jumps at timesteps etc. `Cad E` consists of càdlàg functions
on the real line (no quotient). We require limits at ±∞.
Includes linear clipping and retiming.
-/

open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace ValuationHistory
open Filter Set Topology

section TO
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]

/-- Right continuous with left limits and limits at infinity. -/
structure IsCad (f : ℝ → E) : Prop where
  right : ∀ t, Tendsto f (𝓝[≥] t) (𝓝 (f t))
  left : ∀ t, ∃ e, Tendsto f (𝓝[<] t) (𝓝 e)
  top : ∃ e, Tendsto f atTop (𝓝 e)
  bot : ∃ e, Tendsto f atBot (𝓝 e)

namespace IsCad
variable {f : ℝ → E}

lemma const (e : E) : IsCad (fun _ => e) :=
  ⟨fun _ => tendsto_const_nhds, fun _ => ⟨_, tendsto_const_nhds⟩,
    ⟨_, tendsto_const_nhds⟩, ⟨_, tendsto_const_nhds⟩⟩

lemma map (hf : IsCad f) {g : E → F} (hg : Continuous g) :
    IsCad (fun t => g (f t)) :=
  ⟨fun t => hg.continuousAt.tendsto.comp (hf.right t),
    fun t => (hf.left t).imp' g (fun _ h => hg.continuousAt.tendsto.comp h),
    hf.top.imp' g (fun _ h => hg.continuousAt.tendsto.comp h),
    hf.bot.imp' g (fun _ h => hg.continuousAt.tendsto.comp h)⟩

lemma ofContinuous (hc : Continuous f)
    (ht : ∃ e, Tendsto f atTop (𝓝 e)) (hb : ∃ e, Tendsto f atBot (𝓝 e)) : IsCad f :=
  ⟨fun _ => hc.continuousAt.continuousWithinAt,
    fun _ => ⟨_, hc.continuousAt.continuousWithinAt⟩, ht, hb⟩

lemma projIcc (a b : ℝ) (h : a ≤ b) : IsCad (Set.projIcc a b h) := by
  have : Fact (a ≤ b) := ⟨h⟩
  exact ofContinuous continuous_projIcc
    ⟨_, tendsto_atTop_iSup (monotone_projIcc h)⟩ ⟨_, tendsto_atBot_iInf (monotone_projIcc h)⟩

lemma clamp (a b : ℝ) : IsCad (fun t => min b (max a t)) := by
  rcases le_total a b with h | h
  · simp only [min_max_distrib_left, min_eq_right h]
    exact (projIcc a b h).map continuous_subtype_val
  · simp only [min_eq_left (h.trans (le_max_left ..))]
    exact const _

lemma prod (hf : IsCad f) {g : ℝ → F} (hg : IsCad g) :
    IsCad (fun t => (f t, g t)) :=
  ⟨fun t => (hf.right t).prodMk_nhds (hg.right t),
    fun t => ⟨_, (hf.left t).choose_spec.prodMk_nhds (hg.left t).choose_spec⟩,
    ⟨_, hf.top.choose_spec.prodMk_nhds hg.top.choose_spec⟩,
    ⟨_, hf.bot.choose_spec.prodMk_nhds hg.bot.choose_spec⟩⟩

lemma pi {ι : Type*} {g : ℝ → ι → E} (h : ∀ i, IsCad (fun t => g t i)) :
    IsCad g := by
  have H (l : Filter ℝ) (h : ∀ i, ∃ x, Tendsto (fun t => g t i) l (𝓝 x)) :
      ∃ x, Tendsto g l (𝓝 x) := by
    choose x hx using h
    exact ⟨x, tendsto_pi_nhds.mpr hx⟩
  exact ⟨fun t => tendsto_pi_nhds.mpr fun i => (h i).right t,
    fun t => H _ (fun i => (h i).left t), H _ (fun i => (h i).top), H _ (fun i => (h i).bot)⟩

variable {g : ℝ → E}

/-- Splice at a cut; the value at the cut comes from the right. -/
theorem splice (hf : IsCad f) (hg : IsCad g) (a : ℝ) :
    IsCad fun t => if t < a then f t else g t where
  right t := by
    split
    · rename_i h
      exact (hf.right _).congr' ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds
        |>.mono fun _ h' => (ite_eq_left h').symm)
    · rename_i h
      exact (hg.right _).congr' (eventually_mem_nhdsWithin.mono fun _ h' =>
        (ite_eq_right (not_lt_of_ge ((le_of_not_gt h).trans h'))).symm)
  left t := by
    rcases le_or_gt t a with h | h
    · exact (hf.left t).imp fun _ hlim => hlim.congr'
        (eventually_mem_nhdsWithin.mono fun _ h' => (ite_eq_left (lt_of_lt_of_le h' h)).symm)
    · exact (hg.left t).imp fun _ hlim => hlim.congr'
        ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds |>.mono fun _ h' =>
          (ite_eq_right h'.not_gt).symm)
  top := hg.top.imp fun _ hlim => hlim.congr'
    ((eventually_ge_atTop a).mono fun _ h => (ite_eq_right h.not_gt).symm)
  bot := hf.bot.imp fun _ hlim => hlim.congr'
    ((eventually_lt_atBot a).mono fun _ h => (ite_eq_left h).symm)

/-- Classification of ultrafilter limits using the extended real line. -/
lemma ultra (hf : IsCad f) (u : Ultrafilter ℝ) : ∃ e, Tendsto f u (𝓝 e) := by
  obtain ⟨t, ht⟩ : ∃ t : EReal, Tendsto (fun x : ℝ => Real.toEReal (id x)) u (𝓝 t) :=
    ⟨_, (u.map Real.toEReal).le_nhds_lim⟩
  cases t
  · rw [EReal.tendsto_coe_nhds_bot_iff, tendsto_id'] at ht
    exact ⟨_, hf.bot.choose_spec.mono_left ht⟩
  · rw [EReal.tendsto_coe, tendsto_id', ← nhdsLT_sup_nhdsGE, Ultrafilter.le_sup_iff] at ht
    exact ht.elim (fun h => ⟨_, (hf.left _).choose_spec.mono_left h⟩)
      (fun h => ⟨_, (hf.right _).mono_left h⟩)
  · rw [EReal.tendsto_coe_nhds_top_iff, tendsto_id'] at ht
    exact ⟨_, hf.top.choose_spec.mono_left ht⟩

/-- Compact closure of range.

The only subtlety is passing from range to closure: if u is an ultrafilter
on the closure, blur it by the neighborhood filter to get l; then every set
in l meets the range, so we can choose an ultrafilter on ℝ whose image
refines l. By `ultra`, this gives an adherence point of l. By regularity
it is also adherent (hence a limit) for u. -/
lemma compact [RegularSpace E] (hf : IsCad f) : IsCompact (closure (range f)) := by
  refine isCompact_iff_ultrafilter_le_nhds.mpr fun u hu => ?_
  let l := (u : Filter E).bind 𝓝
  have : NeBot (comap f l) := by
    refine comap_neBot_iff.mpr fun S hS => ?_
    obtain ⟨x, hx, hS⟩ := Filter.nonempty_of_mem (inter_mem (le_principal_iff.mp hu)
      (show {x | S ∈ 𝓝 x} ∈ (u : Filter E) from hS))
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually hS).exists
    exact ⟨t, ht⟩
  obtain ⟨e, he⟩ := hf.ultra (Ultrafilter.of (comap f l))
  have hf' : Tendsto f (Ultrafilter.of (comap f l)) l :=
    map_le_iff_le_comap.mpr (Ultrafilter.of_le _)
  refine ⟨e, isClosed_closure.mem_of_tendsto he (Eventually.of_forall fun _ =>
    subset_closure (mem_range_self _)), fun S hS => ?_⟩
  obtain ⟨V, hV, hc, hsub⟩ := exists_mem_nhds_isClosed_subset hS
  rcases u.mem_or_compl_mem V with h | h
  · exact mem_of_superset h hsub
  · have hl : Vᶜ ∈ l := mem_of_superset (f := (u : Filter E)) h (fun x => hc.isOpen_compl.mem_nhds)
    obtain ⟨_, h, h'⟩ := Filter.nonempty_of_mem (inter_mem (he hV) (hf' hl))
    exact (h' h).elim

end IsCad
end TO

namespace IsCad

variable {a b : ℝ}

/-- Checking càdlàg for a clip to `[a,b)`: just check right continuity
on `[a,b)` and left limits on `(a,b]`. -/
lemma clip {E : Type*} [TopologicalSpace E] {f : ℝ → E} {x}
    (off : ∀ t ∉ Ico a b, f t = x)
    (right : ∀ t ∈ Ico a b, Ico a b ∈ 𝓝[≥] t → Tendsto f (𝓝[≥] t) (𝓝 (f t)))
    (left : ∀ t ∈ Ioc a b, Ico a b ∈ 𝓝[<] t → ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)) : IsCad f := by
  have before {l : Filter ℝ} (h : ∀ᶠ t in l, t < a) : Tendsto f l (𝓝 x) :=
    tendsto_const_nhds.congr' (h.mono fun t ht => (off t fun e => ht.not_ge e.1).symm)
  have after {l : Filter ℝ} (h : ∀ᶠ t in l, b ≤ t) : Tendsto f l (𝓝 x) :=
    tendsto_const_nhds.congr' (h.mono fun t ht => (off t fun e => e.2.not_ge ht).symm)
  constructor
  · intro t
    by_cases ht : t ∈ Ico a b
    · exact right _ ht (mem_of_superset (Ico_mem_nhdsGE ht.2) (Ico_subset_Ico_left ht.1))
    rw [off _ ht]
    rcases lt_or_ge t a with h | h
    · exact before (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h))
    have : b ≤ t := le_of_not_gt fun e => ht ⟨h, e⟩
    exact after (eventually_mem_nhdsWithin.mono fun _ e => this.trans e)
  · intro t
    rcases le_or_gt t a with h | h
    · exact ⟨_, before (eventually_mem_nhdsWithin.mono fun _ e =>
        (mem_Iio.mp e).trans_le h)⟩
    rcases le_or_gt t b with h' | h'
    · exact left _ ⟨h, h'⟩ (mem_of_superset (Ico_mem_nhdsLT h) (Ico_subset_Ico_right h'))
    · exact ⟨_, after (mem_nhdsWithin_of_mem_nhds (le_mem_nhds h'))⟩
  · exact ⟨_, after (eventually_ge_atTop b)⟩
  · exact ⟨_, before (eventually_lt_atBot a)⟩

variable {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ → E}

lemma indicator_Ico (hc : ContinuousOn f (Icc a b)) : IsCad ((Ico a b).indicator f) := by
  have lim {t} (ht : t ∈ Icc a b) {s} (h : Ico a b ∈ 𝓝[s] t) :
      Tendsto ((Ico a b).indicator f) (𝓝[s] t) (𝓝 (f t)) :=
    ((hc t ht).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset h Ico_subset_Icc_self))).congr' (by
        filter_upwards [h] with x hx using (indicator_of_mem hx f).symm)
  apply clip (fun _ ht => indicator_of_notMem ht f)
  · intro t ht h
    rw [indicator_of_mem ht]
    exact lim (Ico_subset_Icc_self ht) h
  · exact fun t ht h => ⟨_, lim (Ioc_subset_Icc_self ht) h⟩

lemma of_quiet (hc : Continuous f) (hz : EqOn f 0 (Ioo a b)ᶜ) : IsCad f :=
  clip (a := a) (b := b) (x := 0) (fun _ ht => hz (fun h => ht (Ioo_subset_Ico_self h)))
    (fun _ _ _ => hc.continuousAt.continuousWithinAt)
    (fun _ _ _ => ⟨_, hc.continuousAt.continuousWithinAt⟩)

end IsCad

namespace IsCad
variable {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}

lemma add (hf : IsCad f) (hg : IsCad g) : IsCad (fun t => f t + g t) :=
  (hf.prod hg).map continuous_add

lemma neg (hf : IsCad f) : IsCad (fun t => -f t) :=
  hf.map continuous_neg

lemma sub (hf : IsCad f) (hg : IsCad g) : IsCad (fun t => f t - g t) :=
  (hf.prod hg).map continuous_sub

end IsCad

/-! ## Sup norm and elementary operations -/

/-- Underlying group of `Cad`. -/
def Cad.subgroup (E : Type*) [NormedAddCommGroup E] : AddSubgroup (ℝ → E) where
  carrier := {f | IsCad f}
  zero_mem' := IsCad.const _
  add_mem' := IsCad.add
  neg_mem' := IsCad.neg

/-- Càdlàg histories, sup norm. Require limits at infinity. -/
def Cad (E : Type*) [NormedAddCommGroup E] : Type _ :=
  Cad.subgroup E
deriving AddCommGroup

namespace Cad
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

def mk (f : ℝ → E) (h : IsCad f) : Cad E := ⟨f, h⟩

instance : FunLike (Cad E) ℝ E := ⟨Subtype.val, Subtype.val_injective⟩

@[simp] lemma mk_apply (f : ℝ → E) (h : IsCad f) (t) : mk f h t = f t := rfl

lemma isCad (f : Cad E) : IsCad f := f.2

@[ext] lemma ext {f g : Cad E} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext _ _ h

lemma right (f : Cad E) (t) : Tendsto f (𝓝[≥] t) (𝓝 (f t)) := f.isCad.right t

lemma left (f : Cad E) (t) : ∃ e, Tendsto f (𝓝[<] t) (𝓝 e) := f.isCad.left t

@[simp] lemma zero_apply (t) : (0 : Cad E) t = 0 := rfl
@[simp] lemma add_apply (f g : Cad E) (t) : (f + g) t = f t + g t := rfl
@[simp] lemma neg_apply (f : Cad E) (t) : (-f) t = -f t := rfl
@[simp] lemma sub_apply (f g : Cad E) (t) : (f - g) t = f t - g t := rfl

instance : Norm (Cad E) := ⟨fun f => ⨆ t, ‖f t‖⟩

lemma norm_def (f : Cad E) : ‖f‖ = ⨆ t, ‖f t‖ := rfl

lemma norm_apply_le (f : Cad E) (t) : ‖f t‖ ≤ ‖f‖ := by
  obtain ⟨C, h⟩ := f.isCad.compact.exists_bound_of_continuousOn continuousOn_id
  exact le_ciSup (f := fun s => ‖f s‖)
    ⟨C, by rintro _ ⟨s, rfl⟩; exact h _ (subset_closure (mem_range_self _))⟩ t

lemma norm_le {f : Cad E} {c : ℝ} (h : ∀ t, ‖f t‖ ≤ c) : ‖f‖ ≤ c := ciSup_le h

lemma norm_le_iff {f : Cad E} {c : ℝ} : ‖f‖ ≤ c ↔ ∀ t, ‖f t‖ ≤ c :=
  ⟨fun h t => (f.norm_apply_le t).trans h, norm_le⟩

instance : NormedAddCommGroup (Cad E) := AddGroupNorm.toNormedAddCommGroup {
  toFun := norm
  map_zero' := by simp [norm_def]
  add_le' f g := norm_le fun t =>
    (norm_add_le _ _).trans (add_le_add (f.norm_apply_le t) (g.norm_apply_le t))
  neg' := by simp [norm_def]
  eq_zero_of_map_eq_zero' f h := ext fun t =>
    norm_le_zero_iff.mp ((f.norm_apply_le t).trans h.le)
}

/-- Postcomposition with a continuous map. -/
def map (g : E → F) (hg : Continuous g) (f : Cad E) : Cad F :=
  mk _ (f.isCad.map hg)
@[simp] lemma map_apply (g : E → F) (hg : Continuous g) (f : Cad E) (t) :
    map g hg f t = g (f t) := rfl

/-- Product, pointwise. -/
def prod (f : Cad E) (g : Cad F) : Cad (E × F) :=
  mk _ (f.isCad.prod g.isCad)
@[simp] lemma prod_apply (f : Cad E) (g : Cad F) (t) :
    prod f g t = (f t, g t) := rfl

/-- Constant history. -/
def const (x : E) : Cad E := mk _ (IsCad.const x)
@[simp] lemma const_apply (x : E) (t) : const x t = x := rfl

@[simp] lemma norm_const (x : E) : ‖const x‖ = ‖x‖ := by simp [norm_def]

section Module
variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

instance : SMul 𝕜 (Cad E) where
  smul c := map (c • ·) (continuous_const.smul continuous_id)
@[simp] lemma smul_apply (c : 𝕜) (f : Cad E) (t) : (c • f) t = c • f t := rfl

instance : Module 𝕜 (Cad E) :=
  Function.Injective.module 𝕜
    (⟨⟨fun f => ⇑f, rfl⟩, fun _ _ => rfl⟩ : Cad E →+ (ℝ → E))
    DFunLike.coe_injective (fun _ _ => rfl)

instance : NormedSpace 𝕜 (Cad E) where
  norm_smul_le c f := norm_le fun t =>
    (norm_smul_le c (f t)).trans
      (mul_le_mul_of_nonneg_left (f.norm_apply_le t) (norm_nonneg _))

end Module
end Cad

/-! ## Bounds, integration and completeness -/

open _root_.MeasureTheory

namespace Cad
variable {E : Type*} [NormedAddCommGroup E]

lemma dist_apply_le (f g : Cad E) (t) : dist (f t) (g t) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_apply_le (f - g) _

lemma continuousOnR (f : Cad E) {I : Set ℝ} : ContinuousOnR f I :=
  fun _ _ => (f.right _).mono_left (nhdsWithin_mono _ inter_subset_right)

lemma stronglyMeasurable (f : Cad E) : StronglyMeasurable f :=
  f.continuousOnR.stronglyMeasurable

lemma intervalIntegrable (f : Cad E) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rcases le_total a b with h | h
  · exact f.continuousOnR.intervalIntegrable h (fun t _ => f.norm_apply_le t)
  · exact (f.continuousOnR.intervalIntegrable h (fun t _ => f.norm_apply_le t)).symm

section Normed
variable [NormedSpace ℝ E]

/-- Evaluation as a continuous linear map. -/
def eval (t : ℝ) : Cad E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun f := f t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by rw [one_mul]; exact f.norm_apply_le t)

@[simp] lemma eval_apply (t : ℝ) (f : Cad E) : eval t f = f t := rfl

lemma norm_intervalIntegral_le (f : Cad E) (a b : ℝ) :
    ‖∫ t in a..b, f t‖ ≤ |b - a| * ‖f‖ := by
  rw [mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => f.norm_apply_le t)

/-- Interval integral on histories. -/
def ii (a b : ℝ) : Cad E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun f := ∫ t in a..b, f t
      map_add' f g := intervalIntegral.integral_add
        (f.intervalIntegrable a b) (g.intervalIntegrable a b)
      map_smul' _ _ := intervalIntegral.integral_smul _ _ }
    |b - a| (fun f => f.norm_intervalIntegral_le a b)

lemma ii_apply (a b : ℝ) (f : Cad E) :
    ii a b f = ∫ t in a..b, f t := rfl

lemma norm_ii_le (a b : ℝ) : ‖ii (E := E) a b‖ ≤ |b - a| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun f => f.norm_intervalIntegral_le a b

end Normed

/-- In a sup norm Cauchy sequence, values and left and infinite limits converge.
Passing limits to the uniform limit gives the càdlàg condition. -/
instance [CompleteSpace E] : CompleteSpace (Cad E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have lim {l : Filter ℝ} [NeBot l] {a : ℕ → E} (ha : ∀ n, Tendsto (u n) l (𝓝 (a n))) :
      ∃ z, Tendsto a atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε =>
      (hu ε hε).imp fun _ h n hn m hm =>
        (le_of_tendsto' ((ha n).dist (ha m)) (dist_apply_le _ _)).trans_lt (h n hn m hm))
  choose f hf using fun t => lim (fun n => (u n).right t)
  have h : TendstoUniformly (fun n => ⇑(u n)) f atTop := by
    refine tendstoUniformlyOn_univ.mp
      (UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto ?_ fun t _ => hf t)
    exact Metric.uniformCauchySeqOn_iff.mpr fun ε hε =>
      (hu ε hε).imp fun _ h n hn m hm t _ => (dist_apply_le _ _ _).trans_lt (h n hn m hm)
  have pull {l : Filter ℝ} [NeBot l] (hl : ∀ n, ∃ a, Tendsto (u n) l (𝓝 a)) :
      ∃ a, Tendsto f l (𝓝 a) := by
    choose a ha using hl
    obtain ⟨_, ht⟩ := lim ha
    exact ⟨_, h.tendsto_of_eventually_tendsto (Eventually.of_forall ha) ht⟩
  have hf' : IsCad f :=
    ⟨fun t => h.tendsto_of_eventually_tendsto
      (Eventually.of_forall fun n => (u n).right t) (hf t),
     fun _ => pull (fun n => (u n).left _),
     pull (fun n => (u n).isCad.top), pull (fun n => (u n).isCad.bot)⟩
  refine ⟨mk f hf', Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le fun t => ?_) hδε
  simpa [dist_eq_norm] using (hn t).le

end Cad

/-! ## Cutting and retiming -/

namespace IsCad
variable {E : Type*} [TopologicalSpace E] {f : ℝ → E}

theorem orderIso (hf : IsCad f) (g : ℝ ≃o ℝ) : IsCad (f ∘ g) where
  right _ := (hf.right _).comp (g.continuous.continuousWithinAt.tendsto_nhdsWithin
    fun _ h => g.monotone h)
  left _ := (hf.left _).imp fun _ h => h.comp
    (g.continuous.continuousWithinAt.tendsto_nhdsWithin fun _ h => g.strictMono h)
  top := hf.top.imp fun _ h => h.comp g.tendsto_atTop
  bot := hf.bot.imp fun _ h => h.comp g.tendsto_atBot

theorem retime (hf : IsCad f) (a r : ℝ) :
    IsCad fun t => f (a + max r 0 * t) := by
  rcases lt_or_ge 0 r with h | h
  · rw [max_eq_left h.le]
    exact hf.orderIso ((OrderIso.mulLeft₀ r h).trans (OrderIso.addLeft a))
  · simpa only [max_eq_right h, zero_mul, add_zero] using const (f a)

end IsCad

namespace Cad
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reparameterize by t ↦ a + max r 0 * t. -/
def retime (a r : ℝ) : Cad E →L[ℝ] Cad E :=
  LinearMap.mkContinuous
    { toFun f := mk _ (f.isCad.retime a r)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun f => by rw [one_mul]; exact norm_le (fun t => f.norm_apply_le (a + max r 0 * t)))

@[simp] lemma retime_apply (a r : ℝ) (f : Cad E) (t : ℝ) :
    retime a r f t = f (a + max r 0 * t) := rfl

lemma norm_retime (a r : ℝ) : ‖retime (E := E) a r‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Keep the history before a; at and after a, output zero. -/
def before (a : ℝ) : Cad E →L[ℝ] Cad E :=
  LinearMap.mkContinuous
    { toFun f := mk _ (f.isCad.splice (.const 0) a)
      map_add' _ _ := ext fun t => by by_cases ht : t < a <;> simp [ht]
      map_smul' _ _ := ext fun t => by by_cases ht : t < a <;> simp [ht] }
    1 fun f => by
      rw [one_mul]
      refine norm_le fun t => ?_
      change ‖if t < a then f t else 0‖ ≤ _
      split
      · exact f.norm_apply_le _
      · simp

@[simp] lemma before_apply (a : ℝ) (f : Cad E) (t : ℝ) :
    before a f t = if t < a then f t else 0 := rfl

lemma norm_before (a : ℝ) : ‖before (E := E) a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Complement of `before`: keep from a (inclusive). -/
def fromTime (a : ℝ) : Cad E →L[ℝ] Cad E :=
  ContinuousLinearMap.id _ _ - before a

@[simp] lemma fromTime_apply (a : ℝ) (f : Cad E) (t : ℝ) :
    fromTime a f t = if a ≤ t then f t else 0 := by
  simp [fromTime, ← not_lt, sub_ite]

lemma norm_fromTime (a : ℝ) : ‖fromTime (E := E) a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]
    refine norm_le fun t => ?_
    rw [fromTime_apply]
    split
    · exact f.norm_apply_le _
    · simp

/-- Keep on [a,b), output zero outside. -/
def segment (a b : ℝ) : Cad E →L[ℝ] Cad E :=
  fromTime a ∘L before b

@[simp] lemma segment_apply (a b : ℝ) (f : Cad E) (t : ℝ) :
    segment a b f t = if t ∈ Ico a b then f t else 0 := by
  simp [segment, mem_Ico, ite_and]

lemma norm_segment (a b : ℝ) : ‖segment (E := E) a b‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (ProductBound.le_one (norm_fromTime a) (norm_nonneg _) (norm_before b))

end Cad

end ValuationHistory

end

end OAI.Analysis.AsymptoticField
