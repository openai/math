module

public import OAI.Analysis.Langlands.WeakMean

/-!
# Weak means at variable parameters
-/

public section

namespace OAI.Analysis.Langlands.WeakMean

open Filter MeasureTheory Topology

variable {Ω I : Type*} [MeasurableSpace Ω] {U : Ultrafilter I}
  {μ : Measure Ω} {b : I → Bill μ}

lemma Weak.replace_target {F : I → Ω → ℝ} {f g} (h : Weak U b F f)
    (p : f =ᵐ[μ] g) : Weak U b F g where
  integrable ht := (h.integrable ht).congr (p.mul (by rfl))
  tendsto {t} ht := by
    rw [integral_congr_ae (show g * t =ᵐ[μ] f * t from p.symm.mul (by rfl))]
    exact h.tendsto ht

variable [SigmaFinite μ]

lemma Weak.abs_le_test {F : I → Ω → ℝ} {f g} (h : Weak U b F f)
    (mg : AEMeasurable g μ) {C} (bg : ∀ᵐ ω ∂μ, |g ω| ≤ C)
    (le : ∀ᶠ i in (U : Filter I), ∀ᵐ ω ∂μ, |F i ω| ≤ g ω) :
    ∀ᵐ ω ∂μ, |f ω| ≤ g ω := by
  have w : Weak U b (fun _ => g) g :=
    weak_const (fun _ ht => ht.bdd_mul mg.aestronglyMeasurable bg)
  have bd : Bdd U μ F :=
    ⟨C,le.mono fun i hi => by
      filter_upwards [hi,bg] with ω h1 h2
      exact h1.trans ((le_abs_self _).trans h2)⟩
  have gd : Bdd U μ (fun _ => g) := ⟨C,.of_forall fun _ => bg⟩
  have h1 := w.neg.mono h (bd.sub gd.neg)
    (le.mono fun i hi => hi.mono fun ω j => (_root_.abs_le.mp j).1)
  have h2 := h.mono w (gd.sub bd)
    (le.mono fun i hi => hi.mono fun ω j => (_root_.abs_le.mp j).2)
  filter_upwards [h1,h2] with ω h1 h2
  exact _root_.abs_le.mpr ⟨h1,h2⟩

open TopologicalSpace

theorem weak_eval_compact {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K]
    {F : K → I → Ω → ℝ} {f : K → Ω → ℝ} (h : ∀ x, Weak U b (F x) (f x))
    {s : Ω → K} (ms : AEMeasurable s μ)
    (bd : Bdd U μ (fun i ω => F (s ω) i ω))
    {A : ℝ} (lip : ∀ᶠ i in (U : Filter I), ∀ᵐ ω ∂μ, ∀ x y,
      |F x i ω - F y i ω| ≤ A * dist x y)
    (cont : ∀ᵐ ω ∂μ, Continuous (fun x => f x ω)) :
    Weak U b (fun i ω => F (s ω) i ω) (fun ω => f (s ω) ω) := by
  let v := weakMean U b (fun i ω => F (s ω) i ω)
  have w : Weak U b _ v := weak b bd
  apply w.replace_target
  have cmp (x) : ∀ᵐ ω ∂μ, |v ω - f x ω| ≤ A * dist (s ω) x := by
    have c : Continuous (fun y => A * dist y x) := by fun_prop
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact (w.sub (h x)).abs_le_test (c.measurable.comp_aemeasurable ms)
      (C := C) (.of_forall fun ω => hC _ (Set.mem_univ _))
      (lip.mono fun i hi => hi.mono fun ω hω => hω _ _)
  filter_upwards [cont,ae_all_iff.mpr (fun n => cmp (denseSeq K n))] with ω c hc
  have a (x) : |v ω - f x ω| ≤ A * dist (s ω) x :=
    (denseRange_denseSeq K).induction_on x
      (isClosed_le (continuous_const.sub c).abs (by fun_prop)) hc
  simpa only [dist_self,mul_zero,abs_nonpos_iff,sub_eq_zero] using a (s ω)

end OAI.Analysis.Langlands.WeakMean
