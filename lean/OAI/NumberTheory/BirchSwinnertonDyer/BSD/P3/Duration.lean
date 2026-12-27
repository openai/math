module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter
open scoped ENNReal

namespace BSD.P3
open P2

/-- Durations at the distinguished prime. -/
abbrev Duration (p : Nat.Primes) : Type :=
  Lp ℝ ∞ (volume : Measure (Phase p))

namespace Duration

variable {p : Nat.Primes} {f g : Duration p} {a : ℝ} {s t : Set (Phase p)}

theorem le_iff : f ≤ g ↔ ∀ᵐ q, f q ≤ g q :=
  (Lp.coeFn_le _ _).symm

theorem nonneg_iff : 0 ≤ f ↔ ∀ᵐ q, 0 ≤ f q :=
  (Lp.coeFn_nonneg _).symm

@[simp] theorem zero_apply (q : Phase p) : (0 : Duration p) q = 0 :=
  AEEqFun.coeFn_const_eq _ _ _

@[fun_prop] theorem measurable (f : Duration p) : Measurable f :=
  (Lp.stronglyMeasurable f).measurable

theorem integrable (f : Duration p) : Integrable f :=
  (Lp.memLp f).integrable le_top

instance : Mass (Duration p) ℝ where
  mass := {
    toFun := fun f => ∫ q, f q
    map_zero' := by simp
    map_add' := fun f g => (integral_congr_ae (Lp.coeFn_add f g)).trans
      (integral_add f.integrable g.integrable)
    monotone' := fun f g h => integral_mono_ae f.integrable g.integrable (le_iff.mp h) }

theorem mass_eq (f : Duration p) : mass f = ∫ q, f q := by rfl

@[simp] theorem mass_smul (b : ℝ) (f : Duration p) :
    mass (b • f) = b * mass f :=
  (integral_congr_ae (Lp.coeFn_smul b f)).trans (integral_smul b _)

theorem mass_eq_zero (hf : 0 ≤ f) : mass f = 0 ↔ f = 0 := by
  refine ⟨?_, by rintro rfl; simp⟩
  intro h
  refine Lp.ext ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  exact (integral_eq_zero_iff_of_nonneg_ae (nonneg_iff.mp hf) f.integrable).mp h

theorem strictMono_mass : StrictMono (mass (P := Duration p)) := by
  intro f g h
  refine lt_of_le_of_ne (map_rel mass h.le) ?_
  intro e
  have hz : g - f = 0 := (mass_eq_zero (sub_nonneg.mpr h.le)).mp
      (by rw [map_sub, e, sub_self])
  exact h.ne' (sub_eq_zero.mp hz)

instance : IsOrderedModule ℝ (Duration p) := .of_smul_nonneg <| by
  intro a ha f hf
  rw [nonneg_iff] at hf ⊢
  filter_upwards [hf, Lp.coeFn_smul a f] with q h e
  rw [e]; exact mul_nonneg ha h

/-- Constant duration (= uniform pin). -/
def const (p : Nat.Primes) : ℝ →+o Duration p where
  toAddMonoidHom := Lp.const ∞ volume
  monotone' := by
    intro a b h
    change Lp.const ∞ volume a ≤ Lp.const ∞ volume b
    rw [le_iff]
    filter_upwards [Lp.coeFn_const ∞ (volume : Measure (Phase p)) a,
      Lp.coeFn_const ∞ (volume : Measure (Phase p)) b] with q e e'
    rw [e, e']; exact h

@[simp] theorem const_apply (a : ℝ) (q : Phase p) : const p a q = a :=
  AEEqFun.coeFn_const_eq _ _ _

@[simp] theorem mass_const (a : ℝ) : mass (const p a) = a := by
  simp [mass_eq]

@[simp] theorem norm_const (a : ℝ) : ‖const p a‖ = |a| := by
  simpa using! Lp.norm_const ∞ (volume : Measure (Phase p)) a ENNReal.top_ne_zero

@[simp] theorem const_le_const {b : ℝ} : const p a ≤ const p b ↔ a ≤ b :=
  ⟨fun h => by simpa using map_rel mass h, fun h => map_rel (const p) h⟩

theorem abs_le_const_norm (f : Duration p) : |f| ≤ const p ‖f‖ := by
  have ae : ∀ᵐ q, ‖f q‖ₑ ≤ eLpNorm f ∞ volume := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact ae_le_eLpNormEssSup
  rw [le_iff]
  filter_upwards [Lp.coeFn_abs f, ae] with q e h
  rw [e, const_apply, Lp.norm_def]
  simpa using ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) h

theorem norm_le_iff : ‖f‖ ≤ a ↔ |f| ≤ const p a := by
  refine ⟨fun h => (abs_le_const_norm _).trans (const_le_const.mpr h), fun h => ?_⟩
  have ha : 0 ≤ a := (const_le_const (p := p)).mp (by rw [map_zero]; exact (abs_nonneg _).trans h)
  simpa [abs_of_nonneg ha] using norm_le_norm_of_abs_le_abs (h.trans (le_abs_self _))

theorem abs_mass_le_norm (f : Duration p) : |mass f| ≤ ‖f‖ := by
  have h := abs_le_const_norm f
  have hp := (le_abs_self _).trans h
  have hn := (neg_le_abs _).trans h
  rw [abs_le]
  exact ⟨neg_le.mp (by simpa using map_rel mass hn), by simpa using map_rel mass hp⟩

instance : Apart (Duration p) where
  apart f g := ∀ᵐ q, f q = 0 ∨ g q = 0
  symm _ _ h := h.mono fun _ e => e.symm
  zero_left f := by simp

theorem apart_iff : apart f g ↔ ∀ᵐ q, f q = 0 ∨ g q = 0 := by rfl

theorem apart_iff_abs : apart f g ↔ |f| ⊓ |g| = 0 := by
  have ae : ∀ᵐ q, ((|f| ⊓ |g|) q = 0 ↔ f q = 0 ∨ g q = 0) := by
    filter_upwards [Lp.coeFn_inf |f| |g|, Lp.coeFn_abs f, Lp.coeFn_abs g] with q e e₁ e₂
    change _ = |f| q ⊓ |g| q at e
    rw [e, e₁, e₂, le_antisymm_iff]
    simp [abs_nonneg]
  refine ⟨fun h => Lp.ext ?_, fun h => ?_⟩
  · filter_upwards [apart_iff.mp h, ae] with q hq e
    rw [zero_apply]; exact e.mpr hq
  · exact apart_iff.mpr (ae.mono fun q e => e.mp (by rw [h, zero_apply]))

@[expose]
def Supported (f : Duration p) (s : Set (Phase p)) : Prop :=
  ∀ᵐ q, q ∉ s → f q = 0

theorem supported_empty : f.Supported ∅ ↔ f = 0 :=
  ⟨fun h => Lp.ext <| h.mono fun q e => by rw [zero_apply]; exact e (Set.notMem_empty q),
    by rintro rfl; simp [Supported]⟩

theorem Supported.weaken (h : f.Supported s) (hst : s ⊆ t) : f.Supported t :=
  h.mono fun _ e hx => e (mt (fun hx' => hst hx') hx)

theorem Supported.apart (hf : f.Supported s) (hg : g.Supported t) (hst : Disjoint s t) :
    apart f g := by
  rw [apart_iff]
  filter_upwards [hf, hg] with q e₁ e₂
  by_cases h : q ∈ s
  · exact Or.inr (e₂ (Set.disjoint_left.mp hst h))
  · exact Or.inl (e₁ h)

section Cut

private def cutOf (hs : MeasurableSet s) (f : Duration p) : Duration p :=
  ((Lp.memLp f).indicator hs).toLp _

private theorem cutOf_ae (hs : MeasurableSet s) (f : Duration p) :
    cutOf hs f =ᵐ[volume] s.indicator f :=
  MemLp.coeFn_toLp _

private def cutHom (hs : MeasurableSet s) : Duration p →+o Duration p where
  toFun := cutOf hs
  map_zero' := Lp.ext (by
    filter_upwards [cutOf_ae hs 0] with q e
    by_cases h : q ∈ s <;> simp [e, h])
  map_add' f g := Lp.ext (by
    filter_upwards [cutOf_ae hs (f + g), Lp.coeFn_add f g, cutOf_ae hs f,
      cutOf_ae hs g, Lp.coeFn_add (cutOf hs f) (cutOf hs g)] with q e e₁ e₂ e₃ e₄
    rw [e, e₄, Pi.add_apply, e₂, e₃]
    by_cases h : q ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h]; exact e₁
    · simp [h])
  monotone' := by
    intro f g h
    change cutOf hs f ≤ cutOf hs g
    rw [le_iff]
    filter_upwards [cutOf_ae hs f, cutOf_ae hs g, le_iff.mp h] with q e e' h
    rw [e, e']; exact Set.indicator_le_indicator h

open Classical in
/-- Restrict a duration to an event. Zero by convention for non-measurable sets. -/
def cut (s : Set (Phase p)) : Duration p →+o Duration p :=
  if hs : MeasurableSet s then cutHom hs else 0

theorem cut_ae (hs : MeasurableSet s) (f : Duration p) :
    cut s f =ᵐ[volume] s.indicator f := by
  rw [cut, _root_.dite_eq_left hs]
  exact cutOf_ae hs f

theorem cut_nonmeas (hs : ¬ MeasurableSet s) (f : Duration p) : cut s f = 0 := by
  rw [cut, _root_.dite_eq_right hs]; rfl

@[simp] theorem cut_univ (f : Duration p) : cut Set.univ f = f := by
  exact Lp.ext (by simpa using cut_ae .univ f)

@[simp] theorem cut_empty (f : Duration p) : cut ∅ f = 0 :=
  Lp.ext (by
    filter_upwards [cut_ae .empty f] with q e
    rw [e, zero_apply, Set.indicator_of_notMem (Set.notMem_empty q)])

theorem cut_le {s : Set (Phase p)} (hf : 0 ≤ f) : cut s f ≤ f := by
  by_cases hs : MeasurableSet s
  · rw [le_iff]
    filter_upwards [cut_ae hs f, nonneg_iff.mp hf] with q e h
    rw [e]
    by_cases hq : q ∈ s
    · exact (Set.indicator_of_mem hq _).le
    · rwa [Set.indicator_of_notMem hq]
  · rwa [cut_nonmeas hs]

theorem supported_cut (s : Set (Phase p)) (f : Duration p) : (cut s f).Supported s := by
  by_cases hs : MeasurableSet s
  · exact (cut_ae hs f).mono fun _ e hx => e.trans (Set.indicator_of_notMem hx _)
  · rw [cut_nonmeas hs]; simp [Supported]

theorem supported_iff (hs : MeasurableSet s) : f.Supported s ↔ cut s f = f := by
  refine ⟨fun hf => Lp.ext ?_, fun h => h ▸ supported_cut s f⟩
  filter_upwards [hf, cut_ae hs f] with q hz e
  rw [e]
  by_cases h : q ∈ s
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h, hz h]

theorem cut_union (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t)
    (f : Duration p) : cut (s ∪ t) f = cut s f + cut t f := by
  apply Lp.ext
  filter_upwards [cut_ae (hs.union ht) f, cut_ae hs f, cut_ae ht f, Lp.coeFn_add (cut s f) (cut t f)]
    with q e es et ea
  rw [e, ea, Pi.add_apply, es, et, Set.indicator_union_of_disjoint hst]

theorem cut_add_cut_compl (hs : MeasurableSet s) (f : Duration p) :
    cut s f + cut sᶜ f = f := by
  simpa using (cut_union hs hs.compl disjoint_compl_right f).symm

theorem cut_inter (hs : MeasurableSet s) (ht : MeasurableSet t) (f : Duration p) :
    cut (s ∩ t) f = cut s (cut t f) := by
  apply Lp.ext
  filter_upwards [cut_ae (hs.inter ht) f, cut_ae hs (cut t f), cut_ae ht f] with q e e₁ e₂
  rw [e, e₁, ← Set.indicator_indicator]
  by_cases h : q ∈ s <;> simp [h, e₂]

/-- Indicator multiple. -/
@[expose] def indicator (s : Set (Phase p)) : ℝ →+o Duration p :=
  (cut s).comp (const p)

theorem indicator_eq (s : Set (Phase p)) (a : ℝ) :
    indicator s a = cut s (const p a) := rfl

theorem indicator_ae (hs : MeasurableSet s) (a : ℝ) :
    indicator s a =ᵐ[volume] s.indicator (fun _ => a) := by
  rw [indicator_eq]
  filter_upwards [cut_ae hs (const p a)] with q e
  by_cases h : q ∈ s <;> simp [e, h]

theorem mass_indicator (hs : MeasurableSet s) (a : ℝ) :
    mass (indicator s a) = volume.real s * a :=
  (integral_congr_ae (indicator_ae hs _)).trans (integral_indicator_const _ hs)

theorem supported_indicator (s : Set (Phase p)) (a : ℝ) :
    (indicator s a).Supported s := supported_cut s _

end Cut

end Duration
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
