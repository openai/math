module
public import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fee and mean fee

For an ambient bundle and cuts in its generic fiber, "fee"
is a bound on total quotient degree, **not** normalized by rank,
with built-in requirement of rationality. For families indexed by
a real parameter, we ask for integrably bounded fee almost everywhere,
with mean bound. This also gives selection of a parameter value in any
desired subinterval.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Coh

open MeasureTheory Filter

/-- Rational with cost (quotient degree) bounded above. -/
structure Fee (W : Coh) (A : W.C.Ob) (X : W.G.Cut) (M : ℝ) : Prop where
  reg : W.Reg A X
  le : W.qdeg A X ≤ M

/-- Average cost estimate on interval (0,T]. -/
def MeanFee (W : Coh) (T : ℝ) (A : W.C.Ob) (X : ℝ → W.G.Cut) (M : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ t, 0 ≤ f t) ∧ IntegrableOn f (Set.Ioc 0 T) ∧
    (∫ t in Set.Ioc 0 T, f t) ≤ T * M ∧
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), W.Fee A (X t) (f t)

variable {W : Coh} {T : ℝ} {A : W.C.Ob} {X : ℝ → W.G.Cut} {M M' : ℝ}

lemma Fee.mono {Y} (h : W.Fee A Y M) (le : M ≤ M') : W.Fee A Y M' :=
  ⟨h.reg, h.le.trans le⟩

lemma MeanFee.mono (h : W.MeanFee T A X M) (hT : 0 ≤ T) (le : M ≤ M') :
    W.MeanFee T A X M' := by
  obtain ⟨f,n,i,e,a⟩ := h
  exact ⟨f,n,i,e.trans (mul_le_mul_of_nonneg_left le hT),a⟩

lemma MeanFee.ae_reg (h : W.MeanFee T A X M) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), W.Reg A (X t) := by
  obtain ⟨_,_,_,_,a⟩ := h
  exact a.mono fun _ h => h.reg

lemma MeanFee.select (h : W.MeanFee T A X M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), p t)
    (le : T * M ≤ (b - a) * M') :
    ∃ t ∈ Set.Ioo a b, p t ∧ W.Fee A (X t) M' := by
  by_contra bad
  obtain ⟨f,n,i,e,fee⟩ := h
  let s := Set.Ioo a b
  have hs : s ⊆ Set.Ioc 0 T := Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ha hb)
  have d := sub_pos.mpr hab
  have lt : ∀ᵐ t ∂(volume.restrict s), 0 < f t - M' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hs le_rfl) (hp.and fee)] with t ht h
    exact sub_pos.mpr (lt_of_not_ge fun hle => bad ⟨_,ht,h.1,h.2.mono hle⟩)
  have isub := i.mono_set hs
  have ic : IntegrableOn (fun _ => M') s := integrable_const _
  have nn : 0 ≤ᵐ[volume.restrict s] (fun t => f t - M') :=
    lt.mono fun _ h => h.le
  have z : (fun t => f t - M') =ᵐ[volume.restrict s] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae nn (isub.sub ic)).mp
    refine le_antisymm ?_ (integral_nonneg_of_ae nn)
    rw [integral_sub isub ic, setIntegral_const, Real.volume_real_Ioo, max_eq_left d.le,
      smul_eq_mul, sub_nonpos]
    exact (setIntegral_mono_set i (Eventually.of_forall n)
      (Eventually.of_forall hs)).trans (e.trans le)
  have : (ae (volume.restrict s)).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr d).ne'
  obtain ⟨t, ht, he⟩ := (lt.and z).exists
  exact ht.ne' he

lemma MeanFee.get (h : W.MeanFee T A X M) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hab : a < b)
    (le : T * M ≤ (b - a) * M') :
    ∃ t ∈ Set.Ioo a b, W.Fee A (X t) M' := by
  obtain ⟨t,ht,_,fee⟩ := h.select ha hb hab (p := fun _ => True) (by simp) le
  exact ⟨_,ht,fee⟩

end OAI.NumberTheory.BSD.RADCOM.Coh
