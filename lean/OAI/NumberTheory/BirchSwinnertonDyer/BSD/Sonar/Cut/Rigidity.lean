module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Zero derivative implies constant a.e. on the positive ray
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open MeasureTheory Filter Set
open scoped ContDiff

private theorem frame_box {s : Set ℝ} (h : IsCompact s) (p : s ⊆ Ioi 0) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ s ⊆ Ioo a b := by
  obtain e | ne := s.eq_empty_or_nonempty
  · exact ⟨1,1,by simp [e]⟩
  obtain ⟨x,hx⟩ := h.exists_isLeast ne
  obtain ⟨y,hy⟩ := h.bddAbove
  have pos : 0 < x := p hx.1
  refine ⟨x/2,y+1,by linarith, by linarith [hy hx.1], ?_⟩
  exact fun _ hm => ⟨(half_lt_self pos).trans_le (hx.2 hm), (hy hm).trans_lt (by linarith)⟩

lemma integral_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (s : Function.support f ⊆ Ioo a b) :
    (∫ x in a..b, f x) = ∫ x, f x := by
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
  by_contra hne
  exact hx (Ioo_subset_Ioc_self (s hne))

lemma supp_times {a b : ℝ} {f : ℝ → ℝ} (s : Function.support f ⊆ Ioo a b) (F : ℝ → ℝ) :
    Function.support (fun x => f x * F x) ⊆ Ioo a b :=
  fun _ h => s (left_ne_zero_of_mul h)

private lemma primitive {a b : ℝ}
    {σ : ℝ → ℝ} (hs : ContDiff ℝ ∞ σ) (s : Function.support σ ⊆ Ioo a b)
    (hz : (∫ x in a..b, σ x) = 0) :
    ∃ φ, ContDiff ℝ ∞ φ ∧ Function.support φ ⊆ Ioo a b ∧ deriv φ = σ := by
  let φ y := ∫ x in a..y, σ x
  have d y : HasDerivAt φ (σ y) y := (hs.continuous.integral_hasStrictDerivAt a y).hasDerivAt
  have e : deriv φ = σ := funext fun y => (d y).deriv
  refine ⟨φ, contDiff_infty_iff_deriv.mpr
    ⟨fun y => (d y).differentiableAt, by rwa [e]⟩, ?_, e⟩
  intro y hy
  change (∫ x in a..y, σ x) ≠ 0 at hy
  constructor
  · by_contra! le
    apply hy
    have z : ∀ x ∈ uIcc a y, σ x = (fun _ => 0) x := by
      rw [uIcc_of_ge le]; intro x hx; by_contra h; exact (s h).1.not_ge hx.2
    rw [intervalIntegral.integral_congr z]
    simp
  · by_contra! le
    apply hy
    have z : ∀ x ∈ uIcc b y, σ x = (fun _ => 0) x := by
      rw [uIcc_of_le le]; intro x hx; by_contra h; exact (s h).2.not_ge hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hs.continuous.intervalIntegrable a b) (hs.continuous.intervalIntegrable ..),
      hz, intervalIntegral.integral_congr z]
    simp

lemma rigid {F : ℝ → ℝ}
    (i : ∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable F volume a b)
    (z : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      Function.support φ ⊆ Ioo a b → (∫ x in a..b, F x * deriv φ x) = 0) :
    ∃ C : ℝ, ∀ᵐ x ∂volume, 0 < x → F x = C := by
  obtain ⟨ψ,sψ,cψ,dψ,rψ,xψ⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  let p := ∫ x, ψ x
  have hp : 0 < p := by
    refine integral_pos_of_integrable_nonneg_nonzero dψ.continuous
      (dψ.continuous.integrable_of_hasCompactSupport cψ)
      (fun x => (rψ ⟨x,rfl⟩).1) (x := 1) ?_
    rw [xψ]
    exact one_ne_zero
  let C := (∫ x, ψ x * F x) / p
  have loc : LocallyIntegrableOn (fun x => F x - C) (Ioi 0) := by
    rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
    intro s spos sc
    obtain ⟨a,b,ha,hab,e⟩ := frame_box sc spos
    exact ((i a b ha hab).sub intervalIntegrable_const).1.mono_set
      (e.trans Ioo_subset_Ioc_self)
  refine ⟨C,(isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc ?_).mono
    (fun x hx p => sub_eq_zero.mp (hx p))⟩
  intro g dg cg sg
  obtain ⟨a,b,ha,hab,e⟩ := frame_box (IsCompact.union cψ cg) (union_subset sψ sg)
  have ps : Function.support ψ ⊆ Ioo a b := (subset_tsupport _).trans
    (subset_union_left.trans e)
  have gs : Function.support g ⊆ Ioo a b := (subset_tsupport _).trans
    (subset_union_right.trans e)
  let q := ∫ x in a..b, g x
  have gi := dg.continuous.intervalIntegrable (μ := volume) a b
  have pi := dψ.continuous.intervalIntegrable (μ := volume) a b
  obtain ⟨φ,dφ,sφ,eφ⟩ := primitive (σ := fun x => g x - (q/p)*ψ x)
    (by fun_prop) (a := a) (b := b) (by
      intro x hx
      by_contra h
      have gx : g x = 0 := by by_contra; exact h (gs (by assumption))
      have px : ψ x = 0 := by by_contra; exact h (ps (by assumption))
      exact hx (by simp [gx,px])) (by
      rw [intervalIntegral.integral_sub gi (pi.const_mul _),
        intervalIntegral.integral_const_mul, integral_frame hab ps]
      exact sub_eq_zero.mpr (div_mul_cancel₀ q hp.ne').symm)
  have z' := z a b ha hab φ dφ sφ
  rw [eφ] at z'
  have eq x : F x * (g x - q/p * ψ x) =
      g x * F x - q/p * (ψ x * F x) := by ring
  simp_rw [eq] at z'
  have ii := i a b ha hab
  have ji := ii.continuousOn_mul dg.continuous.continuousOn
  have ki := ii.continuousOn_mul dψ.continuous.continuousOn
  rw [intervalIntegral.integral_sub ji (ki.const_mul _),
    intervalIntegral.integral_const_mul,
    integral_frame hab (supp_times ps F)] at z'
  simp only [smul_eq_mul]
  rw [← integral_frame hab (supp_times gs (fun x => F x - C))]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub ji (gi.mul_const C),
    intervalIntegral.integral_mul_const, sub_eq_zero.mp z']
  change q / p * _ - q * _ = 0
  unfold C; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
