module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Plateau
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-!
# Shutters and fringes for approximating windows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open Real (exp)

/-- Closed support. -/
def footprint (w : Win) := tsupport w.f

variable {S U : Set ℝ} {w v : Win}

theorem compact_footprint (w) : IsCompact (footprint w) := w.compact

theorem foot {x} (h : 0 < w x) : x ∈ footprint w := subset_closure h.ne'

theorem footprint_sub (h : IsClosed S) (f : ∀ x, 0 < w x → x ∈ S) :
    footprint w ⊆ S :=
  closure_minimal (fun x y => f x ((w.nonneg x).lt_of_ne (Ne.symm y))) h

theorem footprint_mono (h : w ≤ v) : footprint w ⊆ footprint v :=
  footprint_sub (compact_footprint _).isClosed (fun x y => foot (y.trans_le (h x)))

theorem shutter (c : IsCompact S) (o : IsOpen U) (h : S ⊆ U) :
    ∃ w : Win, (∀ x, w x ≤ 1) ∧ (∀ x ∈ S, w x = 1) ∧ footprint w ⊆ U := by
  apply c.induction_on (p := fun s => ∃ w : Win, (∀ x, w x ≤ 1) ∧ (∀ x ∈ s, w x = 1) ∧ footprint w ⊆ U)
  case he =>
    refine ⟨0,fun _ => zero_le_one,fun _ e => e.elim,?_⟩
    exact (footprint_sub isClosed_empty (fun _ y => (lt_irrefl _ y).elim)).trans (empty_subset _)
  case hmono =>
    intro s t l hy
    obtain ⟨w,w₁,w₂,w₃⟩ := hy
    exact ⟨w,w₁,fun _ x => w₂ _ (l x),w₃⟩
  case hunion =>
    intro s t a b
    obtain ⟨w,w₁,w₂,w₃⟩ := a
    obtain ⟨v,v₁,v₂,v₃⟩ := b
    refine ⟨w + v.times (fun x => 1 - w x) (fun x => sub_nonneg.mpr (w₁ x))
      (contDiff_const.sub w.smooth), ?_, ?_, ?_⟩
    · intro x
      simp only [Win.add_apply,Win.times_apply]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (w₁ x)) (sub_nonneg.mpr (v₁ x))]
    · simp only [Win.add_apply,Win.times_apply]
      rintro x (e|e)
      · simp [w₂ x e]
      · simp [v₂ x e]
    · apply subset_trans _ (union_subset w₃ v₃)
      refine footprint_sub ((compact_footprint _).isClosed.union (compact_footprint _).isClosed) ?_
      intro x y
      rcases (w.nonneg x).eq_or_lt with e|e
      · exact Or.inr (foot (by simpa [← e] using y))
      exact Or.inl (foot e)
  intro x e
  obtain ⟨r,r₀,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (h e))
  rw [Real.closedBall_eq_Icc] at hr
  exact ⟨Icc (x-r/2) (x+r/2),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    Win.plateau (x-r/2) (x+r/2) 1 (half_pos r₀), Win.plateau_le _ zero_le_one,
    fun _ hx => Win.plateau_eq _ zero_le_one hx.1 hx.2,
    subset_trans (footprint_sub isClosed_Icc fun _ p => by
      obtain ⟨_,_⟩ := Win.plateau_pos p
      constructor <;> linarith) hr⟩

theorem chop (c : IsCompact S) (o : IsOpen U) (h : S ⊆ U) (w : Win) :
    ∃ l r : Win, l + r = w ∧ footprint l ⊆ U ∧ footprint r ⊆ Sᶜ := by
  obtain ⟨f,-,e,f₁⟩ := shutter c o h
  obtain ⟨g,g₁,g₂,g₃⟩ := shutter (compact_footprint f) o f₁
  refine ⟨w.times _ g.nonneg g.smooth,
    w.times (fun x => 1 - g x) (fun x => sub_nonneg.mpr (g₁ x)) (contDiff_const.sub g.smooth),
    ?_, subset_trans ?_ g₃, ?_⟩
  · ext x
    simp only [Win.add_apply,Win.times_apply]
    ring
  · exact footprint_sub (compact_footprint _).isClosed fun _ p =>
      foot (pos_of_mul_pos_right p (w.nonneg _))
  · apply subset_trans (footprint_sub (isClosed_le f.smooth.continuous continuous_const
      (g := fun _ => 0)) ?_)
    · exact fun x (y : f x ≤ 0) z => (not_le_of_gt (e x z ▸ zero_lt_one)) y
    intro x p
    change f x ≤ _
    by_contra! q
    simp [g₂ x (foot q)] at p

def slide (b : ℝ) (w : Win) : Win :=
  ⟨fun x => w (x-b), fun _ => w.nonneg _,
   w.smooth.comp (contDiff_id.sub contDiff_const),
   w.compact.comp_homeomorph (Homeomorph.subRight b)⟩

@[simp] theorem slide_apply (b w x) : slide b w x = w (x-b) := rfl

@[simp] theorem mass_slide (b w) : (slide b w).mass = w.mass := by
  simpa only [Win.mass,slide_apply,sub_eq_add_neg] using
    integral_add_right_eq_self (μ := volume) w.f (-b)

namespace Fringe

def τ (n : ℕ) : ℝ := n + 1
def mist (n) := exp (-τ n)

theorem τ_pos (n) : 0 < τ n := by unfold τ; positivity

theorem mist_pos (n) : 0 < mist n := Real.exp_pos _

theorem mist_lt (n) : mist n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (τ_pos n))

theorem τ_limit : Tendsto τ atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

theorem mist_limit : Tendsto mist atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp τ_limit

inductive Side where
| inward
| outward

open Side

/-- Full on [a,b] for outward; footprint in (a,b) for inward. -/
def rim (a b : ℝ) (n : ℕ) : Side → Win
  | outward => Win.plateau a b 1 (mist_pos n)
  | inward => Win.plateau (a + 2 * mist n) (b - 2 * mist n) 1 (mist_pos n)

variable {a b x : ℝ} {n : ℕ} {s : Side}

theorem rim_le : rim a b n s x ≤ 1 := by
  cases s <;> exact Win.plateau_le (mist_pos _) zero_le_one _

theorem rim_in : footprint (rim a b n inward) ⊆ Ioo a b := by
  apply subset_trans (footprint_sub (isClosed_Icc (a := a + mist n) (b := b - mist n)) ?_)
  · exact Icc_subset_Ioo (by linarith [mist_pos n]) (by linarith [mist_pos n])
  · intro x h
    rw [rim] at h
    obtain ⟨_,_⟩ := Win.plateau_pos h
    constructor <;> linarith

theorem rim_out (h : x ∈ Icc a b) : rim a b n outward x = 1 :=
  Win.plateau_eq (mist_pos _) zero_le_one h.1 h.2

theorem rim_pos (p : 0 < rim a b n s x) :
    a - mist n < x ∧ x < b + mist n := by
  cases s <;> rw [rim] at p
  · obtain ⟨_,_⟩ := Win.plateau_pos p
    constructor <;> linarith [mist_pos n]
  exact Win.plateau_pos p

theorem rim_conv (a b : ℝ) (s : Side) {f : ℝ → ℝ} (nn : ∀ x, 0 ≤ f x)
    (sm : ContDiff ℝ ∞ f) :
    Tendsto (fun n => ((rim a b n s).times f nn sm).mass) atTop (𝓝 (∫ x in Icc a b, f x)) := by
  rw [← integral_indicator measurableSet_Icc]
  apply tendsto_integral_of_dominated_convergence ((Icc (a-1) (b+1)).indicator f)
  · exact fun n => Win.integrable _ |>.aestronglyMeasurable
  · exact sm.continuous.continuousOn.integrableOn_compact isCompact_Icc
      |>.integrable_indicator measurableSet_Icc
  · refine fun n => Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (Win.nonneg ..), Win.times_apply]
    rcases ((rim a b n s).nonneg x).eq_or_lt with e|p
    · rw [← e,zero_mul]
      exact indicator_nonneg (fun x _ => nn x) _
    obtain ⟨_,_⟩ := rim_pos p
    rw [indicator_of_mem (show x ∈ Icc (a-1) (b+1) from by constructor <;> linarith [mist_lt n])]
    exact mul_le_of_le_one_left (nn _) rim_le
  · have ne (y : ℝ) : ∀ᵐ x ∂volume, x ≠ y := by simp [ae_iff]
    filter_upwards [ne a,ne b] with x ha hb
    apply tendsto_const_nhds.congr'
    filter_upwards [mist_limit.eventually (gt_mem_nhds (half_pos (abs_pos.mpr (sub_ne_zero.mpr ha)))),
      mist_limit.eventually (gt_mem_nhds (half_pos (abs_pos.mpr (sub_ne_zero.mpr hb))))] with n la lb
    rw [Win.times_apply]
    change mist n < _ at la lb
    by_cases e : x ∈ Icc a b
    · have : rim a b n s x = 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr e.1)] at la
        rw [abs_of_nonpos (sub_nonpos.mpr e.2)] at lb
        cases s
        · exact Win.plateau_eq (mist_pos _) zero_le_one (by linarith) (by linarith)
        exact rim_out e
      rw [this,indicator_of_mem e,one_mul]
    rw [indicator_of_notMem e]
    rcases ((rim a b n s).nonneg x).eq_or_lt with y|p
    · rw [← y, zero_mul]
    obtain ⟨_,_⟩ := rim_pos p
    exact (e (by constructor <;> grind [abs_eq_max_neg])).elim

end Fringe
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
