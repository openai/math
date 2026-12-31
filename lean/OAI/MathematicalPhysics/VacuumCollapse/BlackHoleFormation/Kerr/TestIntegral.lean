module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Test
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrLead

/-!
# One-sided integral bounds via probes

The key principle is `Test.vanish`. For example, suppose a spacetime bulk energy density
has integral bounded above by o(1). And suppose at bulk probes, to leading order at probe
scale `p.A ^ 2`, it's nonnegative. Then that leading coefficient is zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Filter
open scoped Topology

/-- One-sided error: nonnegative modulo o(s). -/
def Lower (x s : Hy ℝ) : Prop :=
  ∃ e : Hy ℝ, e ≺₀ s ∧ Ev (e ≤ x)

namespace Lower

variable {x y s t : Hy ℝ}

lemma of_little (h : x ≺₀ s) : Lower x s :=
  ⟨x,h,.of_forall le_rfl⟩

lemma of_nonneg (h : Ev (0 ≤ x)) : Lower x s :=
  ⟨0,.zero,h⟩

lemma add (h : Lower x s) (g : Lower y s) : Lower (x+y) s :=
  let ⟨e,he,hx⟩ := h; let ⟨f,hf,hy⟩ := g
  ⟨e+f,he.add hf,(hx.and hy).mono fun ⟨hx,hy⟩ => add_le_add hx hy⟩

lemma trans (h : Lower x s) (g : s ≲ t) : Lower x t :=
  let ⟨e,he,hx⟩ := h; ⟨e,he.trans_bound g,hx⟩

lemma mono (h : Lower x s) (g : Ev (x ≤ y)) : Lower y s :=
  let ⟨e,he,hx⟩ := h
  ⟨e,he,(hx.and g).mono fun ⟨a,b⟩ => a.trans b⟩

lemma congr (h : Lower x s) (g : Ev (x = y)) : Lower y s :=
  h.mono (g.mono fun e => e.le)

lemma congr_little (h : Lower x s) (g : x-y ≺₀ s) : Lower y s := by
  have : -(x-y) ≺₀ s := (neg_same _).1.trans_little g
  simpa only [← sub_eq_add_neg, sub_sub_cancel] using h.add (.of_little this)

lemma mul (h : Lower x s) (g : y ≲ t) (p : Ev (0 ≤ y)) : Lower (x*y) (s*t) :=
  let ⟨e,he,hx⟩ := h
  ⟨e*y,he.mul_bound g,(hx.and p).mono fun ⟨a,b⟩ => mul_le_mul_of_nonneg_right a b⟩

lemma antisymm (h : Lower x s) (g : Lower (-x) s) : x ≺₀ s := by
  obtain ⟨e,he,hx⟩ := h
  obtain ⟨f,hf,hx'⟩ := g
  intro ε p
  exact (((he p).and (hf p)).and (hx.and hx')).mono fun ⟨⟨a,b⟩,c,d⟩ =>
    abs_le.mpr ⟨(abs_le.mp a).1.trans c, neg_le_neg_iff.mp ((abs_le.mp b).1.trans d)⟩

lemma or_little (h : Lower x s) : Ev (0 < x) ∨ x ≺₀ s := by
  by_cases p : Ev (0 < x)
  · exact .inl p
  · exact .inr (h.antisymm (.of_nonneg ((ev_not.mpr p).mono fun n => neg_nonneg.mpr (not_lt.mp n))))

lemma sub_abs (h : Lower x s) : x - |x| ≺₀ s := by
  rcases h.or_little with p|h'
  · refine Bound.trans_little (Bound.of_ev_eq ?_) (Little.zero (y := s))
    exact p.mono fun p => sub_eq_zero.mpr (abs_of_pos p).symm
  · exact h'.sub ((abs_same _).1.trans_little h')

end Lower

lemma Lead.lower {x s : Hy ℝ} {y : ℝ} (h : Lead x s y) (p : 0 ≤ y) : Lower x s := by
  rcases p.eq_or_lt with rfl|lt
  · exact .of_little h.little_real
  · exact .of_nonneg ((h.ev_pos lt).mono fun l => l.le)

lemma Lead.lower_iff {x s : Hy ℝ} {y : ℝ} (h : Lead x s y) : Lower x s ↔ 0 ≤ y :=
  ⟨fun g => g.or_little.elim (fun p => h.nonneg (p.mono fun l => l.le))
      (fun q => (h.eq_zero_real q).ge), h.lower⟩

namespace Test
open SmoothBranching

open MeasureTheory

variable {z : Zone} (μ : Test z) (f : Jet z ℝ) {s : Hy ℝ}

private lemma total_sub_abs (h : ∀ᶠ p in μ.probes, Lower (f p.x) (s * p.A^2)) :
    μ.total f - (∫ x, ‖f.out x‖ ∂μ.m) ≺₀ s := by
  have g : GBound Little (Gauge.L1 μ.m) (fun x => f.out x - ‖f.out x‖) s :=
    (μ.l1_iff (fun x => f x - ‖f x‖)).mpr <|
      h.mono fun _ hp => (abs_same _).1.trans_little hp.sub_abs
  refine Bound.trans_little (Bound.of_ev_eq (.of_forall ?_)) g.lintegral_real
  intro i
  exact (integral_sub (μ.integrable f) (μ.integrable f).norm).symm

lemma total_lower (h : ∀ᶠ p in μ.probes, Lower (f p.x) (s * p.A^2)) :
    Lower (μ.total f) s :=
  ⟨_, μ.total_sub_abs f h,
    .of_forall (sub_le_self _ (integral_nonneg fun _ => norm_nonneg _))⟩

lemma vanish (h : ∀ᶠ p in μ.probes, Lower (f p.x) (s * p.A^2))
    (ht : Lower (-μ.total f) s) :
    ∀ᶠ p in μ.probes, f p.x ≺₀ s * p.A^2 := by
  have g : GBound Little (Gauge.L1 μ.m) f.out s := by
    apply GBound.lof_integral (.of_forall (μ.integrable f).norm)
    simpa only [sub_sub_cancel] using
      ((μ.total_lower f h).antisymm ht).sub (μ.total_sub_abs f h)
  exact ((μ.l1_iff f.run).mp g).mono fun _ hp => (abs_same _).2.trans_little hp

lemma total_lower_one (h : ∀ᶠ p in μ.probes, Lower (f p.x) (p.A^2)) :
    Lower (μ.total f) 1 :=
  μ.total_lower f (by simpa only [one_mul])

lemma vanish_one (h : ∀ᶠ p in μ.probes, Lower (f p.x) (p.A^2))
    (ht : Lower (-μ.total f) 1) :
    ∀ᶠ p in μ.probes, f p.x ≺₀ p.A^2 := by
  simpa only [one_mul] using μ.vanish f (by simpa only [one_mul]) ht

end Test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
