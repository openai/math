module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scalar gain along characteristics

Given an angular ODE `x' = B(t,x)` and coefficient `a(t,x)`, the gain is
the multiplier for `z' = a(t,x) z`. Its spatial argument specifies
the *final* point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

@[expose] public section

noncomputable section

open Extensions

open Set MeasureTheory
open scoped Topology ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section

variable (B : ℝ × X → X) (a : ℝ × X → ℝ)

/-- Scalar multiplier along the characteristic ending at `(t,x)`. -/
def gain (s t : ℝ) (x : X) : ℝ :=
  Real.exp (∫ u in s..t, a (u, (odeC B).flow t x u))

lemma gain_pos (s t : ℝ) (x : X) : 0 < gain B a s t x :=
  Real.exp_pos _

lemma gain_self (t : ℝ) (x : X) : gain B a t t x = 1 := by
  rw [gain, intervalIntegral.integral_same, Real.exp_zero]

end

variable {B : ℝ × X → X} {a : ℝ × X → ℝ} {r s t : ℝ} {x : X}
variable [CompleteSpace X]

lemma gain_periodic {p : ℝ} (h : ∀ t x, B (t + p, x) = B (t, x))
    (ha : ∀ t x, a (t + p, x) = a (t, x)) (s t : ℝ) (x : X) :
    gain B a (s + p) (t + p) x = gain B a s t x := by
  rw [gain, ← intervalIntegral.integral_comp_add_right, gain]
  simp only [odeC_flow_periodic h, ha]

lemma gain_flow
    (hs : (odeC B).Lives r x s) (ht : (odeC B).Lives r x t) :
    gain B a s t ((odeC B).flow r x t) =
      Real.exp (∫ u in s..t, a (u, (odeC B).flow r x u)) := by
  have hi := ((odeC_good B).isPreconnected_life r x).ordConnected.uIcc_subset hs ht
  exact congrArg Real.exp (intervalIntegral.integral_congr fun u hu => by
    rw [(odeC_good B).flow_flow ht (hi hu)])

private lemma orbit_continuousAt (hl : (odeC B).Lives r x s)
    (ha : ContinuousAt a (s, (odeC B).flow r x s)) :
    ContinuousAt (fun u => a (u, (odeC B).flow r x u)) s :=
  ha.comp (f := fun u => (u, (odeC B).flow r x u)) (continuousAt_id.prodMk
    ((odeC_good B).hasDerivAt hl).continuousAt)

private lemma orbit_integrable
    (hs : (odeC B).Lives r x s) (ht : (odeC B).Lives r x t)
    (ha : ∀ u ∈ uIcc s t, ContinuousAt a (u, (odeC B).flow r x u)) :
    IntervalIntegrable (fun u => a (u, (odeC B).flow r x u)) volume s t := by
  have hi := ((odeC_good B).isPreconnected_life r x).ordConnected.uIcc_subset hs ht
  exact ContinuousOn.intervalIntegrable (fun u hu =>
    (orbit_continuousAt (hi hu) (ha u hu)).continuousWithinAt)

lemma gain_mul (hr : (odeC B).Lives t x r) (hs : (odeC B).Lives t x s)
    (ha : ∀ u ∈ uIcc r s ∪ uIcc s t, ContinuousAt a (u, (odeC B).flow t x u)) :
    gain B a r s ((odeC B).flow t x s) * gain B a s t x = gain B a r t x := by
  have ht := (odeC_good B).lives_refl ((odeC_good B).start hs)
  have hi := orbit_integrable hr hs (fun u hu => ha u (.inl hu))
  have hj := orbit_integrable hs ht (fun u hu => ha u (.inr hu))
  rw [gain_flow hr hs, gain, gain, ← Real.exp_add,
    intervalIntegral.integral_add_adjacent_intervals hi hj]

/-- Transport equation along a characteristic. -/
lemma gain_deriv
    (hs : (odeC B).Lives r x s) (ht : (odeC B).Lives r x t)
    (ha : ∀ u ∈ (odeC B).life r x, ContinuousAt a (u, (odeC B).flow r x u)) :
    HasDerivAt (fun u => gain B a s u ((odeC B).flow r x u))
      (gain B a s t ((odeC B).flow r x t) * a (t, (odeC B).flow r x t)) t := by
  have hnh := ((odeC_good B).isOpen_life r x).mem_nhds ht
  have hcont : ContinuousOn (fun u => a (u, (odeC B).flow r x u)) ((odeC B).life r x) :=
    fun u hu => (orbit_continuousAt hu (ha u hu)).continuousWithinAt
  have hi := ((odeC_good B).isPreconnected_life r x).ordConnected.uIcc_subset hs ht
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((hcont.mono hi).intervalIntegrable)
    (hcont.stronglyMeasurableAtFilter ((odeC_good B).isOpen_life r x) t ht)
    (hcont.continuousAt hnh)
  rw [gain_flow hs ht]
  refine hd.exp.congr_of_eventuallyEq ?_
  filter_upwards [hnh] with u hu
  exact gain_flow hs hu

variable {n : ℕ∞ω}

theorem gain_contDiffAt (hn : n ≠ ⊤) (hl : (odeC B).Lives t x s)
    (hB : ∀ u ∈ uIcc s t, ContDiffAt ℝ n B (u, (odeC B).flow t x u))
    (ha : ∀ u ∈ uIcc s t, ContDiffAt ℝ n a (u, (odeC B).flow t x u)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ × X => gain B a p.1 p.2.1 p.2.2) (s, t, x) := by
  have hu := (odeC_good B).uIcc_life hl
  rw [uIcc_comm] at hu
  have hf (u) (h : u ∈ uIcc s t) : ContDiffAt ℝ n (odeC B).flowMap (t, x, u) := by
    have hsub : uIcc t u ⊆ uIcc s t :=
      ordConnected_uIcc.uIcc_subset right_mem_uIcc h
    rcases le_total 1 n with hn1 | hn1
    · exact (odeC_good B).contDiffAt_flowMap (hu h) hn1 hn (fun _ hv => hB _ (hsub hv))
    · exact (odeC_contDiffAt_flowMap (hu h)).of_le hn1
  let f (p : (ℝ × ℝ × X) × ℝ) :=
    a (p.2, (odeC B).flowMap (p.1.2.1, p.1.2.2, p.2))
  refine (ContDiffAt.integral (r₀ := f) contDiffAt_fst contDiffAt_snd.fst ?_ hn).exp
  intro u h
  exact ContDiffAt.comp _ (ha u h)
    (contDiffAt_snd.prodMk (ContDiffAt.comp ((s, t, x), u) (hf u h)
      (contDiffAt_fst.snd.fst.prodMk (contDiffAt_fst.snd.snd.prodMk contDiffAt_snd))))

/-! ### Complete dynamics from compact support -/

section
variable {K : Set X} (hB : ContDiff ℝ 1 B)
include hB

lemma flow_eq_of_zero (hv : ∀ s, B (s, x) = 0) (s t : ℝ) :
    (odeC B).flow s x t = x := by
  have sol : (odeC B).Sol (fun _ => x) univ := by
    intro u _
    refine ⟨hB.contDiffAt, ?_⟩
    rw [hv]
    exact hasDerivWithinAt_const _ _ _
  exact (odeC_good B).eq_of_sol isPreconnected_univ sol (mem_univ s) (mem_univ t)

variable (hv : ∀ s x, x ∉ K → B (s, x) = 0)
include hv

lemma flow_mem_support (hx : x ∈ K) (hl : (odeC B).Lives s x t) :
    (odeC B).flow s x t ∈ K := by
  by_contra hn
  rw [← (odeC_good B).flow_back hl, flow_eq_of_zero hB (fun u => hv u _ hn)] at hx
  exact hn hx

lemma lives_of_compact (hK : IsCompact K) (s : ℝ) (x : X) (t : ℝ) :
    (odeC B).Lives s x t :=
  (odeC_good B).subset_life_of_isCompact isPreconnected_univ (mem_univ s) hB.contDiffAt
    (hK.insert x) (fun _ _ => hB.contDiffAt)
    (fun _ _ => flow_mem_support hB
      (fun u y hy => hv u y (fun h => hy (Or.inr h))) (mem_insert _ _))
    (mem_univ t)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
