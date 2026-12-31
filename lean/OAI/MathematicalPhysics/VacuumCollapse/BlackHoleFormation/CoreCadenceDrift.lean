module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Decay.CoreDecay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
Elementary drift lemmas. Small derivatives give small increments on bounded
intervals (with jets); exponential decay of derivative gives asymptotic
constant with exponential remainder.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open Filter Topology Set

open SmoothBranching

private lemma sandwich {T : ℝ} {f e : ℝ → ℝ} (he : ∀ x, 0 ≤ e x)
    (lo : MonotoneOn (f-e) (Ici T)) (hi : AntitoneOn (f+e) (Ici T)) :
    ∃ b : ℝ, ∀ x ∈ Ici T, |f x - b| ≤ e x := by
  have le (x) : (f-e) x ≤ (f+e) x :=
    (sub_le_self _ (he x)).trans (le_add_of_nonneg_right (he x))
  have up (x) (hx : x ∈ Ici T) : (f+e) x ∈ upperBounds ((f-e) '' Ici T) := by
    rintro _ ⟨y, hy, rfl⟩
    cases le_total x y with
    | inl h => exact (le _).trans (hi hx hy h)
    | inr h => exact (lo hy hx h).trans (le _)
  refine ⟨sSup ((f-e) '' Ici T), fun x hx => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact sub_le_comm.mpr (le_csSup ⟨_, up x hx⟩ ⟨x, hx, rfl⟩)
  · exact sub_le_iff_le_add'.mpr (csSup_le ⟨_, x, hx, rfl⟩ (up x hx))

public lemma Decay.asymptote {f d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (h : Decay atTop id d) : ∃ b : ℝ, Decay atTop id (fun x => f x - b) := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  let w (x : ℝ) := -(C * Real.exp (-c*x))
  have hevent : ∀ᶠ x in atTop, w x ≤ d x ∧ d x ≤ -w x := by
    filter_upwards [h, eventually_ge_atTop (0:ℝ)] with x h hx
    rw [Real.norm_eq_abs, id_eq, abs_of_nonneg hx] at h
    simpa only [w, neg_neg] using abs_le.mp h
  obtain ⟨T, hT⟩ := eventually_atTop.mp hevent
  let e (x : ℝ) := (C/c) * Real.exp (-c*x)
  have he (x) : HasDerivAt e (w x) x := by
    have := ((hasDerivAt_id' x).const_mul (-c)).exp.const_mul (C/c)
    rw [mul_one, mul_comm (Real.exp _), ← mul_assoc, mul_neg,
      div_mul_cancel₀ _ hc.ne', neg_mul] at this
    exact this
  have lo := monotoneOn_of_hasDerivWithinAt_nonneg (f' := d-w) (convex_Ici T)
    (fun x _ => ((hf x).sub (he x)).continuousAt.continuousWithinAt)
    (fun x _ => ((hf x).sub (he x)).hasDerivWithinAt)
    (fun x hx => sub_nonneg.mpr (hT x (interior_subset hx)).1)
  have hi := antitoneOn_of_hasDerivWithinAt_nonpos (f' := d+w) (convex_Ici T)
    (fun x _ => ((hf x).add (he x)).continuousAt.continuousWithinAt)
    (fun x _ => ((hf x).add (he x)).hasDerivWithinAt)
    (fun x hx => by
      rw [Pi.add_apply, ← le_sub_iff_add_le, zero_sub]
      exact (hT x (interior_subset hx)).2)

  obtain ⟨b, hb⟩ := sandwich (fun x => by unfold e; positivity) lo hi
  refine ⟨b, mk (C := C/c) hc ?_⟩
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0:ℝ)] with x ht hx
  rw [Real.norm_eq_abs, id_eq, abs_of_nonneg hx]
  exact hb x ht

public lemma Decay.drift {f d : ℝ → ℝ} {k : ℕ}
    (h : Decay atTop id (jnorm k d)) (hf : ∀ x, HasDerivAt f (d x) x) :
    ∃ b : ℝ, Decay atTop id (jnorm k (fun x => f x - b)) := by
  obtain ⟨b, hb⟩ := Decay.asymptote hf (h.of_le (.of_forall fun x =>
    (norm_le_jnorm ..).trans (le_abs_self _)))
  refine ⟨b, (hb.prodMk h).of_le (.of_forall fun x => ?_)⟩
  rw [Real.norm_of_nonneg (jnorm_nonneg ..), jnorm_le_iff]
  rintro (_|j) hj
  · rw [norm_iteratedFDeriv_zero]
    exact le_max_left ..
  · have hd : deriv (fun x => f x - b) = d := funext fun x => ((hf x).sub_const b).deriv
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', hd,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (iteratedFDeriv_le_jnorm (Nat.le_of_succ_le hj)).trans
      ((le_abs_self _).trans (le_max_right ..))

namespace Core.Cadence
open SmoothBranching.Extensions

/-- Potential of a drift derivative. -/
@[expose] public def potential (d : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in 0..t, d u

public lemma increments' {I : Type*} {l : Filter I} {k : ℕ} {f d : I → ℝ → ℝ} {D : ℝ → ℝ}
    (hf : ∀ᶠ i in l, Continuous (d i) ∧ ∀ x, HasDerivAt (f i) (d i x) x)
    {s : I → ℝ}
    (hd : ∀ t, TendsCAt k l (fun i u => d i (s i + u)) D t)
    (x : ℝ) :
    TendsCAt k l (fun i u => f i (s i + u) - f i (s i)) (potential D) x := by
  apply (TendsCAt.integral (r := fun i z => d i (s i + z.2)) (r₀ := fun z => D z.2)
    (tendsCAt_const (tendsto_const_nhds (x := (0:ℝ))))
    tendsCAt_id (fun t _ => tendsCAt_snd.andThen (x := (x, t))
      (g := fun i u => d i (s i + u)) (g₀ := D) (hd t)) (by simp)).congr
  · filter_upwards [tendsto_fst.eventually hf] with ⟨i, y⟩ hi
    dsimp only [id_eq]
    rw [intervalIntegral.integral_comp_add_left, add_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hi.2 z)
        (hi.1.intervalIntegrable _ _)]
  · exact .of_forall fun _ => rfl

public lemma increments {I : Type*} {l : Filter I} {k : ℕ} {f d : I → ℝ → ℝ}
    (hf : ∀ᶠ i in l, Continuous (d i) ∧ ∀ x, HasDerivAt (f i) (d i x) x)
    {s : I → ℝ}
    (hd : ∀ t, TendsCAt k l (fun i u => d i (s i + u)) 0 t)
    (x : ℝ) :
    TendsCAt k l (fun i u => f i (s i + u) - f i (s i)) 0 x := by
  have e : potential 0 = 0 := funext fun _ => intervalIntegral.integral_zero
  exact e ▸ increments' hf hd x

variable {d : ℝ → ℝ}

public lemma potential_zero : potential d 0 = 0 := intervalIntegral.integral_same

public lemma potential_cd {k : ℕ} (hd : ContDiff ℝ k d) :
    ContDiff ℝ k (potential d) :=
  contDiff_iff_contDiffAt.mpr fun _ => ContDiffAt.integral (r₀ := fun z => d z.2)
    contDiffAt_const contDiffAt_id
    (fun _ _ => hd.contDiffAt.comp _ contDiffAt_snd) (by simp)

public lemma potential_deriv (hd : Continuous d) (t : ℝ) :
    HasDerivAt (potential d) (d t) t :=
  intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt

public lemma potential_step {T : ℝ} (hd : Continuous d) (h : Function.Periodic d T)
    (t : ℝ) : potential d (t + T) = potential d t + potential d T := by
  unfold potential
  rw [add_comm (∫ u in (0:ℝ)..t, d u), ← intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable 0 T) (hd.intervalIntegrable _ _)]
  have hi := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := t) d T
  simp only [h _, zero_add] at hi
  rw [hi]

public lemma potential_bound {ε : ℝ} (h : ∀ t, ‖d t‖ ≤ ε)
    {T : ℝ} (hT : 0 < T) : |potential d T / T| ≤ ε := by
  rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
  simpa only [potential, Real.norm_eq_abs, sub_zero, abs_of_pos hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := T)
      (fun t _ => h t)

end Core.Cadence

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
