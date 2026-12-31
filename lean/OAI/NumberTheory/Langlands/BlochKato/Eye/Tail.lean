module

public import OAI.NumberTheory.Langlands.BlochKato.Bubble
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
import OAI.NumberTheory.Langlands.BlochKato.ReplicaBasic
import OAI.NumberTheory.Langlands.BlochKato.Shade.Interaction
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Two scales of ping

The scaled ping has a limit as both arguments move along the
replication. With the second argument held at the original scale
the limit would be zero.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Eye

open EN Lab _root_.MeasureTheory _root_.Filter Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {A B : Lab finiteKit} {X : Geo finiteKit} [IsCone X] {e : Eye X Ω}

variable [ReplicaAPI]
  {d : PosReal} {x : State (replica d X) A} {y : State (replica d X) B}
  {u : RepSeq X A} {v : RepSeq X B}

theorem RepLaw.limit_ping (r : e.RepLaw μ d) (h : e.Law μ)
    (hu : RepTo u x) (hv : RepTo v y) :
    Tendsto (fun n => repScale d n ^ 2 * e.ping μ (u n) (v n)) UFrame.omega.f
      (𝓝 ((e.repl μ d).ping μ x y)) := by
  simpa only [ping, one_mul, integral_const_mul, repTens, (h.law _).j_gate] using
    r.weak_j (hu.tens (repTo_zero d X B)) ((repTo_zero d X A).tens hv) _ (integrable_const 1)

theorem Law.limit_ping_fixed (h : e.Law μ) (hu : RepTo u x) (z : State X B) :
    Tendsto (fun n => repScale d n ^ 2 * e.ping μ (u n) z) UFrame.omega.f (𝓝 0) := by
  have k : Tendsto (repScale d) UFrame.omega.f (𝓝 0) := by
    have a := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (show (√2)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by
        rw [Real.lt_sqrt (by norm_num)]; norm_num))
    simpa only [mul_zero] using! ((a.const_mul d.val).mono_left UFrame.omega_le_atTop)

  let b n := repScale d n *
    (repScale d n * dist (u n) 0 * dist z 0 * μ.real Set.univ)
  refine squeeze_zero_norm (a := b) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (h.ping_bound ..) (sq_nonneg _)).trans_eq (by dsimp [b]; ring)
  · simpa using k.mul (((hu.dist (repTo_zero ..)).mul_const (dist z 0)).mul_const (μ.real Set.univ))

theorem RepLaw.sector_dense (r : e.RepLaw μ d)
    {s : Set (State (replica d X) A)} (hs : Dense s)
    (k : ∀ a ∈ s, ∀ b : State (replica d X) B, (e.repl μ d).ping μ a b ≤ 0) (ω) :
    ((e.repl μ d).shade ω).D (x ⊗ₑ 0) (0 ⊗ₑ y) = dist (x ⊗ₑ 0) (0 ⊗ₑ y) := by
  let f (z : State (replica d X) A) := z ⊗ₑ (0 : State (replica d X) B)
  let w := (0 : State (replica d X) A) ⊗ₑ y
  have l := r.law.law ω
  obtain ⟨F⟩ := l.exists_image (A.prod B)
  have c : Continuous F.pt := (LipschitzWith.of_dist_le_mul (K := 1) (fun a b => by
    rw [F.dist_pt, NNReal.coe_one, one_mul]; exact l.le ..)).continuous
  have cf : Continuous f := (Isometry.of_dist_eq (fun _ _ => dist_tens_tens_right ..)).continuous

  rw [← F.dist_pt]
  apply (isClosed_eq ((c.comp cf).dist (continuous_const (y := F.pt w)))
    (cf.dist (continuous_const (y := w)))).closure_subset
  apply closure_mono _ (hs x)
  intro a ha
  exact (F.dist_pt ..).trans (r.eq_const _ _ _ (r.law.sector_ping a (k a ha) y) ω)

end OAI.NumberTheory.Langlands.BlochKato.Eye
