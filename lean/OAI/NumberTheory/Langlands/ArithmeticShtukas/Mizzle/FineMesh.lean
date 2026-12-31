module

public import OAI.NumberTheory.Langlands.Avg
import OAI.NumberTheory.Langlands.Jordan.Subdivision
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Bank

/-!
# Fine gaps on shifted weights
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open Filter _root_.Topology _root_.MeasureTheory

/-- Oscillations tend to zero down the subdivision filter. -/
lemma fine_value
    {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [LocallyCompactSpace G] [T2Space G]
    {μ : Measure G} [SFinite μ]
    {E : Type*} [PseudoMetricSpace E]
    {Ω : Jordan μ} {f : G → E}
    (ct : ContinuousOn f (closure (Ω : Set G))) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ p : Finpartition Ω in atBot,
      ∀ k ∈ p.parts, ∀ x ∈ k, ∀ y ∈ k, dist (f x) (f y) < ε := by
  let V (z : G) := {x | x ∈ closure (Ω : Set G) → dist (f x) (f z) < ε/2}
  have v z (hz : z ∈ closure (Ω : Set G)) : V z ∈ 𝓝 z :=
    eventually_nhdsWithin_iff.mp ((ct z hz).eventually (Metric.ball_mem_nhds _ (half_pos pos)))
  filter_upwards [Ω.eventually_small V v] with p hp k hk x hx y hy
  obtain ⟨z,_,sub⟩ := hp k hk
  have t : (k : Set G) ⊆ Ω := p.le hk
  have X := (sub (subset_closure hx)) (subset_closure (t hx))
  have Y := (sub (subset_closure hy)) (subset_closure (t hy))
  exact (dist_triangle_right ..).trans_lt
    ((add_lt_add X Y).trans_eq (add_halves ε))


variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

lemma rough_gap (u v : l.Weight) (Ω : Puddle S) :
    l.Gap u v Ω (‖u‖ + ‖v‖) := by
  apply FieldSetup.Scope.Gap.of_shift
  intro x hx d
  exact (norm_sub_le ..).trans (add_le_add (Plaques.norm_apply_le u.val _)
    (Plaques.norm_apply_le v.val _))

private lemma bill (u v : l.Weight) (d) :
    dist (u.val d) (v.val d) ≤ dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  exact Plaques.norm_apply_le (u-v).val _


lemma fine_gap {Ω : Puddle S} {f : Offset S.n F → l.Weight} {w : l.Weight}
    (ct : ContinuousOn f (closure (Ω : Set _)))
    (send : ∀ x ∈ Ω, ∀ d, (f x).val d = w.val (l.geometry.shift d x))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ p : Finpartition Ω in atBot,
      ∀ k ∈ p.parts, ∀ x ∈ k, ∀ u v,
        dist u (f x) < ε → dist v w < ε → l.Gap u v k (3 * ε) := by
  filter_upwards [fine_value ct pos] with p hp k hk x hx u v hu hv
  apply FieldSetup.Scope.Gap.of_shift
  intro y hy d
  have t : (k : Set (Offset S.n F)) ⊆ Ω := p.le hk
  rw [← dist_eq_norm]
  have ux : dist u (f y) < ε + ε :=
    (dist_triangle ..).trans_lt (add_lt_add hu (hp k hk x hx y hy))
  refine (dist_triangle_right _ _ ((f y).val d)).trans ?_
  have X := (bill _ _ d).trans_lt ux
  rw [send y (t hy)] at X ⊢
  exact (add_lt_add X ((bill ..).trans_lt hv)).le.trans (by linarith)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
