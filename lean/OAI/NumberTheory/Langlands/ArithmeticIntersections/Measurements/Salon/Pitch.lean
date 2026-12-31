module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon.Core
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Nudge
import OAI.NumberTheory.Langlands.OC.SmallBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined

/-!
# Playing a script

Apply the single-site `Template.Cap` nudge theory to a script
with its ceiling used as the cap's weight. Extract uniform
continuity at that weight, so we can also nudge at any lesser
weight on the fly.

Build grants given suitable samples (algebraic step).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon

open OC Filter Oscillator

variable {p : ℕ} [Fact p.Prime] {s : Scale} {f : Frame s}

open Template MvPolynomial
variable {H : Type}

namespace Script

variable (a : Script p s H)

private abbrev cap : Cap s p Empty Empty where
  X := a.X
  Y := Unit
  wX := a.weight
  wY _ := a.ceiling
  input := .one
  output := .one
  tag := .one
  get := Empty.elim

private abbrev mark : a.cap.Program H := fun _ => a.poly

lemma near (B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v : H → QpBar p,
      (∀ x, ‖u x‖ ≤ B) → (∀ x, ‖v x‖ ≤ B) → (∀ x, dist (v x) (u x) ≤ η) →
        Gauss a.weight (a.signal v - a.signal u) a.ceiling := by
  obtain ⟨η, he, k⟩ := a.cap.nudge_gauss a.mark B
  refine ⟨η, he, fun u v hu hv hi => ?_⟩
  let Y : Poly p a.cap.Var := MvPolynomial.X (Sum.inr ())
  have hy : Gauss a.cap.weight Y a.ceiling := gauss_X _
  have g : Gauss a.weight (a.cap.plug 0 (a.cap.nudge a.mark u v Y)) a.ceiling := by
    apply (k u v hu hv hi hy).map
    rintro (x | y) <;> rw [Cap.plug, aeval_X]
    · exact gauss_X _
    · exact gauss_zero
  unfold Y at g
  rw [Cap.nudge, aeval_X, Sum.elim_inr, map_add, Cap.plug_rename,
    Cap.plug, aeval_X, Sum.elim_inr, Pi.zero_apply, zero_add] at g
  exact g

end Script

structure HasPitch (P : Spool p s) (B η : ℝ)
    (u : H → QpBar p) (v : P.J → H → QpBar p)
    (z : (i : s.ι) → Chair i → Spot P.J i → H → QpBar p) (n : ℕ) : Prop where
  center (i k) : z i k none = u
  fixed : ∀ᶠ E in stages p, ∀ i k b x, z i k b x ∈ E
  norm (i k b x) : ‖z i k b x‖ ≤ B
  remote (j x) : ‖v j x‖ ≤ B
  tiny (i k j l x) : dist (z i k (some (j, l)) x) (v j x) ≤ η
  band (i k x) : (fun b => z i k b x) ∈ (P.grid k).band n

namespace Script

variable [Finite H] (a : Script p s H)

lemma tune (f : Frame s) (B : ℝ) (lin : a.Linear) :
    ∃ e : ℝ, 0 < e ∧ ∃ d : ℕ, ∀ (P : Spool p s) {η u v z n},
      HasPitch P B η u v z n → η ≤ e →
      (∀ i, n * d * s.K i ≤ P.step i) →
        a.Granted f P u v := by
  obtain ⟨e, he, near⟩ := a.near B
  obtain ⟨m, hm⟩ := lin
  let Y (i) : Poly p a.cap.Var := MvPolynomial.X (Sum.inr ()) ^ a.power i
  have deg i : (Y i).totalDegree ≤ a.power i := by simp [Y]
  refine ⟨e, he, a.cap.size a.mark * m, ?_⟩
  intro P η u v z n hz he step
  refine ⟨fun j i k l => a.cap.nudge a.mark (v j) (z i k (some (j, l))) (Y i), ?_, ?_⟩
  · filter_upwards [hm] with i hi k
    have le : n * a.cap.size a.mark * (Y i).totalDegree ≤ 1 * P.step i := by
      rw [one_mul]
      refine le_trans ?_ (step i)
      rw [← mul_assoc n, mul_assoc _ m]
      exact Nat.mul_le_mul_left _ ((deg i).trans hi)
    convert (a.cap.plug_band a.mark (v := z i k) (hz.band i k) (Y i)).mono le using 1
    funext b; rcases b with _ | ⟨j, l⟩
    · unfold Y
      rw [render, hz.center, map_pow, Cap.plug, aeval_X]
      rfl
    · exact a.cap.plug_nudge a.mark _ _ _
  intro j g t hg ht
  constructor
  · filter_upwards [hz.fixed, eventually_defined a.poly,
      eventually_all.mpr fun x => stages_eventually_mem p (v j x)] with E fixed aPoly vE
    exact .of_forall fun i k l => a.cap.nudge_defined a.mark
      (fun _ => aPoly) vE (fun _ => fixed ..) (defined_X.pow _)
  · use a.cap.size a.mark * m
    filter_upwards [hm] with i hi k l
    rw [mul_assoc]
    exact (a.cap.nudge_degree ..).trans (Nat.mul_le_mul_left _ ((deg i).trans hi))
  · intro ε hε
    filter_upwards [ht ε hε] with i ht k l
    unfold Y
    rw [map_pow, Cap.nudge, aeval_X, Sum.elim_inr]
    refine Gauss.mono (Gauss.pow ((gauss_X _).add ?_) _) ht
    exact ((near _ _ (hz.remote j) (hz.norm i k (some (j, l)))
      (fun _ => (hz.tiny ..).trans he)).mono hg).rename (fun _ => le_rfl)

end Script

open scoped Topology

/-- A common precision request and bandwidth rate for scripts. -/
lemma tune_all (f : Frame s) [Finite H] {R : Type} [Finite R]
    (B : ℝ) (r : R → Script p s H) (lin : ∀ i, (r i).Linear) :
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℕ, ∀ (P : Spool p s) {u v z n},
      HasPitch P B η u v z n →
      (∀ i, n * d * s.K i ≤ P.step i) →
        ∀ i, (r i).Granted f P u v := by
  choose e pos d t using fun i => (r i).tune f B (lin i)
  have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, η ≤ e i :=
    eventually_all.mpr (fun i => mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (pos i)))
  obtain ⟨η, hη, le⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η from self_mem_nhdsWithin).and this).exists
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  refine ⟨η, hη, D, fun P _ _ _ n hz step i => t i P hz (le i) fun j => le_trans ?_ (step j)⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n (hD (Set.mem_range_self i)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Salon
