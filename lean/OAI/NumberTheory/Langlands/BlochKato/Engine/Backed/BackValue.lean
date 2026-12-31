module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
import OAI.NumberTheory.Langlands.BlochKato.Value
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds

/-!
# Weak convergence of ordinary readings
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine.Backed

open Analysis.Langlands


open Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}
  {E : Engine B} {d : PosReal}
  
open Filter _root_.MeasureTheory Topology TimeGroup

variable (h : E.Backed d)
  {x : State (replica d E.X) A} {y : RepSeq E.X A} (hy : RepTo y x)
  {s : Script B.D A} (hs : s.Valid)
include h hs hy

lemma weak_rel : Weakly (kappa G) UFrame.omega.f
    (fun n z => repScale d n ^ 2 * E.Jrel (s.copies n) (y n) z) ((E.repl d).Jrel s x) := by
  obtain ⟨_,hb⟩ := s.rel_state_bounded (replica d E.X)
  unfold Jrel
  simp only [Script.rel_copies]
  exact h.repRel.weak_J hy s.measurable_rel.aemeasurable
    (.of_forall hs.rel_good) (.of_forall hb)

lemma weak_axis (i p) : Weakly (phaseMeasure G p) UFrame.omega.f
    (fun n z => repScale d n ^ 2 * E.Jaxis i (s.copies n) (y n) p z)
    ((E.repl d).Jaxis i s x p) := by
  obtain ⟨_,hb⟩ := s.axis_state_bounded (replica d E.X) i p
  unfold Jaxis
  simp only [Script.axis_copies]
  exact (h.repAxis i p).weak_J hy (s.measurable_axis i p).aemeasurable
    (.of_forall (hs.axis_good i p)) (.of_forall hb)

variable [ReplicaAPI]


lemma limit_rel {w : TimeGroup G → ℝ}
    (hw : ∀ f : Age G, Integrable (fun z => w z * f z) (kappa G)) :
    Tendsto (fun n => repScale d n ^ 2 * ∫ z, w z * E.Jrel (s.copies n) (y n) z ∂kappa G)
      UFrame.omega.f (𝓝 (∫ z, w z * (E.repl d).Jrel s x z ∂kappa G)) := by
  obtain ⟨R, hR⟩ := hs.peak_age_compact
  let f : Age G := Age.box (1/2) (-R-1) R
  have e z : f z = 1 ∨ s.rel z = 0 := by
    by_cases hz : z.1.toAdd ∈ Set.Icc (-R) R
    · left
      have hz' : z.1.toAdd ∈ Set.Ioc (-R-1) R :=
        ⟨lt_of_lt_of_le (sub_lt_self _ one_pos) hz.1, hz.2⟩
      simp [f, Age.box_apply, hz']
    · exact Or.inr (s.rel_vanish (hR z hz).le)
  have r z : w z * f z * (E.repl d).Jrel s x z = w z * (E.repl d).Jrel s x z := by
    rcases e z with q | q <;> simp [q, Jrel, h.rel_repl.zero_right]
  have l n z : w z * f z * (repScale d n ^ 2 * E.Jrel (s.copies n) (y n) z) =
      repScale d n ^ 2 * (w z * E.Jrel (s.copies n) (y n) z) := by
    rcases e z with q | q
    · rw [q,mul_one,mul_left_comm]
    · simp [q,Jrel,h.rel.zero_right]
  simpa only [l,r,integral_const_mul] using h.weak_rel hy hs _ (hw f)


lemma limit_value (i : Bool) :
    Tendsto (fun n => repScale d n ^ 2 * E.value i (s.copies n) (y n))
      UFrame.omega.f (𝓝 ((E.repl d).value i s x)) := by
  have e n : (∑ᶠ p, ∫ z, E.Jaxis i (s.copies n) (y n) p z ∂phaseMeasure G p) =
      ∑ p ∈ s.primes i, ∫ z, E.Jaxis i (s.copies n) (y n) p z ∂phaseMeasure G p := by
    apply finsum_eq_finsetSum_of_support_subset
    intro p hp
    by_contra q
    apply hp
    simp [Jaxis, s.axis_of_notMem i q, (h.axis i p).zero_right]
  rw [value_sum (h.axis_repl i) (Finset.Subset.refl _)]
  simp only [value, e, mul_add, Finset.mul_sum]
  refine (h.limit_rel hy hs fun f => ?_).add (tendsto_finsetSum _ fun p _ => ?_)
  · cases i
    · simpa using f.integrable
    · exact f.integrable_u
  · simpa only [one_mul, integral_const_mul] using h.weak_axis hy hs i p _ (integrable_const 1)

end OAI.NumberTheory.Langlands.BlochKato.Engine.Backed
