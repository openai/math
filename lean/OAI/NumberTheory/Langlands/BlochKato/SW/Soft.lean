module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Strike
public import OAI.NumberTheory.Langlands.BlochKato.SW.Calm
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous

/-!
# Uniform measurability of tones
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Lab
open scoped Classical

variable {K : Type} {X : K → Type} [∀ k, MeasurableSpace (X k)] {A : K → Lab finiteKit}

/-- Calm analogue for tone families on varying alphabets. -/
structure Soft (t : ∀ k, X k → Tone (A k)) : Prop where
  meas (k) : Measurable (t k)
  bound : ∃ C, ∀ k x a b, |t k x a b| ≤ C

namespace Soft

lemma zero : Soft (fun _ _ => 0 : ∀ k, X k → Tone (A k)) where
  meas _ := measurable_const
  bound := ⟨0, by simp⟩

lemma ite {t u : ∀ k, X k → Tone (A k)} (ht : Soft t) (hu : Soft u)
    {p : ∀ k, X k → Prop} [∀ k x, Decidable (p k x)] (hp : ∀ k, MeasurableSet {x | p k x}) :
    Soft (fun k x => if p k x then t k x else u k x) := by
  obtain ⟨C,hC⟩ := ht.bound
  obtain ⟨D,hD⟩ := hu.bound
  refine ⟨fun k => (ht.meas k).ite (hp k) (hu.meas k), max C D, fun k x a b => ?_⟩
  split
  · exact le_max_of_le_left (hC ..)
  · exact le_max_of_le_right (hD ..)

lemma ofParts {I : Type} [Fintype I] {L : K → I → Lab finiteKit}
    {p : ∀ k, X k → Parts (A k) (L k)} (hp : ∀ k, Crisp (p k))
    {t : ∀ k, X k → I → ℝ} (ht : ∀ i, Calm (fun k x => t k x i)) :
    Soft (fun k x => Tone.ofParts (p k x) (t k x)) := by
  have hc := Calm.pi t ht
  obtain ⟨C,hC⟩ := hc.bound
  refine ⟨fun k => (hp k).on (r := fun q x => Tone.ofParts q (t k x))
    (fun q => (Tone.continuous_ofParts q).measurable.comp (hc.meas k).measurable),
    max C 0, fun k x a b => ?_⟩
  by_cases h : a = b
  · simp [h]
  obtain ⟨i,-,e⟩ := Tone.ofParts_eq (p k x) (t k x) h
  rw [e]
  exact (norm_le_pi_norm (t k x) i).trans (le_max_of_le_left (hC _ _))

end Soft

namespace Strike

variable {P I : Type} {L : K → I → Lab finiteKit}

structure Uniform (S : ∀ k, X k → Strike (A k) (L k)) : Prop where
  first (k) : Crisp (fun x => (S k x).first)
  second (k) : Crisp (fun x => (S k x).second)
  depth (i) (z : ℝ) : 0 < z → Calm (fun k x => (S k x).depth i z)

namespace Uniform

variable {S : ∀ k, X k → Strike (A k) (L k)}

lemma bump (h : Uniform S) (r : Press P I) (p) :
    Calm (fun k x => r.bump (S k x) p) :=
  (Calm.const _).sub ((Calm.const _).mul (h.depth _ _ (r.f.ray_pos _)))

lemma twice [Fintype P] (h : Uniform S) (r : Press P I) (N) :
    Calm (fun k x => r.twice (S k x) N) := by
  unfold Press.twice
  refine Calm.add (Calm.mul (Calm.const N) ?_) (Calm.const _)
  exact Calm.sum (x := fun p k x => r.bump (S k x) p ^ 2 / r.f.z (r.hit p)) _
    (fun p _ => ((h.bump r p).pow _).div_const _)

lemma post (h : Uniform S) (r : Press P I) {z} (hz : 0 < z) (j) :
    Calm (fun k x => r.post (S k x) z j) := by
  unfold Press.post Press.atLane
  split
  · rename_i hj
    exact (h.depth _ _ hz).add ((h.bump r hj.choose).mul (Calm.const _))
  · exact h.depth _ _ hz

lemma tone [Fintype I] (h : Uniform S) (r : Press P I) {z} (hz : 0 < z) :
    Soft (fun k x => r.tone (S k x) z) := by
  unfold Press.tone
  split
  · exact Soft.ofParts h.second (fun _ => (h.post r hz _).add (Calm.const _))
  · exact Soft.ofParts h.first (h.post r hz)

end Uniform
end Strike

end OAI.NumberTheory.Langlands.BlochKato.SW
