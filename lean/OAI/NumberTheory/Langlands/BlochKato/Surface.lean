module

public import OAI.NumberTheory.Langlands.BlochKato.Mask
public import OAI.Analysis.Langlands.Age.Score
public import OAI.NumberTheory.Langlands.PrimePhaseSpace

/-!
# Global data governing the divisors of a section system

See Paper 9 `sw:S1`. We need:

* Which profiles are principal, i.e. null: use a score realization, with existence
  of one-sided null majorants. The laws of the score are imposed separately.
* The prime system and Frobenius elements.
* The phase patches accessible by axis shifts: all measurable in an extension
  at a prime; Frobenius subdivisions in the base at good primes; no subdivision
  at bad primes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Divisor setup. -/
structure Surface where
  /-- Energy realization -/
  score : Age.Score G
  majorize (i : Bool) (f : Age G) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ score.null, f ≤ g ∧
      (if i then Age.V else Age.H) g < (if i then Age.V else Age.H) f + ε
  good : Set Nat.Primes
  /-- Frobenius element at good primes, arbitrary otherwise -/
  phi : Nat.Primes → G
  /-- Full phase sigma algebra allowed here (e.g. at one prime in a corner extension) -/
  opened : Set Nat.Primes

namespace Surface

open _root_.MeasureTheory

variable {G} (B : Surface G) (p : Nat.Primes)

/-- Sigma algebra for depth profiles at `p`. -/
@[instance_reducible] def m : MeasurableSpace (Phase G p) := by
  classical
  exact if p ∈ B.opened then inferInstance
    else if p ∈ B.good then MeasurableSpace.comap (phaseFrob (B.phi p)) inferInstance else ⊥

theorem m_open (hp : p ∈ B.opened) : B.m p = (inferInstance : MeasurableSpace (Phase G p)) := by
  simp [m, hp]

theorem frob_meas (hp : p ∈ B.good) : Measurable[B.m p] (phaseFrob (B.phi p)) := by
  by_cases h : p ∈ B.opened
  · rw [m_open _ _ h]; exact (continuous_phaseFrob _).measurable
  · rw [m, ite_eq_right h, ite_eq_left hp]; exact measurable_iff_comap_le.mpr le_rfl

theorem m_le : B.m p ≤ (inferInstance : MeasurableSpace (Phase G p)) := by
  rw [m]
  split
  · exact le_rfl
  split
  · exact (continuous_phaseFrob _).measurable.comap_le
  · exact bot_le

/-- Open an extra prime. -/
def corner : Surface G := { B with opened := insert p B.opened }

@[simp] theorem corner_score : (B.corner p).score = B.score := rfl
@[simp] theorem corner_phi : (B.corner p).phi = B.phi := rfl
@[simp] theorem corner_good : (B.corner p).good = B.good := rfl
@[simp] theorem corner_opened : (B.corner p).opened = insert p B.opened := rfl

theorem corner_m : (B.corner p).m p = (inferInstance : MeasurableSpace (Phase G p)) :=
  m_open _ _ (by simp)

theorem corner_m_of_ne {q : Nat.Primes} (h : q ≠ p) :
    (B.corner p).m q = B.m q := by
  by_cases ho : q ∈ B.opened
  · rw [m_open _ _ (by simpa [h]), m_open _ _ ho]
  · have hc : q ∉ (B.corner p).opened := by simpa [h]
    rw [m, m, ite_eq_right hc, ite_eq_right ho]
    rfl

theorem m_le_corner (q : Nat.Primes) : B.m q ≤ (B.corner p).m q := by
  by_cases h : q = p
  · rw [h, corner_m]
    exact B.m_le p
  · exact (B.corner_m_of_ne p h).ge

end Surface

end OAI.NumberTheory.Langlands.BlochKato
