module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.BlochBounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.LogLifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochLogContinuous

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common


namespace AV

variable (A : AV ℚ) {ι : Type} [Finite ι] (q : ι → A.dual.pts ℚ)

theorem bloch_allBounded_iff (x) :
    x ∈ (A.bloch q).allBounded ↔ ∀ p : Nat.Primes,
      A.blochLog q (algebraMap ℚ ℚ_[p]) ((A.bloch q).extend ℚ ℚ_[p] x) = 0 :=
  ((A.bloch q).mem_allBounded x).trans (forall_congr' fun _ => A.poincare.mem_boundedOver_iff q _)

theorem blochLog_real (x) (h : x ∈ (A.bloch q).allBounded) (i) :
    A.blochLog q (algebraMap ℚ ℝ) ((A.bloch q).extend ℚ ℝ x) i =
      -A.height (algebraMap ℚ ℚ) x.base (q i) :=
  A.blochLog_real_eq_of_forall_eq_zero q x ((A.bloch_allBounded_iff q x).mp h) i


theorem exists_bounded_lifts :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n →
      (∀ (p : Nat.Primes) (y : A.pts ℚ_[p]), ∃ x ∈ (A.bloch (n • q)).boundedOver ℚ_[p], x.base = y) ∧
      (∀ y : A.pts ℚ, ∃ x ∈ (A.bloch (n • q)).allBounded, x.base = y) := by
  obtain ⟨d,hd,h⟩ := A.log_lifts q
  refine ⟨d,hd,fun n hn => ⟨?_,?_⟩⟩
  · intro p y
    obtain ⟨x,e,z⟩ := (h n hn).1 p y
    exact ⟨x,(A.poincare.mem_boundedOver_iff _ _).mpr z,e⟩
  · intro y
    obtain ⟨x,e,z⟩ := (h n hn).2 y
    exact ⟨x,(A.bloch_allBounded_iff _ _).mpr z,e⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
