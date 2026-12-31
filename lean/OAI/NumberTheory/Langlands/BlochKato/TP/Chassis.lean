module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Global coefficients as monoid homs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticGeometry.Langlands

abbrev Rotor.Sound.globalRep {K : Type} [Group K] [TopologicalSpace K]
    {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {R : Rotor K p I}
    (h : R.Sound) : AbsGal ℚ →* Matrix I I ℤ_[p] where
  toFun := R.P
  map_one' := h.P_one
  map_mul' := h.P_mul

/-- Tate coefficient used in the synchronization test. -/
abbrev chassis (p : ℕ) [Fact p.Prime] : AbsGal ℚ →* Matrix Unit Unit ℤ_[p] :=
  (Rotor.sound_tate (K := AbsGal ℚ) 1).globalRep

lemma chassis_apply (p : ℕ) [Fact p.Prime] (g : AbsGal ℚ) :
    chassis p g = (cyclo ℚ p g : ℤ_[p]) • (1 : Matrix Unit Unit ℤ_[p]) :=
  congrArg (fun x : ℤ_[p] => x • (1 : Matrix Unit Unit ℤ_[p])) (pow_one _)

end OAI.NumberTheory.Langlands.BlochKato.TP
