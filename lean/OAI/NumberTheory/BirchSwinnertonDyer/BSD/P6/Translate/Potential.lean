module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate.Shift


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
open _root_.CategoryTheory CategoryTheory P4 Filter MeasureTheory

theorem step_all (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : V.obj.obj ≅ H.obj.obj.tensor Coeff.tate),
      let Q := OpenPort.analytic B S hs
      ∀ᵐ z ∂volume,
        Relative.potential (Q.obj V) z = Relative.potential (Q.obj H) (z + 1) := by
  exact potential_step B

theorem shift_all (_on : HighOn) (B : Basin) :
    ∀ (S : Finset Nat.Primes) (hs : Guarded S) (H V : Entries S)
      (_ : H.obj.Low) (n : ℕ) (_ : V.obj.obj ≅ H.obj.obj.shift n),
      let Q := OpenPort.analytic B S hs
      ∀ᵐ z ∂volume,
        Relative.potential (Q.obj V) z = Relative.potential (Q.obj H) (z + n) := by
  exact potential_shift _on B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Translate
