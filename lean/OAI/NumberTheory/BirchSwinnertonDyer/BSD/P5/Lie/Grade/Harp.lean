module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Cord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Polar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Reed.Stave


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
open CategoryTheory Module Common P4
open scoped _root_.Matrix ComplexConjugate

variable (A : AV ℚ) (p : Nat.Primes)

@[no_expose] noncomputable def chord :
    A.dual.primary.dR p →ₗ[ℚ_[p]] A.primary.dR p →ₗ[ℚ_[p]] ℚ_[p] := by
  exact Reed.chord A p

@[no_expose] noncomputable def harmony :
    (A.primary.fil p) ≃ₗ[ℚ_[p]] Dual ℚ_[p] (A.dual.LieOver ℚ_[p]) := by
  exact Reed.harmony A p

lemma chord_combines (y x) :
    Polar.Combines _ _ .tate p (cord A) y x (chord A p y x • note p) := by
  exact Reed.chord_combines A p y x

lemma harmony_chord (x : A.primary.fil p) (y) :
    harmony A p x (pitch _ p y) = chord A p y x := by
  exact Reed.harmony_chord A p x y

lemma harmony_dispersion :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → A.dual.primary.dR p) (x : ι → A.primary.dR p),
      Polar.Disperses _ _ .tate p (coil A) (note p) y x ∧
      ∀ w, ((harmony A p).symm w).val = ∑ i, w (pitch _ p (y i)) • x i := by
  exact Reed.harmony_dispersion A p

lemma dimension :
    Fintype.card A.cof.ι = finrank ℚ A.Lie + finrank ℚ A.dual.Lie := by
  exact Reed.dimension A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade
