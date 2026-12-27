module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LocalVolume.LocalVolume
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BRes

/-!
# Arithmetic constant comparator
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open BSD BSD.Common

namespace BImpl

variable {K : Type} [Field K] [NumberField K] (A : AV K)


/-- Comparing via restriction of scalars also eliminates any dependence on
the choice of completion models. -/
lemma B_eq [Places K] (X : Arithmetic A.spec) : X.B = A.B := by
  rw [← A.B_res]
  let := X.C.places
  rw [A.B_res, Arithmetic.B, LocalVolume.period_eq A, LocalVolume.finprod_eq A,
      dual_tors A, HeightData.regulator_eq _ A,
      Nat.card_congr (shaEquiv A.toGS X.C)]
  rfl

lemma exists_data (C : Completions K) :
    ∃ X : Arithmetic A.spec, X.C = C := by
  have p := LocalVolume.ok A C
  have h := heightOk C A
  obtain ⟨_,⟨b⟩⟩ := p.lie
  obtain ⟨D⟩ := h.dual
  exact ⟨⟨C, _, b, (p.data b).some, D, (h.data D).some⟩, rfl⟩

lemma data : Nonempty (Arithmetic A.spec) := by
  obtain ⟨X,_⟩ := exists_data A (Completions.nonempty K).some
  exact ⟨X⟩

lemma footing [Places K] [Finite A.Sha] : Footing A.spec where
  euler := A.spec_isAV.eulerOk
  height C := heightOk C A
  period := LocalVolume.ok A
  data := data A
  sha C := by
    obtain ⟨X,rfl⟩ := exists_data A C
    by_contra! h
    have t := B_eq A X
    rw [Arithmetic.B, Nat.card_eq_zero_of_infinite] at t
    simp at t
    exact A.B_pos.ne t
  positive X := by rw [B_eq A]; exact A.B_pos
  unique_B X Y := by rw [B_eq A, B_eq A]

end BImpl

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
