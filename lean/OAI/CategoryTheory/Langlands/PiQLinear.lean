module

public import OAI.NumberTheory.Langlands.AbelPi
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-! # ℚ-linearity for a product of additive categories -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

variable {I : Type*} {C : I → Ac}

instance [∀ i, QLinear (C i)] : QLinear (Ac.pi C) where
  isIso_nsmul_aid X n hn :=
    (Ac.piIso (X := X) (Y := X)
      (fun i => (QLinear.isIso_nsmul_aid (X i) n hn).iso)).hom_isIso

end OAI.CategoryTheory.Langlands
