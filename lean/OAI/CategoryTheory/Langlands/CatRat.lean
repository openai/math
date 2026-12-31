module

public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.AcToCategory
public import Mathlib.CategoryTheory.Linear.Basic

/-! # Bridge for rational linearity -/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

instance (C : Ac) [QLinear C] : CategoryTheory.Linear ℚ C where
  homModule X Y := inferInstanceAs (Module ℚ (Mor X Y))
  smul_comp _ _ _ r f g := Mor.qsmul_seq r f g
  comp_smul _ _ _ f r g := Mor.seq_qsmul f r g

end OAI.CategoryTheory.Langlands
