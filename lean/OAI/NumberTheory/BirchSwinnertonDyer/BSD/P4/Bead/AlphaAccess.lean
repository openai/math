module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.AlphaImpl.AlphaImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Alpha

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

lemma formalMap_impl {C : Context} (B : Bead C) (τ) :
    B.formalMap τ = AlphaImpl.formalMap B τ := by
  rfl

lemma formal_impl {C : Context} (B : Bead C) (z τ) :
    B.formal z τ = (AlphaImpl.formalMap B τ z).coeHom := by
  rw [formal, formalMap_impl]

lemma formal_lift {C : Context} (B : Bead C) {τ} (ht : Small τ) (z) :
    B.formal (P5.Lie.Formal.lift z) τ = B.lifted z τ := by
  rw [formal_impl, AlphaImpl.lift B ht]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
