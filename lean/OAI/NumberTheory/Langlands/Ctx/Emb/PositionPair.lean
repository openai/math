module

public import OAI.NumberTheory.Langlands.Ctx.PositionLaws
public import OAI.NumberTheory.Langlands.Port.Tensor
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-! # Tensoring position ports -/

public section

namespace OAI.NumberTheory.Langlands.Ctx.Emb

variable {α : Type*} {C : Ac} [Tensor C] (L : α → C) {X Y Z W : Ctx α}

theorem port_pair (e : X.Emb Z) (f : Y.Emb W) :
    (e.pair f).port L = (e.port L).tensor (f.port L) := by
  let I : Iso ((X.pair Y).pair (e.split.rest.pair f.split.rest))
      ((X.pair e.split.rest).pair (Y.pair f.split.rest)) :=
    (Iso.assoc ..).trans <|
    ((Iso.refl X).pair <|
      (Iso.assoc ..).symm.trans <|
      ((Iso.braid ..).pair (.refl _)).trans (Iso.assoc ..)).trans <|
    (Iso.assoc ..).symm
  let s : (e.pair f).Split := ⟨_, I.trans (e.split.iso.pair f.split.iso), by
    rintro (i|j)
    · exact congrArg Sum.inl (e.split.spec i)
    · exact congrArg Sum.inr (f.split.spec j)⟩
  rw [port_split L s, port_split L e.split, port_split L f.split, Port.tensor_mk]
  simp only [s, I, Iso.coh_trans, Iso.coh_assoc, Iso.coh_pair, Iso.coh_refl,
    Iso.coh_symm, Iso.coh_braid]
  rfl

end OAI.NumberTheory.Langlands.Ctx.Emb
