module

public import OAI.NumberTheory.Langlands.Backstage
import OAI.NumberTheory.Langlands.AcBasic

public section

namespace OAI.NumberTheory.Langlands.Backstage

open scoped Ac

variable {C M : Ac} [Tensor C] {W : Backstage C M}
  {X Y Z : C}

namespace Lift

variable {A : W.Lift X} {B : W.Lift Y} {D : W.Lift Z}

lemma has_refl (A : W.Lift X) : A.Has A (.refl _) :=
  ⟨.refl _, by simp⟩

lemma Has.trans {f : IsoA X Y} {g : IsoA Y Z}
    (hf : A.Has B f) (hg : B.Has D g) : A.Has D (f.trans g) := by
  obtain ⟨f', hf'⟩ := hf
  obtain ⟨g', hg'⟩ := hg
  refine ⟨f'.trans g', ?_⟩
  rw [IsoA.trans_hom, AF.map_seq, Mor.seq_assoc, hg', ← Mor.seq_assoc, hf',
    Mor.seq_assoc, IsoA.trans_hom]

lemma Has.symm {f : IsoA X Y} (hf : A.Has B f) : B.Has A f.symm := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨g.symm, ?_⟩
  apply f.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, ← hg, ← Mor.seq_assoc, ← AF.map_seq, Mor.seq_assoc B.iso.hom]
  simp

lemma has_move (A : W.Lift X) (f : IsoA X Y) : A.Has (A.move f) f :=
  ⟨.refl _, by simp [move]⟩

lemma iso_pad (A : W.Lift X) (Y : C) :
    (A.pad Y).iso.hom = (W.over Y A.obj).hom ≫ₐ Y ◁ₐ A.iso.hom := rfl

lemma Has.pad [Abel C] [Abel M] {f : IsoA X Y} {Z' : C}
    (hf : A.Has B f) (h : W.Good) (g : IsoA Z Z') :
    (A.pad Z).Has (B.pad Z') (g.tensor f) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨W.act.iso g k, ?_⟩
  change W.see.map (W.act.map g.hom k.hom) ≫ₐ
      (W.over _ _).hom ≫ₐ Z' ◁ₐ B.iso.hom =
    ((W.over _ _).hom ≫ₐ Z ◁ₐ A.iso.hom) ≫ₐ g.hom ⊗ₐ f.hom
  rw [← Mor.seq_assoc, h.natural, Mor.seq_assoc, Mor.seq_assoc,
    tMap_seq_tMap, hk, tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]

end Lift

variable [Abel C] [Abel M]

lemma Good.has_unit (h : W.Good) (A : W.Lift X) :
    (A.pad (tUnit C)).Has A (tLUnit X) := by
  obtain ⟨e,he⟩ := h.unit A.obj
  refine ⟨e, ?_⟩
  change W.see.map e.hom ≫ₐ A.iso.hom =
    ((W.over _ _).hom ≫ₐ _ ◁ₐ A.iso.hom) ≫ₐ (tLUnit X).hom
  rw [he, Mor.seq_assoc, Mor.seq_assoc, tLUnit_nat]

lemma Good.has_assoc (h : W.Good) (X Y : C) (A : W.Lift Z) :
    (A.pad (X ⊗ₒ Y)).Has ((A.pad Y).pad X) (tAssoc X Y Z) := by
  obtain ⟨e, he⟩ := h.assoc X Y A.obj
  refine ⟨e, ?_⟩
  change W.see.map e.hom ≫ₐ (W.over _ _).hom ≫ₐ
      X ◁ₐ ((W.over _ _).hom ≫ₐ Y ◁ₐ A.iso.hom) =
    ((W.over _ _).hom ≫ₐ (X ⊗ₒ Y) ◁ₐ A.iso.hom) ≫ₐ (tAssoc X Y Z).hom
  rw [wl_seq, ← Mor.seq_assoc (W.over _ _).hom, ← Mor.seq_assoc, he, Mor.seq_assoc,
    Mor.seq_assoc, ← tAssoc_nat, tMap_aid]

end OAI.NumberTheory.Langlands.Backstage
