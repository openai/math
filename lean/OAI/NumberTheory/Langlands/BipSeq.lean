module

public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ATBasic

/-! Coherence laws for binary biproduct-preservation isomorphisms. -/

public section

namespace OAI.NumberTheory.Langlands

variable {C D E : Ac}

theorem AF.seq_bipIso (F : AF C D) (G : AF D E) (X Y : C) :
    (F.seq G).bipIso X Y = (G.iso (F.bipIso X Y)).trans (G.bipIso (F X) (F Y)) := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [bipIso_hom_fst, IsoA.trans_hom, Mor.seq_assoc, bipIso_hom_fst, iso_hom,
      ← G.map_seq, bipIso_hom_fst]
    rfl
  · rw [bipIso_hom_snd, IsoA.trans_hom, Mor.seq_assoc, bipIso_hom_snd, iso_hom,
      ← G.map_seq, bipIso_hom_snd]
    rfl

theorem AF.id_bipIso (X Y : C) : (AF.id C).bipIso X Y = IsoA.refl _ := by
  apply IsoA.ext
  apply bip.ext_in
  · rw [bipIso_hom_fst, IsoA.refl_hom, Mor.aid_seq]
    rfl
  · rw [bipIso_hom_snd, IsoA.refl_hom, Mor.aid_seq]
    rfl

theorem AI.app_bip {F G : AF C D} (α : AI F G) (X Y : C) :
    (α.app (bip X Y)).trans (G.bipIso X Y) =
      (F.bipIso X Y).trans (bip.iso (α.app X) (α.app Y)) :=
  IsoA.ext (α.hom.app_bip X Y)

end OAI.NumberTheory.Langlands
