module

public import OAI.NumberTheory.Langlands.AG.EStamp.StampOps
public import OAI.NumberTheory.Langlands.AG.GD.FF
public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.BundleDesc
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Fpqc descent of stamps
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space
variable {k : Type} [CommRing k] {X Y : Space k}
variable {G : GD X} {H : GD Y} {f : X ⟶ Y}

lemma GD.pairToDiscrete_ff (f : X ⟶ Y) : (pairToDiscrete f).FF := by
  intro A x y a h
  exact ⟨⟨(x,y),h.src.symm.trans h.tgt⟩, ⟨⟨rfl,rfl⟩,h.src.symm⟩,
    fun _ k => Subtype.ext (Prod.ext k.1.src k.1.tgt)⟩

lemma ELine.exists_desc (L : ELine G) (m : GD.Map G H f) (ff : m.FF) (hf : FpqcSurj f) :
    ∃ M : ELine H, Nonempty ((M.pull m).sheaf ≅ L.sheaf) := by
  have := ff.pull_isEquivalence hf
  let M := (EQC.pull m).objPreimage L.sheaf
  let i := (EQC.pull m).objObjPreimageIso L.sheaf
  have hr : M.val.IsLine :=
    hf.joint.hasRank (fun _ _ x => (L.isLine x).equiv
      (QC.appEquiv ((EQC.forget G).mapIso i.symm) x))
  exact ⟨⟨M,hr⟩, ⟨i⟩⟩

lemma EStamp.exists_desc (s : EStamp G) (m : GD.Map G H f) (ff : m.FF) (hf : FpqcSurj f) :
    ∃ t : EStamp H, (t.pull m).Same s := by
  obtain ⟨M,⟨i⟩⟩ := s.L.exists_desc m ff hf
  have := ff.pull_isEquivalence hf
  obtain ⟨e,h⟩ : ∃ e : M.sheaf ⟶ EQC.unit H, (EQC.pull m).map e = i.hom ≫ s.e :=
    (EQC.pull m).map_surjective _
  exact ⟨⟨M,e⟩,i,h.symm⟩

end OAI.NumberTheory.Langlands.AG
