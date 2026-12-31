module

public import OAI.NumberTheory.Langlands.AG.GD.FF
public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.StampDesc
import OAI.NumberTheory.Langlands.AG.EQCDescent

/-! # Real line classes reflect through changes of presentation -/

public section
namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory Function

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y} {f : X ⟶ Y}

lemma EPicR.inj_fpqc (u : GD.Map G H f) (ff : u.FF) (h : FpqcSurj f) :
    Injective (EPicR.pull u) := by
  have := ff.pull_isEquivalence h
  have bij : Bijective (EPic.pull u) := by
    constructor
    · intro x y e
      induction x using EPic.inductionOn
      induction y using EPic.inductionOn
      rw [EPic.pull_cls,EPic.pull_cls,ELine.cls_eq_iff] at e
      exact ELine.cls_eq ((EQC.pull u).preimageIso e.some)
    · intro x
      induction x using EPic.inductionOn with
      | cls L =>
        obtain ⟨M,⟨i⟩⟩ := L.exists_desc u ff h
        exact ⟨M.cls, ELine.cls_eq i⟩
  let a := AddEquiv.ofBijective _ bij
  let b := RealCoeff.map a.symm.toAddMonoidHom
  have r : b.comp (EPicR.pull u) = .id := by
    refine RealCoeff.ext fun z => ?_
    rw [LinearMap.comp_apply,pull_of]
    exact (RealCoeff.map_of ..).trans (congrArg RealCoeff.of (a.symm_apply_apply z))
  exact LeftInverse.injective (DFunLike.congr_fun r)

end OAI.NumberTheory.Langlands.AG
