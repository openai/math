module
public import OAI.NumberTheory.Langlands.Paint
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.FullStable
import OAI.NumberTheory.Langlands.DG.DGCat.Equiv
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.Sealed

public section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory

variable {A B C : DGCat.{0}}

variable [MoritaLaw] [Stable B] [Stable C]

private lemma golden (F : B ⟶ C) [F.h.IsEquivalence] (A : DGCat.{0}) [Stable A] :
    Function.Bijective (fun g : C ⟶ A => F ≫ g) := by
  have : F.rep.h.IsEquivalence := ‹F.h.IsEquivalence›
  have e := (F.rep.pre_of_isEquivalence (D := A)).isEquivalence
  let H := (F.rep.pre A).h
  constructor
  · intro f g r
    let e' : H.obj f.rep ≅ H.obj g.rep :=
      (DMap.repComp F f).symm ≪≫ eqToIso (congrArg DMap.rep r) ≪≫ DMap.repComp F g
    rw [← f.mk_rep, ← g.mk_rep, DMap.mk_eq]
    exact ⟨H.preimageIso e'⟩
  · intro f
    let x := H.objPreimage f.rep
    let i := H.objObjPreimageIso f.rep
    refine ⟨DMap.mk x, ?_⟩
    beta_reduce
    rw [← F.mk_rep, ← f.mk_rep, ← DMap.mk_comp, DMap.mk_eq]
    exact ⟨i⟩

theorem DMap.gilt (F : B ⟶ C) [F.h.IsEquivalence] : IsIso F := by
  obtain ⟨g, h⟩ := (golden F B).2 (𝟙 _)
  refine ⟨g, h, (golden F C).1 ?_⟩
  change F ≫ g ≫ F = F ≫ 𝟙 _
  change F ≫ g = _ at h
  rw [← Category.assoc, h, Category.id_comp, Category.comp_id]

theorem DMap.magnet (F : B ⟶ C) [F.h.Full] [F.h.Faithful] :
    Mono F ∧ ∀ (A : DGCat.{0}) (G : A ⟶ C),
      (∀ X, F.h.essImage (G.obj X)) → ∃ H, H ≫ F = G := by
  let p := F.h.essImage
  let J := C.ι p
  have : Stable (C.full p) := C.stable_full F.exact.stable_ess
  obtain ⟨T, f⟩ := DGCat.wrap F p (fun X => ⟨X, ⟨Iso.refl _⟩⟩)
  let e : F.h ≅ T.h ⋙ J.h :=
    eqToIso (congrArg DMap.h f.symm) ≪≫ T.hComp J.arr ≪≫ Functor.isoWhiskerLeft T.h J.hArr
  have j := (C.ι_qff p).full
  have j' := (C.ι_qff p).faithful
  have ff := CategoryTheory.Functor.Full.of_iso e
  have g := CategoryTheory.Functor.Faithful.of_iso e
  have : T.h.Full := by
    constructor
    intro X Y u
    exact ⟨_, J.h.map_injective ((T.h ⋙ J.h).map_preimage (J.h.map u))⟩
  have : T.h.Faithful := .of_comp _ J.h
  have : T.h.EssSurj := by
    constructor
    intro Y
    obtain ⟨X, ⟨i⟩⟩ := Y.property
    exact ⟨X, ⟨J.h.preimageIso ((e.app _).symm ≪≫ i)⟩⟩
  have : T.h.IsEquivalence := {}
  have := T.gilt
  constructor
  · rw [← f]
    have := C.wrap_mono p
    infer_instance
  intro A G h
  obtain ⟨L, l⟩ := DGCat.wrap G p h
  exact ⟨L ≫ inv T, by rw [← f, Category.assoc, IsIso.inv_hom_id_assoc, l]⟩

end OAI.NumberTheory.Langlands.DG
end
