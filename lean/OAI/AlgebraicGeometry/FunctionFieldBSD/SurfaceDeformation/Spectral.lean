module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Book
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.BookCover
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutScheme
import OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.Existence

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation

public instance : Spectral where
  realize {S d L P} b := by
    obtain ⟨T⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.TotalSpace.assemblyStepTotExists (fun _ : Unit => L)
    let u := T.coord ()
    have ru : (T.π.lineMap L).Reg u := T.reg ()
    let s := P.eval₂ T.π.rawMap u
    let i := T.space.cutι s
    suffices c : Casts L P (i ≫ T.π) (i.rawMap u) from ⟨_, _, _, c, c.cover b⟩
    constructor
    · rw [Scheme.Hom.comp_lineMap]; exact ru.pull _
    · rw [← rawMap_eval₂]
      exact (b.reg_eval₂ ru).cut.eq_zero
    · intro V x y e h
      rw [← cancel_mono i]
      rw [← Category.assoc, ← Category.assoc] at e
      rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap,
        ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap] at h
      exact T.hom_ext e (fun | () => h)
    · intro V q v reg root
      obtain ⟨a,w,h⟩ := T.universal q _ (fun _ => reg)
      have t : a.rawMap s = 0 := by rw [rawMap_eval₂, w, h]; exact root
      exact ⟨T.space.cutLift a t, (T.space.cutLift_ι_assoc a t _).trans w, by
        rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, T.space.cutLift_ι]
        exact h ()⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Deformation
