module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Factorization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tempo.Composition.Score
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Finite


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

namespace BSD.P4.Snake

open Log

namespace Theme.Recital

variable {T : Theme} {C : Context} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (Place ℚ)}

theorem quasiIsoAt (h : T.Recital C coeff cap)
    (X : Faces T.posLists ⥤ RawOver (C.inBlock ↑T.all))
    (hx : X ⋙ RawOver.forget _ = h.positive.score)
    (d : ℤ) {D : Type*} [Category* D] [Abelian D]
    (F : RawOver (C.inBlock ↑T.all) ⥤ D) [F.Additive] (i : ℤ)
    (hi : i < ↑T.L.card + d) :
    QuasiIsoAt ((F.mapHomologicalComplex _).map (restr d T.L_pos X)) i := by
  exact FiniteImpl.quasiIsoAt h X hx d F i hi

theorem factorization (h : T.Recital C coeff cap)
    (X : Faces T.posLists ⥤ RawOver (C.inBlock ↑T.all))
    (hx : X ⋙ RawOver.forget _ = h.positive.score)
    (d : ℤ) : Nonempty (Factorization d T.L_pos T.B_pos X
      (C.inBlock ↑T.AL) (C.inBlock ↑T.BA)) := by
  exact FiniteImpl.factorization h X hx d

end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
