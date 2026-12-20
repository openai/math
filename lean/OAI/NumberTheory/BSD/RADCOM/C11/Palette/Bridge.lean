module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.StageE
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag
open scoped Quaternion

namespace Plane

variable {β : Beta} {C : Sheet} [C.Tensor] {X : C.Ob}
variable (w : Plane β X) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

abbrev frameShell : Shell C :=
  (X.word I).columnShell.free (w.chart I).Reg

abbrev frameShapes [C.Ab] : (w.frameShell I).Shapes :=
  (w.chart I).famShapes

def frameChart {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (p : I → PProbe) : Chart (w.frameShell I) ℝ :=
  (w.words.chart p).free

abbrev unaryChart (q : ℍ) : Chart (w.frameShell I) ℝ :=
  w.frameChart (StageE.unaryProbe q)

abbrev pairChart (q q' : ℍ) : Chart (w.frameShell (I ⊕ I)) ℝ :=
  w.frameChart (StageE.pairProbe q q')

abbrev PairBox := (w.frameShell I).Box (w.frameShell I) (w.frameShell (I ⊕ I))

variable {I} [C.Length] [C.Rectangle]

/-- Box for the vertical chart families, plus vanishing at zero. -/
structure BoxLaws (b : w.PairBox I) : Prop where
  boxed (q q') : (w.unaryChart I q).Boxed (w.unaryChart I q') (w.pairChart I q q') b
  split (q q') : (w.pairChart I q q').Isom (X.word (I ⊕ I)).familyBase
    (b.box (X.word I).familyBase (X.word I).familyBase) (X.wordSplit (.refl (I ⊕ I)))
  zero {A x} : (w.unaryChart I 0).Reg A x → (w.unaryChart I 0).deg A x = 0

end Plane

namespace Ferry

class Bridge : Prop where
  realize [UPTheory]
      {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear KB]
      {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
      {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
      {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
      {M : Rig F L Φ}
      {β : Beta} {X : D.G.Ob} {w : Plane β X} {P : WordOps X}
      (hP : P.Rich w.words)
      {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {e : StageE X a I} (he : e.Valid w.words P)
      {b : w.PairBox I} (hb : w.BoxLaws b)
      {p : Palette G F L (w.frameShell I) (w.frameShell (I ⊕ I))}
      (hp : p.Valid M (w.unaryChart I) (w.pairChart I) b)
      (hn : p.Neutral (X.word I).familyBase) :
    ∃ c : C12.CalBase D a I (ZSeq G ι), c.Valid M

end Ferry
end OAI.NumberTheory.BSD.RADCOM.C11
