module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album
public import OAI.NumberTheory.Langlands.Leaves

/-!
# The album on powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k] {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y p)

/-- Sites, lift systems and comparisons on powers. -/
def album : Album k G H where
  D P := (g.curve true).stage true P.ctx
  site _ := inferInstance
  shift f := (g.curve true).sub true f.sub
  shift_id _ := Frame.sub_id ..
  shift_comp _ _ := Frame.sub_comp ..
  X _ := g.board true true _
  U := g.powerSetup true s o
  good P := (l.powerAmple P).good
  leaf := p
  ready P := (l.powerAmple P).toReady
  move := l.setup.powerSub true o
  transport := l.powerSub

lemma chart (P) : (l.album.U P).RedChart (l.album.X P) :=
  (l.powerAmple P).redChart

lemma tight [HaveOmega k] (P) :
    (l.album.U P).ext.Tight (l.album.U P).star :=
  (l.album.U P).tight

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves
