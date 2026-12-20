module
public import OAI.NumberTheory.BSD.RADCOM.C02.Listen
public import OAI.NumberTheory.BSD.RADCOM.C02.Anchor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.HeckeWeil.Ent

variable {F : Frame} [Copies F]

/-- Template for ray anchors among specified signals. -/
structure Buoy (s : Scale) (S : Signals F) where
  r : Recode (frame s) F
  anchor (A : Reg s) : S.Var (r A)
  free (A : Reg s) : S.cost (anchor A) ≤ 0

variable {s : Scale} {S : Signals F}

abbrev Buoy.atRoom (b : Buoy s S) (m : Room S)
    (A : Reg s) : ℝ → m.W (b.r A) :=
  m.play (b.anchor A)

abbrev Buoy.Holds (b : Buoy s S) (m : Room S) : Prop :=
  AnchorLaws b.r (b.atRoom m) (0 ≤ ·)

end OAI.NumberTheory.BSD.RADCOM.C02
