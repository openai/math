module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Core
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Regular

/-!
# Laws on grid diagrams
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet

variable {T : Tower} {C : Sheet} (W : Grid T C) (D : GridDom)

/-- Wall & marker laws and functoriality for restrictions. -/
structure Laws [C.Linear KB] : Prop where
  wall {F} : D.Node F → (W.wall F).Laws D.toWallDom
  mark {F} : D.Node F → (W.wall F).MarkLaws (T := T) D.toWallDom D.Allows (W.mark F)
  linear {F} : D.Node F → (W.wall F).MarkLinear (T := T) D.toWallDom (W.mark F)
  res_on {F G A} :
    D.Node F → D.Node G → G.Refines F → D.Valid A →
    (W.res F G A :ₒ W.X F A ⟶ W.X G A)
  res_self {F A} :
    D.Node F → D.Valid A → W.res F F A = (W.X F A).id
  res_trans {F G H A} :
    D.Node F → D.Node G → D.Node H → G.Refines F → H.Refines G → D.Valid A →
    W.res G H A ⊚ W.res F G A = W.res F H A
  res_d {F G A} {p : Wall ℤ} :
    D.Node F → D.Node G → G.Refines F → D.Valid A → D.Step p →
    W.res F G (A + p.wt) ⊚ W.d F p A = W.d G p A ⊚ W.res F G A
  res_mark {F G A H t} :
    D.Node F → D.Node G → G.Refines F → D.Valid A → D.Allows H → t ∈ T.H H →
    W.res F G (A + H) ⊚ W.mark F H A t = W.mark G H A t ⊚ W.res F G A

/-- Laws, pencil left exactness, and behaviour at member walls and their alternates. -/
structure Regular [C.Linear KB] : Prop extends W.Laws D where
  lex {F} : D.Node F → (W.wall F).Lex D.toWallDom
  markLex {F} : D.Node F → MarkMap.Lex (T := T) (W.mark F) D.toWallDom D.Allows
  mem {F A} {p : Wall ℤ} :
    D.Node F → D.Valid A → D.Step p → p ∈ F → W.d F p A = (W.X F A).zero (W.X F (A + p.wt))
  alt {F A} {p q : Wall ℤ} :
    D.Node F → D.Valid A → D.Step p → p ∈ F → D.Step q → p.Alt q → (W.d F q A).Iso

variable {k : Kinds}

/-- Grid laws on shape `s`, with mass `m`. -/
structure IsGrid [C.Linear KB] [C.Length] (s : Shape k) (rw : Bool) (m : ℝ) : Prop
    extends W.Regular (s.dom rw) where
  cuts : W.Cuts (s.dom rw)
  rk {F A} : s.Node F → s.Valid rw A → (W.X F A).rk = m * s.cap F A

end OAI.NumberTheory.BSD.RADCOM.C05.Grid
