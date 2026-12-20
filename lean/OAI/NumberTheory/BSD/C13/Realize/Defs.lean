module

public import OAI.NumberTheory.BSD.C13.Joint.Defs
public import OAI.NumberTheory.BSD.C13.Layout.Lamp
public import OAI.NumberTheory.BSD.C13.Realize.Tile
public import OAI.NumberTheory.BSD.C15.Mixed.Core

@[expose] public section

namespace OAI.NumberTheory.BSD.C13.Joint
open C07

variable [RFClosed]
variable {X : Case} {d : ℕ} {S : ArithSys} {G : PhaseGroup}
variable {D : Kit S X.E G (Fin d)}

def Realized (J : Joint X D) (F : BSD.Mixed.Bank X S) (dir : Fin X.a) : Prop :=
  ∀ (L : Layout X d), L.dir = dir →
  ∀ (B : Box) (w : ℝ) {H : BLex (widthChart X.E L.stage) S.A}
    (p : BLex.IsBox₂ (J.V B w) (F.aux L.refs) H),
    ∃ (T : Tiles) (P : T.Partition B G) (l : Light L.stageSplit H) (I : Inlay T l),
      l.lamp = L.lamp ∧
      (∀ n i, B.band.lower ≤ ‖(l.mesh n).point i‖^2) ∧
      ∀ n i, p.gen.IsMap p.gen (J.mask B w (P.ev n i)) (F.aux L.refs).gen.id (I.mask n i)

end OAI.NumberTheory.BSD.C13.Joint
