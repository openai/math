module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Ambient
public import OAI.NumberTheory.BSD.C07.Rays.Together

/-!
The horizontal counterpart of liftNorth.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07.Coupled

variable [RFClosed] {S : ArithSys} {G E : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable (C : Coupled S E G cv ch κ η Y Z J)

/-- Push to lower horizontal width. -/
@[expose] def liftEast (W : Width) (c : η → ℚ) :=
  (C.H.gen.spread W (C.zwidth c)).post (C.zMap c).fiber

abbrev eastRect (_C : Coupled S E G cv ch κ η Y Z J) (c : η → ℚ) (i j : η) (p q : Dyad) (d : ℝ) :=
  horizPkt S.coord G c i p d ⊓ horizPkt S.coord G c j q d

end OAI.NumberTheory.BSD.C07.Coupled
