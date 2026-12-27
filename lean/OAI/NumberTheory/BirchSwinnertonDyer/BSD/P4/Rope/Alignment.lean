module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RelayClip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Recipe

/-! # Alignment with formal relay formulas -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
open Relay CategoryTheory

variable {P : Config} {C : Type*} [Category* C] [Preadditive C]
variable {X : Sys P C} {l : X.Laws}

def Config.range (P : Config) : Scale where
  lo := P.lo
  hi := P.T - 20
  horizon := P.T
  pos := lt_of_lt_of_le (by norm_num) P.min_le
  lo_le_hi := P.le_max
  hi_le := sub_le_self _ (by norm_num)

namespace Expansion
variable (F : Expansion l)

/-- The relay at working horizon. -/
@[instance_reducible] def clipped : Packet C :=
  F.packet.clip P.range F.packet_window

lemma clipped_fits : F.clipped.FitsRange P.range :=
  F.packet.clip_fits ..

end Expansion


/-- Alignment of the residual and pairing block on the clipped formal
relay with the computed matrix on smooth windows. -/
structure Script.Aligned (s : Script P) (F : Expansion l) : Prop where
  supports : s.Supports X
  residual (k n i) :
    F.probe k n i ≫ X.active k n i =
      (Recipe.residual n).eval F.clipped ≫ F.probe k n i ≫ X.zone k n i
  deltaP (n i j) :
    F.probe 0 n i ≫ X.run (s.delta .p n) i j =
      (Recipe.deltaP P.range n).atRoot F.clipped i j ≫ F.probe 0 n j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
