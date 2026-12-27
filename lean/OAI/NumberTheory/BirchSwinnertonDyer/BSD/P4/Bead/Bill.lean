module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chord.Slip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ChordStage

/-! # Unary stage projections -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Rect

variable {C : Context} (B : Bead C) (V : Primary)
local notation "N" => Backdrop.nominal C

/-- Height one: up to identification, stage is projection to J. -/
lemma stage_proj (e : V.height = 1) :
    ∃ i : (N).step V B.scene B.slab ≅ (B.J V).rational,
      B.stageAt V 1 e ≫ i.hom = (B.projJ V).rational := by
  exact Back.stage_proj B V e

/-- Pure height two: full D. -/
lemma stage_iso (e : V.height = 2) (w : V.obj.DRWeights 2 2) :
    IsIso (B.stageAt V 2 e) := by
  exact Back.stage_iso B V e w

/-- Even with thickness two, reading compatible with shortening. -/
lemma bill_short {a : Rect.Caps} (ha : 0 ≤ a) (h : ((N).wide V B.scene B.hi).High a) :
    B.bill V 2 a ≫ (B.shortD V).rational = B.bill V 1 a := by
  exact Back.bill_short B V ha h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
