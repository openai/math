module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Module functor composition -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A C D E : Ac} [Tensor A]
variable {S : ActionA C A} {T : ActionA D A} {U : ActionA E A}

namespace ModFun

/-- Compose module functors. -/
def seq (F : ModFun S T) (G : ModFun T U) : ModFun S U where
  toAF := F.toAF.seq G
  move X a := (G.move (F X) a).trans (G.iso (F.move X a))
  natural f g := by
    dsimp only [AF.seq_obj, AF.seq_map, IsoA.trans_hom, AF.iso]
    rw [← Mor.seq_assoc, G.natural, Mor.seq_assoc, ← G.map_seq, F.natural, G.map_seq,
      Mor.seq_assoc]
  assoc X a b := by
    dsimp only [AF.seq_obj, AF.seq_map, IsoA.trans_hom, AF.iso]
    have h := U.map_seq (G.move (F X) a).hom (G.map (F.move X a).hom) (aid b) (aid b)
    rw [Mor.seq_aid] at h
    rw [h, Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_assoc (U.map (G.map _) _), G.natural]
    rw [Mor.seq_assoc, ← G.map_seq, ← G.map_seq, F.assoc, G.map_seq]
    rw [← Mor.seq_assoc (G.move _ _).hom, ← Mor.seq_assoc, G.assoc, Mor.seq_assoc]
  unit X := by
    dsimp only [AF.seq_obj, AF.seq_map, IsoA.trans_hom, AF.iso]
    rw [Mor.seq_assoc, ← G.map_seq, F.unit, G.unit]

@[simp] theorem seq_toAF (F : ModFun S T) (G : ModFun T U) :
    (F.seq G).toAF = F.toAF.seq G := rfl

@[simp] theorem seq_move_hom (F : ModFun S T) (G : ModFun T U) (X a) :
    ((F.seq G).move X a).hom =
    (G.move (F X) a).hom ≫ₐ G.map (F.move X a).hom := rfl

def isoMove (F : ModFun S T) :
    BiAI (T.pre F (AF.id A)) (S.post F) :=
  ⟨F.move, F.natural⟩

end ModFun


/-- Module natural transformation compatibility.

Unbundled: avoids casts when reassociating functor composites (only
underlying functors are definitionally associative). -/
def IsModuleMap (F G : ModFun S T) (t : AT F.toAF G.toAF) : Prop :=
  ∀ X a,
    T.map (t.app X) (aid a) ≫ₐ (G.move X a).hom =
    (F.move X a).hom ≫ₐ t.app (S X a)

/-- Module natural transformation. -/
structure ModTrans (F G : ModFun S T) extends AT F.toAF G.toAF where
  natural_move : IsModuleMap F G toAT

variable {F G : ModFun S T}

instance : CoeOut (ModTrans F G) (AT F.toAF G.toAF) := ⟨ModTrans.toAT⟩

end OAI.NumberTheory.Langlands.ActionA

