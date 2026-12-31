module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedId
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Composition and restriction of based maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C D : Ac} {R S T : Arith}

namespace BasedAddMap

variable {F : AF C R.B} {G : AF C S.B} {H : AF C T.B}

/-- Composition. -/
@[instance_reducible]
def seq (m : BasedAddMap F G) (n : BasedAddMap G H) : BasedAddMap F H :=
  (m.toAddMap.seq n.toAddMap).basedC ((m.cAI.post n.c).trans n.cAI)

/-- Restrict base wires. -/
@[instance_reducible]
def restrict (m : BasedAddMap F G) (i : AF D C) : BasedAddMap (i.seq F) (i.seq G) where
  toAddMap := m.toAddMap
  iso := m.iso.pre i

variable (m : BasedAddMap F G) (n : BasedAddMap G H) (i : AF D C)

@[simp] theorem seq_toAddMap : (m.seq n).toAddMap = m.toAddMap.seq n.toAddMap := rfl

@[simp] theorem restrict_toAddMap : (m.restrict i).toAddMap = m.toAddMap := rfl

@[simp] theorem seq_ciso (X : C) :
    (m.seq n).ciso X = (n.c.iso (m.ciso X)).trans (n.ciso X) := rfl

theorem giso_hom (X : C) :
    (m.giso X).hom = (m.bundle (F.bundle X)).map (G.bundle X) (m.ciso X).hom := rfl

@[simp] theorem seq_giso (X : C) :
    (m.seq n).giso X = (n.g.iso (m.giso X)).trans (n.giso X) := by
  apply IsoA.ext
  rw [IsoA.trans_hom, AF.iso_hom, giso_hom, giso_hom, giso_hom, seq_ciso]
  dsimp only [seq_toAddMap]
  rw [← n.bundle_map, Bundle.map_seq_map, IsoA.trans_hom, AF.iso_hom]
  rw [Bundle.map, Bundle.map, AddMap.seq_bundle_iso]

@[simp] theorem seq_cut {X : C} (p : (F.bundle X).Cut) :
    (m.seq n).cut p = n.cut (m.cut p) := by
  unfold cut
  rw [seq_giso, IsoA.trans_hom, AF.iso_hom, Mor.seq_push]
  dsimp only [seq_toAddMap, AddMap.seq_g]
  rw [m.exactG.seq_sub, n.exactG.sub_push]

@[simp] theorem seq_sub {X : C} (p : Sb (F.bundle X).obj) :
    (m.seq n).sub p = n.sub (m.sub p) := by
  unfold sub
  rw [seq_ciso, IsoA.trans_hom, AF.iso_hom, Mor.seq_push]
  dsimp only [seq_toAddMap, AddMap.seq_c]
  rw [m.exactC.seq_sub, n.exactC.sub_push]

@[simp] theorem restrict_ciso (X : D) : (m.restrict i).ciso X = m.ciso (i X) := rfl

@[simp] theorem restrict_giso (X : D) : (m.restrict i).giso X = m.giso (i X) := rfl

@[simp] theorem restrict_cut {X : D} (p : ((i.seq F).bundle X).Cut) :
    (m.restrict i).cut p = m.cut (X := i X) p := rfl

@[simp] theorem restrict_sub {X : D} (p : Sb ((i.seq F).bundle X).obj) :
    (m.restrict i).sub p = m.sub (X := i X) p := rfl

variable (F)

@[simp] theorem id_toAddMap : (BasedAddMap.id F).toAddMap = (Map.id R).toAddMap := rfl

@[simp] theorem id_ciso (X : C) : (BasedAddMap.id F).ciso X = .refl (F.bundle X).obj := rfl

@[simp] theorem id_giso (X : C) : (BasedAddMap.id F).giso X = .refl (F.bundle X).gen := by
  apply IsoA.ext
  rw [giso_hom, id_ciso]
  dsimp only [id_toAddMap]
  rw [Bundle.map, Map.id_bundle_iso]
  exact (F.bundle X).map_aid

@[simp] theorem id_cut {X : C} (p : (F.bundle X).Cut) :
    (BasedAddMap.id F).cut p = p := by
  erw [cut, id_giso, IsoA.refl_hom, Mor.aid_push]
  change (AF.id _).sub p = p
  simp

@[simp] theorem id_sub {X : C} (p : Sb (F.bundle X).obj) :
    (BasedAddMap.id F).sub p = p := by
  erw [sub, id_ciso, IsoA.refl_hom, Mor.aid_push]
  change (AF.id _).sub p = p
  simp

end BasedAddMap

variable [Tensor C] {F : TFun C R.B} {G : TFun C S.B} {H : TFun C T.B}

namespace BasedTMap

variable (m : BasedTMap F G) (n : BasedTMap G H)

/-- Composition. -/
@[instance_reducible]
def seq : BasedTMap F H :=
  (m.toTMap.seq n.toTMap).basedC
    (((m.cTI.post n.cT).trans n.cTI).copyEnds (TFun.seq_assoc ..) rfl)

@[simp] theorem seq_toBasedAddMap :
    (m.seq n).toBasedAddMap = m.toBasedAddMap.seq n.toBasedAddMap := rfl

-- `toTMap` is not a parent projection (multiple inheritance).
theorem seq_toTMap : (m.seq n).toTMap = m.toTMap.seq n.toTMap := rfl

/-- Identity. -/
@[instance_reducible]
protected def id (F : TFun C R.B) : BasedTMap F F :=
  (BasedMap.id F).toBasedTMap

@[simp] theorem id_toBasedAddMap :
    (BasedTMap.id F).toBasedAddMap = BasedAddMap.id F.toAF := rfl

theorem id_toTMap :
    (BasedTMap.id F).toTMap = (Map.id R).toTMap := rfl

variable [Tensor D] (i : TFun D C)

/-- Restrict base wires. -/
@[instance_reducible]
def restrict : BasedTMap (i.seq F) (i.seq G) :=
  m.toTMap.based ((m.tiso.pre i).copyEnds (TFun.seq_assoc ..).symm rfl)

@[simp] theorem restrict_toBasedAddMap :
    (m.restrict i).toBasedAddMap = m.toBasedAddMap.restrict i.toAF := rfl

theorem restrict_toTMap : (m.restrict i).toTMap = m.toTMap := rfl

end BasedTMap

namespace BasedMap

variable (m : BasedMap F G) (n : BasedMap G H)

/-- Composition. -/
@[instance_reducible]
def seq : BasedMap F H where
  toBasedTMap := m.toBasedTMap.seq n.toBasedTMap
  rank_eq := (m.toMap.seq n.toMap).rank_eq
  deg_eq := (m.toMap.seq n.toMap).deg_eq

@[simp] theorem seq_toBasedTMap :
    (m.seq n).toBasedTMap = m.toBasedTMap.seq n.toBasedTMap := rfl

theorem seq_toMap : (m.seq n).toMap = m.toMap.seq n.toMap := rfl

@[simp] theorem id_toBasedTMap :
    (BasedMap.id F).toBasedTMap = BasedTMap.id F := rfl

theorem id_toMap : (BasedMap.id F).toMap = Map.id R := rfl

variable [Tensor D] (i : TFun D C)

/-- Restrict base wires. -/
@[instance_reducible]
def restrict : BasedMap (i.seq F) (i.seq G) where
  toBasedTMap := m.toBasedTMap.restrict i
  rank_eq := m.rank_eq
  deg_eq := m.deg_eq

@[simp] theorem restrict_toBasedTMap :
    (m.restrict i).toBasedTMap = m.toBasedTMap.restrict i := rfl

theorem restrict_toMap : (m.restrict i).toMap = m.toMap := rfl

end BasedMap

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
