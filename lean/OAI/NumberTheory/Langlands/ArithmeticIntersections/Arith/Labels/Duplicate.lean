module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict

/-!
# Duplicating objects

Adapted from this project's `FullSub.AbelFullSub` and `FullSub.TensorFullSub`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


structure Labels (C : Ac.{0}) where
  mem : C → Type
  pick : ∀ X, mem X

namespace Labels

open CategoryTheory.Langlands

variable {C D : Ac} (P : Labels C)

@[instance_reducible] def cat : Ac where
  Carrier := Sigma P.mem
  Hom X Y := Mor X.1 Y.1
  id X := aid X.1
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := ⟨0, P.pick _⟩
  id_zero := Mor.aid_zero C
  plus X Y := ⟨bip X.1 Y.1, P.pick _⟩
  fst := bip.fst
  snd := bip.snd
  inl := bip.inl
  inr := bip.inr
  inl_fst X Y := bip.inl_fst X.1 Y.1
  inl_snd X Y := bip.inl_snd X.1 Y.1
  inr_fst X Y := bip.inr_fst X.1 Y.1
  inr_snd X Y := bip.inr_snd X.1 Y.1
  total X Y := bip.total X.1 Y.1

@[instance_reducible] def incl : AF P.cat C where
  obj X := X.1
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem incl_full : P.incl.Full := fun _ _ f => ⟨f, rfl⟩
theorem incl_faithful : P.incl.Faithful := fun _ _ _ _ h => h

def liftMor {X Y : P.cat} (f : Mor (P.incl X) (P.incl Y)) : Mor X Y := f

@[simp] theorem incl_liftMor {X Y : P.cat} (f : Mor (P.incl X) (P.incl Y)) :
    P.incl.map (P.liftMor f) = f := rfl

def liftIso {X Y : P.cat} (e : IsoA (P.incl X) (P.incl Y)) : IsoA X Y :=
  ⟨e.hom, e.inv, e.hom_inv, e.inv_hom⟩

def lift (F : AF D C) (h : ∀ X, P.mem (F X)) : AF D P.cat where
  obj X := ⟨F X, h X⟩
  map f := F.map f
  map_aid := F.map_aid
  map_seq := F.map_seq
  map_add := F.map_add

theorem lift_incl (F : AF D C) (h) : (P.lift F h).seq P.incl = F := rfl

instance [QLinear C] : QLinear P.cat where
  isIso_nsmul_aid X n h := QLinear.isIso_nsmul_aid X.1 n h

set_option backward.isDefEq.respectTransparency.types false in
def restrictModel (M : ModelA C) : ModelA P.cat where
  El X := M.El X.1
  act f := M.act (P.incl.map f)
  act_aid {X} := M.act_aid (X := X.1)
  act_seq f g := M.act_seq (P.incl.map f) (P.incl.map g)
  act_add f g := M.act_add (P.incl.map f) (P.incl.map g)

instance [Abel C] : Abel P.cat where
  model := P.restrictModel Abel.model
  good := {
    faithful := fun f g => Abel.good.faithful (P.incl.map f) (P.incl.map g)
    hasKer := by
      intro X Y f
      obtain ⟨K,i, hi⟩ := Abel.good.hasKer (P.incl.map f)
      exact ⟨⟨K,P.pick K⟩, i, hi⟩
    hasCoker := by
      intro X Y f
      obtain ⟨Q,p, hp⟩ := Abel.good.hasCoker (P.incl.map f)
      exact ⟨⟨Q,P.pick Q⟩, p, hp⟩
    reflects := fun f => Abel.good.reflects (P.incl.map f)
  }

section

variable [SemTensor C]

instance : SemTensor P.cat where
  tObj X Y := ⟨X.1 ⊗ₒ Y.1, P.pick _⟩
  tMap f g := P.incl.map f ⊗ₐ P.incl.map g
  tMap_aid X Y := tMap_aid X.1 Y.1
  tMap_seq f f' g g' :=
    tMap_seq (P.incl.map f) (P.incl.map f') (P.incl.map g) (P.incl.map g')
  add_tMap f f' g := add_tMap (P.incl.map f) (P.incl.map f') (P.incl.map g)
  tMap_add f g g' := tMap_add (P.incl.map f) (P.incl.map g) (P.incl.map g')
  tAssoc X Y Z := P.liftIso (tAssoc X.1 Y.1 Z.1)
  tAssoc_nat f g h := tAssoc_nat (P.incl.map f) (P.incl.map g) (P.incl.map h)
  tPentagon W X Y Z := tPentagon W.1 X.1 Y.1 Z.1
  tBraid X Y := P.liftIso (tBraid X.1 Y.1)
  tBraid_nat f g := tBraid_nat (P.incl.map f) (P.incl.map g)
  tSymmetry X Y := tSymmetry X.1 Y.1
  tHexagon X Y Z := tHexagon X.1 Y.1 Z.1

@[instance_reducible] def inclST : STFun P.cat C where
  toAF := P.incl
  mul _ _ := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl

def liftST [SemTensor D] (F : STFun D C) (h : ∀ X, P.mem (F X)) :
    STFun D P.cat where
  toAF := P.lift F h
  mul X Y := P.liftIso (F.mul X Y)
  mul_nat f g := F.mul_nat f g
  assoc X Y Z := F.assoc X Y Z
  braid X Y := F.braid X Y

end

variable [Tensor C]

instance : Tensor P.cat where
  tUnit := ⟨tUnit C, P.pick _⟩
  tLUnit X := P.liftIso (tLUnit X.1)
  tRUnit X := P.liftIso (tRUnit X.1)
  tLUnit_nat f := tLUnit_nat (P.incl.map f)
  tRUnit_nat f := tRUnit_nat (P.incl.map f)
  tTriangle X Y := tTriangle X.1 Y.1

@[instance_reducible] def inclT : TFun P.cat C where
  toSTFun := P.inclST
  unit := IsoA.refl _
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

def liftT [Tensor D] (F : TFun D C) (h : ∀ X, P.mem (F X)) :
    TFun D P.cat where
  toSTFun := P.liftST F h
  unit := P.liftIso F.unit
  lunit X := F.lunit X
  runit X := F.runit X

end Labels



variable {R S : Arith}

namespace Labels

variable (P : Labels R.G)

@[instance_reducible] def dup : Arith := { R with
  G := P.cat
  abelG := inferInstance
  qlinearG := inferInstance
  tensorG := inferInstance
  rank X := R.rank (P.incl X)
  ηT := P.liftT R.ηT (fun _ => P.pick _)
  exact := by
    intro X Y Z f g h
    have k := R.exact h
    exact ⟨k.monic,k.exact,k.epic⟩
  exact_leftG := by
    intro W X Y Z f g h
    have k := R.exact_leftG W.1 (f := P.incl.map f) (g := P.incl.map g) ⟨h.monic,h.exact,h.epic⟩
    exact ⟨k.monic,k.exact,k.epic⟩
  rank_exact := by
    intro X Y Z f g h
    exact R.rank_exact (f := P.incl.map f) (g := P.incl.map g) ⟨h.monic,h.exact,h.epic⟩
  rank_pos := by intro X hx; exact R.rank_pos hx
  rank_tensor := fun X Y => R.rank_tensor X.1 Y.1
}

@[instance_reducible] def down : Map P.dup R where
  c := .id _
  g := P.incl
  fiber := .refl _
  exactC := fun _ _ _ _ _ h => h
  exactG := fun _ _ _ _ _ h => ⟨h.monic,h.exact,h.epic⟩
  isBundle := by intro X b; exact ⟨b.detectInto⟩
  tc := (TFun.id _).monoidal
  tg := P.inclT.monoidal
  rank_eq _ := rfl
  deg_eq _ := rfl
  fiber_mul := by
    intro X Y
    change (R.ηT.mul X Y).hom ≫ₐ R.η.map (aid _) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (R.ηT.mul X Y).hom
    simp
  fiber_unit := by
    change R.ηT.unit.hom ≫ₐ R.η.map (aid _) ≫ₐ aid _ = aid _ ≫ₐ R.ηT.unit.hom
    simp


@[instance_reducible] def raise (m : Map S R) (t : ∀ X, P.mem (m.g X)) : Map S P.dup where
  c := m.c
  g := P.lift m.g t
  fiber := {
    app X := P.liftIso (m.fiber.app X)
    natural f := m.fiber.natural f
  }
  exactC := m.exactC
  exactG := fun _ _ _ _ _ h => let k := m.exactG h; ⟨k.monic,k.exact,k.epic⟩
  isBundle := by intro X _; exact ⟨(m.isBundle (X := X)).detectInto⟩
  tc := m.tc
  tg := (P.liftT m.gT t).monoidal
  fiber_mul := m.fiber_mul
  fiber_unit := m.fiber_unit
  rank_eq := m.rank_eq
  deg_eq := m.deg_eq

theorem raise_down (m : Map S R) (t : ∀ X, P.mem (m.g X)) :
    (P.raise m t).seq P.down = m :=
  m.seq_id

theorem down_isEquiv : P.down.IsEquiv :=
  ⟨⟨fun _ _ f => ⟨f,rfl⟩, fun _ _ _ _ h => h, fun X => ⟨X,⟨.refl X⟩⟩⟩,
    P.incl_full,P.incl_faithful, fun X => ⟨⟨X, P.pick X⟩, ⟨.refl X⟩⟩⟩

end Labels
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
