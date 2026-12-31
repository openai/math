module

public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Additive full subcategories

For `P : FullSub C`, `P.cat` has objects the subtype, and strict inclusion
`P.incl`. If stable under kernels and cokernels, it inherits abelianness.
Arrows, and concrete elements where applicable, are definitionally unchanged;
it can still help to consistently denote the forgetful functor's action
by `P.incl`, to keep expressions aligned during rewriting.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

structure FullSub (C : Ac) where
  mem : C → Prop
  zero : mem 0
  add : ∀ {X Y}, mem X → mem Y → mem (bip X Y)

variable {C : Ac} {D : Ac}

namespace FullSub

variable (P : FullSub C)

instance : Membership C (FullSub C) := ⟨mem⟩

@[instance_reducible] def cat : Ac where
  Carrier := {X : C // P.mem X}
  Hom X Y := Mor X.1 Y.1
  id X := aid X.1
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := ⟨0, P.zero⟩
  id_zero := Mor.aid_zero C
  plus X Y := ⟨bip X.1 Y.1, P.add X.2 Y.2⟩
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

theorem incl_mem (X : P.cat) : P.mem (P.incl X) := X.2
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

variable [Abel C]

/-- Closed under kernels and cokernels up to isomorphism. -/
class Stable : Prop where
  hasKer : ∀ {X Y} (f : Mor X Y), P.mem X → P.mem Y →
    ∃ (K : C) (_ : P.mem K) (i : Mor K X), i.Monic ∧ ExactA i f
  hasCoker : ∀ {X Y} (f : Mor X Y), P.mem X → P.mem Y →
    ∃ (Q : C) (_ : P.mem Q) (p : Mor Y Q), p.Epic ∧ ExactA f p

theorem stable_of_chosen
    (ker : ∀ {X Y} (f : Mor X Y), P.mem X → P.mem Y → P.mem f.ker.obj)
    (coker : ∀ {X Y} (f : Mor X Y), P.mem X → P.mem Y → P.mem f.range.quot) :
    P.Stable where
  hasKer f h k := ⟨_, ker f h k, _, f.ker.incl_monic, f.exact_ker⟩
  hasCoker f h k := ⟨_, coker f h k, _, f.range.proj_epic, f.exact_range⟩

variable [P.Stable]

instance : Abel P.cat where
  model := P.restrictModel Abel.model
  good := {
    faithful := fun f g => Abel.good.faithful (P.incl.map f) (P.incl.map g)
    hasKer := by
      intro X Y f
      obtain ⟨K, h, i, hi⟩ := Stable.hasKer (P.incl.map f) X.2 Y.2
      exact ⟨⟨K, h⟩, i, hi⟩
    hasCoker := by
      intro X Y f
      obtain ⟨Q, h, p, hp⟩ := Stable.hasCoker (P.incl.map f) X.2 Y.2
      exact ⟨⟨Q, h⟩, p, hp⟩
    reflects := fun f => Abel.good.reflects (P.incl.map f)
  }

theorem incl_exact : P.incl.Exact := fun _ _ _ _ _ h => ⟨h.monic, h.exact, h.epic⟩

end FullSub

end OAI.NumberTheory.Langlands
