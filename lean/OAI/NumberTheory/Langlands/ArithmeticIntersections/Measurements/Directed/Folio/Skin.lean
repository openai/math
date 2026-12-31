module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Flag-attachment category for extended directed prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

namespace Folio

/-- Metadata on objects. -/
structure Skin (C : Ac.{0}) [Tensor C] where
  mark : C → Type
  blank : ∀ x, mark x
  unit : mark (tUnit C)
  pair : ∀ {x y}, mark x → mark y → mark (x ⊗ₒ y)

variable {C : Ac.{0}} [Tensor C]

namespace Skin

variable (S : Skin C)

/-- Objects with metadata, morphisms unchanged. Tensor with given pairing of
metadata. We don't assign metadata to *biproducts* in any particular way at
this level. -/
def cat : Ac where
  Carrier := Σ x, S.mark x
  Hom a b := Mor a.1 b.1
  id a := aid a.1
  seq := Mor.seq
  id_seq := Mor.aid_seq
  seq_id := Mor.seq_aid
  seq_assoc := Mor.seq_assoc
  add_seq := Mor.add_seq
  seq_add := Mor.seq_add
  zero := ⟨0,S.blank _⟩
  id_zero := Mor.aid_zero C
  plus a b := ⟨bip a.1 b.1,S.blank _⟩
  fst := bip.fst
  snd := bip.snd
  inl := bip.inl
  inr := bip.inr
  inl_fst _ _ := bip.inl_fst _ _
  inl_snd _ _ := bip.inl_snd _ _
  inr_fst _ _ := bip.inr_fst _ _
  inr_snd _ _ := bip.inr_snd _ _
  total _ _ := bip.total _ _

abbrev bare (x : S.cat) : C := x.1
abbrev label (x : S.cat) : S.mark (S.bare x) := x.2

abbrev strip {x y : S.cat} (f : Mor x y) : Mor x.1 y.1 := f

abbrev wrapIso {a b : S.cat} (e : IsoA a.1 b.1) : IsoA a b :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

instance : Tensor S.cat where
  tObj a b := ⟨a.1 ⊗ₒ b.1, S.pair a.2 b.2⟩
  tMap f g := S.strip f ⊗ₐ S.strip g
  tMap_aid a b := tMap_aid a.1 b.1
  tMap_seq f g h i := tMap_seq (S.strip f) (S.strip g) (S.strip h) (S.strip i)
  add_tMap f g h := add_tMap (S.strip f) (S.strip g) (S.strip h)
  tMap_add f g h := tMap_add (S.strip f) (S.strip g) (S.strip h)
  tAssoc a b c := S.wrapIso (tAssoc a.1 b.1 c.1)
  tAssoc_nat f g h := tAssoc_nat (S.strip f) (S.strip g) (S.strip h)
  tPentagon a b c d := tPentagon a.1 b.1 c.1 d.1
  tBraid a b := S.wrapIso (tBraid a.1 b.1)
  tBraid_nat f g := tBraid_nat (S.strip f) (S.strip g)
  tSymmetry a b := tSymmetry a.1 b.1
  tHexagon a b c := tHexagon a.1 b.1 c.1
  tUnit := ⟨tUnit C,S.unit⟩
  tLUnit a := S.wrapIso (tLUnit a.1)
  tRUnit a := S.wrapIso (tRUnit a.1)
  tLUnit_nat f := tLUnit_nat (S.strip f)
  tRUnit_nat f := tRUnit_nat (S.strip f)
  tTriangle a b := tTriangle a.1 b.1

/-- Forget the attachment. -/
def peel : TFun S.cat C where
  obj := S.bare
  map := S.strip
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := (TFun.id C).mul_nat (S.strip f) (S.strip g)
  assoc a b c := (TFun.id C).assoc a.1 b.1 c.1
  braid a b := (TFun.id C).braid a.1 b.1
  lunit a := (TFun.id C).lunit a.1
  runit a := (TFun.id C).runit a.1

def attach {D : Ac.{0}} [Tensor D] (F : TFun D C)
    (m : ∀ x : D, S.mark (F.obj x)) : TFun D S.cat where
  obj x := ⟨F.obj x, m x⟩
  map f := F.map f
  map_aid x := F.map_aid x
  map_seq f g := F.map_seq f g
  map_add f g := F.map_add f g
  mul x y := S.wrapIso (F.mul x y)
  unit := S.wrapIso F.unit
  mul_nat f g := F.mul_nat f g
  assoc x y z := F.assoc x y z
  braid x y := F.braid x y
  lunit x := F.lunit x
  runit x := F.runit x

end Skin

/-- A bundle model of a generic object; here abstracted as another object
with a comparison iso. -/
structure Model (x : C) where
  obj : C
  iso : IsoA obj x

namespace Model

def refl (x : C) : Model x := ⟨_, .refl x⟩

def tensor {x y : C} (u : Model x) (v : Model y) : Model (x ⊗ₒ y) :=
  ⟨_, u.iso.tensor v.iso⟩

variable {x y : C}

def atModel (u : Model x) (v : Model y) (f : Mor x y) : Mor u.obj v.obj :=
  u.iso.hom ≫ₐ f ≫ₐ v.iso.inv

theorem tensor_map {x' y' : C}
    (u : Model x) (v : Model y) (a : Model x') (b : Model y') (f : Mor x y) (g : Mor x' y') :
    (u.tensor a).atModel (v.tensor b) (f ⊗ₐ g) =
      u.atModel v f ⊗ₐ a.atModel b g := by
  unfold atModel
  rw [tMap_seq,tMap_seq]
  rfl

omit [Tensor C] in
theorem at_eq (u : Model x) (v : Model y) (f : Mor x y) (g : Mor u.obj v.obj)
    (e : u.iso.hom ≫ₐ f = g ≫ₐ v.iso.hom) : u.atModel v f = g := by
  unfold atModel
  rw [← Mor.seq_assoc, e, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

theorem assoc {z : C} (u : Model x) (v : Model y) (w : Model z) :
    ((u.tensor v).tensor w).atModel (u.tensor (v.tensor w)) (tAssoc x y z).hom =
      (tAssoc _ _ _).hom :=
  at_eq _ _ _ _ (tAssoc_nat ..)

theorem braid (u : Model x) (v : Model y) :
    (u.tensor v).atModel (v.tensor u) (tBraid x y).hom = (tBraid _ _).hom :=
  at_eq _ _ _ _ (tBraid_nat ..)

theorem left (u : Model x) :
    ((refl (tUnit C)).tensor u).atModel u (tLUnit x).hom = (tLUnit u.obj).hom :=
  at_eq _ _ _ _ (tLUnit_nat _)

theorem right (u : Model x) :
    (u.tensor (refl (tUnit C))).atModel u (tRUnit x).hom = (tRUnit u.obj).hom :=
  at_eq _ _ _ _ (tRUnit_nat _)

end Model

namespace Skin

variable (S : Skin C)

/-- Path category: attach model sequences too, paired pointwise. -/
def trail : Skin C where
  mark x := S.mark x × (ℕ → Model x)
  blank x := (S.blank x, fun _ => .refl x)
  unit := (S.unit, fun _ => .refl _)
  pair a b := (S.pair a.1 b.1, fun n => (a.2 n).tensor (b.2 n))

abbrev model (u : S.trail.cat) := u.2.2

variable (n : ℕ)

def glance : AF S.trail.cat C where
  obj u := (S.model u n).obj
  map {u v} f := (S.model u n).atModel (S.model v n) (S.trail.strip f)
  map_aid u := Model.at_eq _ _ (aid _) _ (by simp)
  map_seq {u v w} f g := by
    change (S.model u n).atModel _ (S.trail.strip f ≫ₐ S.trail.strip g) = _
    simp [Model.atModel]
  map_add {u v} f g := by
    change (S.model u n).atModel _ (S.trail.strip f + S.trail.strip g) = _
    simp [Model.atModel,Mor.add_seq,Mor.seq_add]

theorem glimpse_tensor {a b c d} (f : Mor a b) (g : Mor c d) :
    (S.glance n).map (f ⊗ₐ g) = (S.glance n).map f ⊗ₐ (S.glance n).map g :=
  Model.tensor_map (S.model a n) (S.model b n) _ _ (S.trail.strip f) (S.trail.strip g)

def sample : TFun S.trail.cat C where
  toAF := S.glance n
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by
    rw [glimpse_tensor]
    exact (TFun.id C).mul_nat _ _
  assoc a b c := by
    have e : (S.glance n).map (tAssoc a b c).hom = (tAssoc _ _ _).hom :=
      Model.assoc (S.model a n) (S.model b n) (S.model c n)
    rw [e]
    exact (TFun.id C).assoc _ _ _
  braid a b := by
    have e : (S.glance n).map (tBraid a b).hom = (tBraid _ _).hom :=
      Model.braid (S.model a n) (S.model b n)
    rw [e]
    exact (TFun.id C).braid _ _
  lunit a := by
    have e : (S.glance n).map (tLUnit a).hom = (tLUnit _).hom :=
      Model.left (S.model a n)
    rw [e]
    exact (TFun.id C).lunit _
  runit a := by
    have e : (S.glance n).map (tRUnit a).hom = (tRUnit _).hom :=
      Model.right (S.model a n)
    rw [e]
    exact (TFun.id C).runit _

end Skin
end Folio

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
