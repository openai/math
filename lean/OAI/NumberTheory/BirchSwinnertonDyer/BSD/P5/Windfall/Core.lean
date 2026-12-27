module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import Mathlib.CategoryTheory.Idempotents.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PushSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
# Two models with two price systems

A device for carrying a second projective-model lift, its comparison,
and the property of arrows that they play along.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 SharedCat _root_.CategoryTheory CategoryTheory Limits

/-- Ordinary, sharp, and comparison categories. -/
structure Store where
  O : Type 1
  S : Type 1
  T : Type 1
  [catO : Category.{0} O]
  [catS : Category.{0} S]
  [catT : Category.{0} T]
  [preO : Preadditive O]
  [preS : Preadditive S]
  [preT : Preadditive T]
  [bipS : HasFiniteBiproducts S]
  [idemS : IsIdempotentComplete S]
  rinse : O ⥤ T
  relax : S ⥤ T
  [rinseAdd : rinse.Additive]
  [relaxAdd : relax.Additive]
  [faith : relax.Faithful]

namespace Store
attribute [instance] catO catS catT preO preS preT bipS idemS rinseAdd relaxAdd faith
end Store

/-- Arrow across stores. Squares are given on the universal abelian realizations.
The `carry` field is only here for strict functoriality in special cases. -/
structure Aisle (W V : Store) where
  O : W.O ⥤ V.O
  S : W.S ⥤ V.S
  T : W.T ⥤ V.T
  [oAdd : O.Additive]
  [sAdd : S.Additive]
  [tAdd : T.Additive]
  sqO : Obj.change O ⋙ Obj.change V.rinse ≅ Obj.change W.rinse ⋙ Obj.change T
  sqS : Obj.change S ⋙ Obj.change V.relax ≅ Obj.change W.relax ⋙ Obj.change T
  carry {x : Obj W.S} {a : Obj W.O}
      (e : (Obj.change W.relax).obj x ≅ (Obj.change W.rinse).obj a) :
      (Obj.change V.relax).obj ((Obj.change S).obj x) ≅
      (Obj.change V.rinse).obj ((Obj.change O).obj a) :=
    sqS.app x ≪≫ (Obj.change T).mapIso e ≪≫ (sqO.app a).symm
  carry_eq {x : Obj W.S} {a : Obj W.O}
      (e : (Obj.change W.relax).obj x ≅ (Obj.change W.rinse).obj a) :
      carry e = sqS.app x ≪≫ (Obj.change T).mapIso e ≪≫ (sqO.app a).symm := by rfl

attribute [instance] Aisle.oAdd Aisle.sAdd Aisle.tAdd

/-! ## Single objects -/

/-- Sharp model for an object in ordinary coefficients. -/
structure Ward (W : Store) (a : Obj W.O) where
  rep : Obj W.S
  iso : (Obj.change W.relax).obj rep ≅ (Obj.change W.rinse).obj a

variable {W V : Store}

namespace Ward

variable {a b : Obj W.O} (x : Ward W a) (y : Ward W b)

@[instance_reducible] def rig : P4.Rig (Obj.change W.relax) ((Obj.change W.rinse).obj a) :=
  ⟨x.rep, x.iso⟩

/-- Run in two price systems. -/
def Match (f : a ⟶ b) (g : x.rep ⟶ y.rep) : Prop :=
  x.rig.ap y.rig g = (Obj.change W.rinse).map f

/-- The ordinary arrow admits the sharp price. -/
def Paid (f : a ⟶ b) : Prop := ∃ g, x.Match y f g

/-- The arrow admits the sharp price; at comparison level, it also
has a retraction admitting that price. -/
def PSM (f : a ⟶ b) : Prop :=
  x.rig.LSM y.rig ((Obj.change W.rinse).map f)

/-- Dually. -/
def PSE (f : a ⟶ b) : Prop :=
  x.rig.LSE y.rig ((Obj.change W.rinse).map f)

/-- Two-way price. -/
structure PIso (e : a ≅ b) : Prop where
  hom : x.Paid y e.hom
  inv : y.Paid x e.inv

abbrev Same (x x' : Ward W a) : Prop :=
  x.PIso x' (Iso.refl a)

@[instance_reducible] def hike (p : Aisle W V) : Ward V ((Obj.change p.O).obj a) :=
  ⟨(Obj.change p.S).obj x.rep, p.carry x.iso⟩

end Ward

/-! ## Sheaves -/

variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T U : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]

/-- Sharp model for the whole sheaf. -/
structure Dress (W : Store) (X : Sh I T (Obj W.O)) where
  Y : Sh I T (Obj W.S)
  link : (Sh.push (Obj.change W.relax)).obj Y ≅ (Sh.push (Obj.change W.rinse)).obj X

namespace Dress

variable {X X' : Sh I T (Obj W.O)}
variable {Z : Sh J U (Obj V.O)}
variable (u : Dress W X)

/-- Sharp model on sections. -/
@[instance_reducible] def ward (d : T) : Ward W ((Γ X).obj d) where
  rep := (Γ u.Y).obj d
  iso :=
    (Sh.Γpush (Obj.change W.relax) u.Y).app d ≪≫
    (Γiso u.link).app d ≪≫
    ((Sh.Γpush (Obj.change W.rinse) X).app d).symm

@[instance_reducible] def slot (ps : List (Cut T)) : Dress W (QSlot X ps) where
  Y := QSlot u.Y ps
  link :=
    Sh.pushSlot (Obj.change W.relax) u.Y ps ≪≫
    QSlot.mapIso ps u.link ≪≫
    (Sh.pushSlot (Obj.change W.rinse) X ps).symm

variable (v : Dress W X')

def Match {d : T} (f : Sat X X' d) (g : Sat u.Y v.Y d) : Prop :=
  (g.push (Obj.change W.relax)).append v.link.hom =
    (f.push (Obj.change W.rinse)).prepend u.link.hom

def Paid {d : T} (f : Sat X X' d) : Prop :=
  ∃ g, u.Match v f g

abbrev MatchHom (f : X ⟶ X') (g : u.Y ⟶ v.Y) : Prop :=
  u.Match v (Sat.ofNat f) (Sat.ofNat g)

abbrev PaidHom (f : X ⟶ X') : Prop :=
  u.Paid v (Sat.ofNat f)

/-- A comparison matches a sharp comparison. -/
def Coat (p : Aisle W V) (w : Dress V Z) {τ : TMap T U}
    (σ : Txn (Obj.change p.O) τ X Z) : Prop :=
  ∃ σ' : Txn (Obj.change p.S) τ u.Y w.Y, ∀ d : T,
    ((u.ward d).hike p).Match (w.ward (τ d)) (σ.app d).hom (σ'.app d).hom

end Dress

/-! ## Strict comparisons -/

structure SpanKey (C : Type*) [Category* C] where
  {a : C}
  {b : C}
  e : a ≅ b

def SpanKey.map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (s : SpanKey C) :
    SpanKey D := ⟨F.mapIso s.e⟩

namespace Aisle
section

variable {P P' Q : Type 1} [Category.{0} P] [Category.{0} P'] [Category.{0} Q]
    [Preadditive P] [Preadditive P'] [Preadditive Q]
variable {F G : P ⥤ Q} {F' G' : P' ⥤ Q}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]

def seam (h : F = G) : Obj.change F ≅ Obj.change G := by
  cases h
  exact .refl _

def across (h : F = G) (h' : F' = G') (x : Obj P) (y : Obj P')
    (e : (Obj.change G).obj x ≅ (Obj.change G').obj y) :
    (Obj.change F).obj x ≅ (Obj.change F').obj y := by
  cases h; cases h'; exact e

theorem across_eq (h : F = G) (h' : F' = G') (x : Obj P) (y : Obj P')
    (e : (Obj.change G).obj x ≅ (Obj.change G').obj y) :
    across h h' x y e = (seam h).app x ≪≫ e ≪≫ ((seam h').app y).symm := by
  cases h; cases h'
  change e = Iso.refl _ ≪≫ e ≪≫ Iso.refl _
  simp

theorem across_span (h : F = G) (h' : F' = G') (x : Obj P) (y : Obj P')
    (e : (Obj.change G).obj x ≅ (Obj.change G').obj y) :
    SpanKey.mk (across h h' x y e) = SpanKey.mk e := by
  cases h; cases h'; rfl

end

/-- Aisle from squares commuting strictly. -/
@[instance_reducible] def strict
    (O : W.O ⥤ V.O) (S : W.S ⥤ V.S) (T' : W.T ⥤ V.T)
    [O.Additive] [S.Additive] [T'.Additive]
    (o : O ⋙ V.rinse = W.rinse ⋙ T') (s : S ⋙ V.relax = W.relax ⋙ T') :
    Aisle W V where
  O := O
  S := S
  T := T'
  sqO := seam o
  sqS := seam s
  carry {x} {a} e := across s o x a ((Obj.change T').mapIso e)
  carry_eq {x} {a} e := across_eq s o x a ((Obj.change T').mapIso e)

end Aisle

namespace Ward
variable {U' : Store} {a : Obj W.O} {b : Obj V.O} {c : Obj U'.O}

def key (x : Ward W a) : SpanKey (Obj W.T) := ⟨x.iso⟩

/-- Effect of a strict aisle; depends only on `S` and `T'`.
Prefer this for tracking strict functoriality, as the actual definitional
equalities between composites can be expensive. -/
structure Routed (x : Ward W a) (y : Ward V b) (S : W.S ⥤ V.S) (T' : W.T ⥤ V.T)
    [S.Additive] [T'.Additive] : Prop where
  rep : y.rep = (Obj.change S).obj x.rep
  key : y.key = x.key.map (Obj.change T')

theorem eq_of_key {x y : Ward W a} (hr : x.rep = y.rep) (hk : x.key = y.key) : x = y := by
  rcases x with ⟨r, i⟩; rcases y with ⟨_, j⟩
  cases hr
  exact congrArg (Ward.mk r) (eq_of_heq (SpanKey.mk.inj hk).2.2)

variable {x : Ward W a} {y : Ward V b} {z : Ward U' c}
variable {G G' : W.S ⥤ V.S} {H H' : W.T ⥤ V.T} [G.Additive] [G'.Additive]
    [H.Additive] [H'.Additive]

theorem Routed.unique (h : x.Routed y G H) {y' : Ward V b} (h' : x.Routed y' G H) :
    y = y' :=
  eq_of_key (h.rep.trans h'.rep.symm) (h.key.trans h'.key.symm)

theorem Routed.via (h : x.Routed y G H) (s : G = G') (t : H = H') :
    x.Routed y G' H' := by cases s; cases t; exact h

theorem Routed.trans {J' : V.S ⥤ U'.S} {K : V.T ⥤ U'.T} [J'.Additive] [K.Additive]
    (h : x.Routed y G H) (h' : y.Routed z J' K) :
    x.Routed z (G ⋙ J') (H ⋙ K) where
  rep := h'.rep.trans (congrArg (Obj.change J').obj h.rep)
  key := h'.key.trans (congrArg (SpanKey.map (Obj.change K)) h.key)

theorem routed_strict (x : Ward W a) {F : W.O ⥤ V.O} [F.Additive]
    {o : F ⋙ V.rinse = W.rinse ⋙ H} {s : G ⋙ V.relax = W.relax ⋙ H} :
    x.Routed (x.hike (.strict F G H o s)) G H where
  rep := rfl
  key := Aisle.across_span s o x.rep a ((Obj.change H).mapIso x.iso)

end Ward

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
