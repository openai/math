module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Clear

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Change of coefficients on sheaves

Wrappers for transporting Sat arrows, given comparison isomorphisms after
coefficient change.

-/

public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat

set_option backward.isDefEq.respectTransparency false
-- Uniform hypotheses (finite linear order, ordered twist group, abelian
-- categories etc.) for this API; some individual lemmas don't need them.

variable {I T : Type*} [Finite I] [LinearOrder I]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

/-- Comparison at a coefficient change. -/
@[ext]
structure Dab (F : C ⥤ D) (X : Sh I T C) (Y : Sh I T D) where
  iso : (Sh.push F).obj X ≅ Y

namespace Dab
open Sh
variable {F : C ⥤ D} {X X' X'' : Sh I T C} {Y Y' Y'' : Sh I T D}
variable (p : Dab F X Y) (q : Dab F X' Y') (r : Dab F X'' Y'')
variable {d e : T}

def map (f : X ⟶ X') : Y ⟶ Y' :=
  p.iso.inv ≫ (push F).map f ≫ q.iso.hom

lemma map_id {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X : Sh I T C} {Y : Sh I T D} (p : Dab F X Y)
    : p.map p (𝟙 _) = 𝟙 _ := by simp [map]

lemma map_comp {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' X'' : Sh I T C} {Y Y' Y'' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y')
    (r : Dab F X'' Y'')
    (f : X ⟶ X') (g : X' ⟶ X'') :
    p.map r (f ≫ g) = p.map q f ≫ q.map r g := by simp [map]

lemma map_eq {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    p.map q f = g ↔ (push F).map f ≫ q.iso.hom = p.iso.hom ≫ g := by
  rw [← cancel_epi p.iso.hom, map, Iso.hom_inv_id_assoc]

/-- Changing coefficients on a saturated arrow. -/
def sat (f : Sat X X' d) : Sat Y Y' d :=
  ((f.push F).append q.iso.hom).prepend p.iso.inv

lemma sat_eq {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y') {d : T}
    (f : Sat X X' d) (g : Sat Y Y' d) :
    p.sat q f = g ↔ (f.push F).append q.iso.hom = g.prepend p.iso.hom := by
  constructor
  · rintro rfl
    apply Sat.ext; intros
    exact ((p.iso.app _).hom_inv_id_assoc _).symm
  · intro h
    rw [sat,h]
    apply Sat.ext; intros
    exact ((p.iso.app _).inv_hom_id_assoc _)

@[reassoc]
lemma sat_square {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y') {d : T}
    (f : Sat X X' d) (x y h) :
    (f.push F).app x y h ≫ q.iso.hom.app y =
      p.iso.hom.app x ≫ (p.sat q f).app x y h :=
  ((p.iso.app x).hom_inv_id_assoc _).symm

lemma sat_relax {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y') {d e : T}
    (f : Sat X X' d) (h : d ≤ e) :
    p.sat q (f.relax h) = (p.sat q f).relax h := by rfl

lemma sat_refines (a : Cut T) {f : Sat X X' d} {g : Sat X X' e} (h : f.Refines g a) :
    (p.sat q f).Refines (p.sat q g) a := by
  apply Sat.Refines.ctor h.le
  rw [← sat_relax, ← sat_relax, h.eq_relax]

lemma sat_id : p.sat p (.id X) = .id Y := by
  apply (sat_eq ..).mpr
  exact Sat.ext fun x y h => p.iso.hom.naturality (homOfLE (by simpa using h))

lemma sat_comp (f : Sat X X' d) (g : Sat X' X'' e) :
    p.sat r (f.comp g) = (p.sat q f).comp (q.sat r g) := by
  apply (sat_eq ..).mpr
  have : (f.comp g).push F = (f.push F).comp (g.push F) :=
    Sat.ext fun _ _ _ => by simp only [Sat.push, Sat.comp_app', Sat.map_app, Functor.map_comp]
  rw [this]
  apply Sat.ext; intros
  rw [Sat.append_app, Sat.prepend_app, Sat.comp_app', Sat.comp_app', Category.assoc,
    sat_square, sat_square_assoc]

lemma sat_append {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' X'' : Sh I T C} {Y Y' Y'' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y')
    (r : Dab F X'' Y'') {d : T}
    (f : Sat X X' d) (g : X' ⟶ X'') :
    p.sat r (f.append g) = (p.sat q f).append (q.map r g) := by
  apply Sat.ext; intros
  simp [sat,map,Sat.push]
  rfl

lemma sat_prepend {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' X'' : Sh I T C} {Y Y' Y'' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y')
    (r : Dab F X'' Y'') {d : T}
    (f : X ⟶ X') (g : Sat X' X'' d) :
    p.sat r (g.prepend f) = (q.sat r g).prepend (p.map q f) := by
  apply Sat.ext; intros
  simp [sat,map,Sat.push]
  rfl

lemma sat_ofNat (f : X ⟶ X') :
    p.sat q (.ofNat f) = .ofNat (p.map q f) := by
  unfold Sat.ofNat
  rw [sat_prepend p q, sat_id]

lemma nat_sat {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y')
    (f : Sat X X' 0) :
    (p.sat q f).nat = p.map q f.nat := by rfl

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

lemma sat_zero {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y') {d : T}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : p.sat q (0 : Sat X X' d) = 0 := by
  apply Sat.ext; intros
  simp [sat,Sat.push]

lemma sat_add {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D} (p : Dab F X Y) (q : Dab F X' Y') {d : T}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (f g : Sat X X' d) :
    p.sat q (f + g) = p.sat q f + p.sat q g := by
  apply Sat.ext; intros
  let := Functor.additive_of_preserves_binary_products F
  ext
  simp [sat,Sat.push]

/-- The transaction induced by the coefficient comparison. -/
def txn : Txn F (TMap.id T) X Y :=
  Txn.viaPush F p.iso

lemma natRel (f : X ⟶ X') :
    p.txn.NatRel q.txn f (p.map q f) :=
  Txn.natRel_viaPush ((map_eq ..).mp rfl)

lemma rel (f : Sat X X' d) :
    p.txn.Rel q.txn f (p.sat q f) :=
  Txn.rel_viaPush ((sat_eq ..).mp rfl)


variable (ps qs : List (Cut T))

/-- The canonical comparison on a slot. -/
def slot : Dab F (QSlot X ps) (QSlot Y ps) where
  iso := pushSlot F X ps ≪≫ QSlot.mapIso ps p.iso

lemma map_π :
    p.map (p.slot ps) (QSlot.π X ps) = QSlot.π Y ps := by
  apply (map_eq ..).mpr
  simp [slot]

lemma slot_unique (p' : Dab F (QSlot X ps) (QSlot Y ps))
    (h : p.map p' (QSlot.π X ps) = QSlot.π Y ps) :
    p.slot ps = p' := by
  apply Dab.ext
  apply Iso.ext
  apply (cancel_epi ((push F).map (QSlot.π X ps))).mp
  rw [(map_eq ..).mp h, (map_eq ..).mp (map_π ..)]

lemma slot_nil : p.slot [] = p :=
  slot_unique _ _ _ p.map_id

variable {ps qs}

section

open QSlot

lemma reg {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X : Sh I T C} {Y : Sh I T D} (p : Dab F X Y) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    {a : Cut T} (h : Reg X a) : Reg Y a :=
  (h.map ((Functor.whiskeringRight _ _ _).obj F)).of_iso p.iso

lemma regular {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X : Sh I T C} {Y : Sh I T D} (p : Dab F X Y) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {ps : List (Cut T)}
    (h : Regular X ps) : Regular Y ps :=
  (h.map ((Functor.whiskeringRight _ _ _).obj F)).of_iso p.iso

lemma killed {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X : Sh I T C} {Y : Sh I T D} (p : Dab F X Y) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    {a : Cut T} (h : Killed X a) : Killed Y a :=
  (h.map ((Functor.whiskeringRight _ _ _).obj F)).of_iso p.iso

include p

lemma restrict (h : Restr X ps qs) : Restr Y ps qs :=
  fun _ ha => (p.slot qs).killed (h _ ha)


lemma map_res (h : Restr X ps qs) :
    (p.slot ps).map (p.slot qs) (res X ps qs h) = res Y ps qs (p.restrict h) := by
  rw [← cancel_epi (π Y ps), π_res, ← p.map_π ps, ← map_comp, π_res, map_π]

lemma sat_descend (f : Sat (QSlot X ps) (QSlot X' ps) d)
    (h : Restr X ps qs) (h' : Restr X' ps qs) :
    (p.slot qs).sat (q.slot qs) (f.descend h h') =
      ((p.slot ps).sat (q.slot ps) f).descend (p.restrict h) (q.restrict h') := by
  have k : (f.descend h h').prepend (res X ps qs h) = f.append (res X' ps qs h') :=
    Sat.ext (f.res_descend h h')
  have k' := congrArg ((p.slot ps).sat (q.slot qs)) k

  rw [sat_prepend _ (p.slot qs), sat_append _ (q.slot ps), map_res, map_res] at k'
  symm
  exact (Sat.descend_eq_iff ..).2 fun x y h => congrArg (·.app x y h) k'


lemma sat_slot (f : Sat X X' d) (ps) :
    (p.slot ps).sat (q.slot ps) (f.qslot ps) = (p.sat q f).qslot ps := by
  have k : (f.qslot ps).prepend (π X ps) = f.append (π X' ps) :=
    Sat.ext (f.π_qslot ps)
  have k' := congrArg (p.sat (q.slot ps)) k
  rw [sat_prepend _ (p.slot ps), sat_append _ q, map_π, map_π] at k'
  apply Sat.ext; intro x y h
  apply (cancel_epi ((π Y ps).app x)).mp
  rw [Sat.π_qslot]
  exact congrArg (·.app x y h) k'

end
open QSlot

@[expose] def canon (e : (push F).obj X = Y) : Dab F X Y := ⟨eqToIso e⟩

lemma txn_canon (e : (push F).obj X = Y) :
    (canon e).txn = Txn.canon F e := by rfl

lemma iso_slot_canon {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F : C ⥤ D} {X : Sh I T C} {Y : Sh I T D} [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    (e : (push F).obj X = Y) (ps) :
    ((canon e).slot ps).iso =
      pushSlot F X ps ≪≫ eqToIso (congrArg (QSlot · ps) e) := by
  subst Y
  simp only [slot,canon,eqToIso_refl]
  have : QSlot.mapIso ps (Iso.refl ((push F).obj X)) = Iso.refl _ := by
    apply Iso.ext; simp [mapIso]
  rw [this]

lemma txn_slot_canon (e : (push F).obj X = Y) (ps) :
    ((canon e).slot ps).txn = Txn.canonSlot F e ps := by
  rw [txn, iso_slot_canon]; rfl


variable {G : D ⥤ E} {Z Z' : Sh I T E}
variable (u : Dab G Y Z) (v : Dab G Y' Z')

def trans : Dab (F ⋙ G) X Z :=
  ⟨(push G).mapIso p.iso ≪≫ u.iso⟩

lemma trans_map {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D}
    (p : Dab F X Y) (q : Dab F X' Y') [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {G : D ⥤ E} {Z Z' : Sh I T E} (u : Dab G Y Z) (v : Dab G Y' Z')
    (f : X ⟶ X') :
    (p.trans u).map (q.trans v) f = u.map v (p.map q f) := by
  simp [map,trans]
  rfl

lemma trans_sat {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] {F : C ⥤ D} {X X' : Sh I T C} {Y Y' : Sh I T D}
    (p : Dab F X Y) (q : Dab F X' Y') {d : T} [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {G : D ⥤ E} {Z Z' : Sh I T E} (u : Dab G Y Z) (v : Dab G Y' Z')
    (f : Sat X X' d) :
    (p.trans u).sat (q.trans v) f = u.sat v (p.sat q f) := by
  apply Sat.ext
  intros; ext
  simp only [sat,trans,Sat.push, Sat.prepend_app,Sat.append_app,Sat.map_app,Functor.map_comp,
    Iso.trans_inv,Iso.trans_hom, NatTrans.comp_app,Category.assoc]
  rfl

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

lemma trans_slot (ps) :
    (p.trans u).slot ps = (p.slot ps).trans (u.slot ps) := by
  apply slot_unique
  rw [trans_map, map_π, map_π]

lemma trans_txn : (p.trans u).txn = p.txn.trans u.txn :=
  Txn.viaPush_trans ..

variable (a : (push F).obj X = Y) (a' : (push F).obj X' = Y')
variable (b : (push G).obj Y = Z) (b' : (push G).obj Y' = Z')

lemma trans_canon {I T : Type*} [Finite I] [LinearOrder I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E] {F : C ⥤ D} {X : Sh I T C} {Y : Sh I T D}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {G : D ⥤ E} {Z : Sh I T E}
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (a : (push F).obj X = Y)
    (b : (push G).obj Y = Z) :
    (canon a).trans (canon b) =
      canon (F := F ⋙ G) (push_comp_eq rfl a b) := by
  subst Y Z
  apply Dab.ext
  simp [trans,canon]
  rfl

variable {H : C ⥤ E} [PreservesFiniteLimits H] [PreservesFiniteColimits H]

lemma canon_comp_slot_sat (e : H = F ⋙ G)
    (f : Sat (QSlot X ps) (QSlot X' qs) d) :
    ((canon (push_comp_eq e a b)).slot ps).sat
        ((canon (push_comp_eq e a' b')).slot qs) f =
      ((canon b).slot ps).sat ((canon b').slot qs)
        (((canon a).slot ps).sat ((canon a').slot qs) f) := by
  subst H
  rw [← trans_canon a b, ← trans_canon a' b', trans_slot, trans_slot, trans_sat]

end Dab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
