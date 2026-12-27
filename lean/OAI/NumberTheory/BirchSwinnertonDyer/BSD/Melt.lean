module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior.Splice.Drop

/-!
# Spectator pins at soft precision

Change of coefficients from exact Arch to a Rail;
in particular a push of the pins condition under a `Spend`.
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Stack

open _root_.CategoryTheory CategoryTheory SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {t : T} {u : U} {v : V}
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {x : P} {y : Q} {z : R}

variable {P' Q' R' : Type*} [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
    [Preadditive P'] [Preadditive Q'] [Preadditive R']
variable {X' : Sh I T (Obj P')} {Y' : Sh J U (Obj Q')} {Z' : Sh K V (Obj R')}


variable {F : P ⥤ P'} {G : Q ⥤ Q'} {H : R ⥤ R'}
variable [F.Additive] [G.Additive] [H.Additive]
variable {τ : TMap₂ T U V} {μ : BiAdd P Q R} {ν : BiAdd P' Q' R'}
variable {S : Stack μ.day τ X Y Z} {S' : Stack ν.day τ X' Y' Z'}
variable {e : μ.Compare ν F G H}
variable {p : Txn (Obj.change F) (.id _) X X'}
variable {q : Txn (Obj.change G) (.id _) Y Y'}
variable {w : Txn (Obj.change H) (.id _) Z Z'}

/-- Section representatives compare across a square of stacks. -/
lemma Square.repIsoTo_push (h : S.Square S' p q w e.day) (d : τ t u = v)
    (r : RepAt X t x) (s : RepAt Y u y) (k : RepAt Z v z) :
    (e.app x y).hom ≫ H.map (S.repIsoTo d r s k).hom =
      (S'.repIsoTo d (r.viaTxn p) (s.viaTxn q) (k.viaTxn w)).hom := by
  have ha := (r.rel_compare s e).comp (((S.rel_repIsoTo d r s k).change H).comp (k.rel_viaTxn w))
  have hb := ((r.rel_viaTxn p).day ν (s.rel_viaTxn q)).comp
    (S'.rel_repIsoTo d (r.viaTxn p) (s.viaTxn q) (k.viaTxn w))
  cases d
  rw [appTo_rfl, Category.comp_id] at ha
  rw [appTo_rfl, ν.map_id, Category.id_comp, h.comm] at hb
  exact ha.unique hb

end BSD.P2.Stack


namespace BSD.P6.Exterior

open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log Epoch

variable {I : Type} {u : I → ℝ} {s t z : Finset ℝ}
lemma softRelabel {C : Context} (P : Rail u) {x y : C.exactCat z u}
    (r : Proj.Relabel x y) :
    (P.soft C z).map r.hom =
      ((P.pm C z).staticRelabel (r.pull (P.hard C z).fromExact)).hom :=
  (congrArg (P.pm C z).static.functor.map (r.pull_hom (P.hard C z).fromExact)).trans
    (PMBase.staticRelabel_hom _)


namespace Match

variable {C : Context} {hs : C.Zone s} {ht : C.Zone t} {hz : C.Zone z}
variable {D : SplitZone s t z}
variable {X : Stamp hs u} {Y : Stamp ht u} {Z : Stamp hz u}
variable (m : Match D X Y Z) (P : Rail u)

abbrev molten :=
  ((P.pair hz D).stack m.w).repIsoTo m.eq
    (P.lighten hs X.rep) (P.lighten ht Y.rep) (P.lighten hz Z.rep)

lemma softPush :
    ((P.softCmp hz D).app X.obj Y.obj).hom ≫ (P.soft C z).map m.iso.hom =
      (m.molten P).hom :=
  (P.pair_softSquare hz D m.w).repIsoTo_push m.eq X.rep Y.rep Z.rep

lemma molten_symm :
    ((P.kron hz D).braid (P.kron hz D.symm) _ _).hom ≫ (m.symm.molten P).hom =
      (m.molten P).hom := by
  rw [← m.softPush, ← m.symm.softPush, ← m.iso_symm, Functor.map_comp,
    ← Category.assoc, ← Category.assoc]

  refine congrArg (· ≫ _) ?_
  rw [softRelabel]
  change _ ≫ (PMBase.softKron (hz.exactKron D.symm u) (P.kron hz D.symm) _ _).hom =
    (PMBase.softKron (hz.exactKron D u) (P.kron hz D) _ _).hom ≫ _
  erw [Proj.Relabel.hom_comp, Proj.Relabel.hom_comp]
  rfl


end Match

namespace Splice

variable {e : Epoch} {hs : e.Zone s} {hz : e.Zone z} {k l : I → Docking}
variable {p : I → End e.R.W.arch}
variable {X : e.Roster hs (Bgt.basic u) k} {Z : e.Roster hz (Bgt.basic u) l}
variable (g : Splice X Z p)

lemma stitch_eq {D : SplitZone s t z} {w : D.Stitch hz u X.tray
    (((D.zoneR hz).wx u).unitTray) Z.tray}
    (hp : ∀ i a b, HEq (w.pair i (a,b)) a) :
    w = g.stitch D := by
  ext i x

  exact eq_of_heq ((hp i x.1 x.2).trans (g.pair D i x.1 x.2).symm)

lemma stitch_eq_flip {D : SplitZone s t z} {w : D.symm.Stitch hz u
    (((D.zoneR hz).wx u).unitTray) X.tray Z.tray}
    (hp : ∀ i a b, HEq (w.pair i (a,b)) b) :
    w = (g.stitch D).swap :=
  congrArg WX.Limb.QWeft.swap
    (g.stitch_eq (D := D) (w := w.swap) (fun i a b => hp i b a))

namespace Allows
variable {g} {D : SplitZone s t z} {n} (v : g.Allows D n)
variable {d h : Rise u}

abbrev hot (P : Rail u) (x : X.Gate d h) (z' : Z.Gate d h) {m : Finset Bool}
    (hm : m.Nonempty) :=
  (v.printBadge x z' hm).molten P

variable (S : Spend (Bgt.basic u))

abbrev softUnit (d : PLevel u) :=
  (v.adds.unitPM
    (S.atZone e s) (S.atZone e t) (S.atZone e z)
    (S.rail.kron hz D) X.y d).iso


lemma unit_push (d : PLevel u) :
    ((S.rail.softCmp hz D).app _ _).hom ≫ (S.rail.soft e.toContext z).map (v.unit d).hom =
      (v.softUnit S d).hom := by
  change (PMBase.softKron (hz.exactKron D u) (S.rail.kron hz D) _ _).hom ≫
    (S.rail.soft e.toContext z).map (v.adds.unit X.y d).hom = _
  erw [softRelabel, Proj.Relabel.hom_comp]
  rfl

lemma soft_pins_pass (x : X.Gate d h) (z' : Z.Gate d h) :
    Tacks (S.rail.tensor hz D)
      ((S.rail.soft e.toContext s).map (X.ready.pin x))
      ((S.rail.soft e.toContext z).map (Z.ready.pin z'))
      (v.hot S.rail x z' Finset.univ_nonempty).hom (v.softUnit S d).hom
      ((S.atZone e z).cut d d g.pass.hom (fun _ => g.forward.del)) := by
  rw [Precision.cut_static _ _ g.static]
  exact (v.pins_pass x z').push (S.rail.softCmp hz D)
    ((v.printBadge x z' _).softPush S.rail) (v.unit_push S d)

end Allows
end Splice
end BSD.P6.Exterior

end OAI.NumberTheory.BirchSwinnertonDyer
