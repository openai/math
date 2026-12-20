module

public import OAI.NumberTheory.BSD.C12.Diag.Core
public import OAI.NumberTheory.BSD.Central.Deck.Env

/-!
# Neutral interval diagrams

In an environment, the neutral ultraproduct maps to the diagram category:
on an object, choose any family presenting it; this yields a diagram with
all rotations trivial. Here the definitions; functoriality (including
independence of the choice up to good identity isomorphism) in
`NeutralOps`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck.Env

open Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} (E : D.Env I) (f : Facet)

/-- Chosen representing family for a neutral ultraproduct object. -/
def nSeq (x : E.N.Obj) : I → D.A.N.Obj :=
  (E.ultra_PN.lift x).choose

def nLink (x : E.N.Obj) : E.PN.Link (E.nSeq x) x :=
  (E.ultra_PN.lift x).choose_spec.some

section
variable {X : I → D.A.N.Obj} {x : E.N.Obj} (l : E.PN.Link X x)

def clearLink : E.tr.Link (fun i => D.A.nb (X i)) (E.B.nb (E.lift.obj x)) :=
  (E.clear l).choose

theorem compat_clearLink :
    E.sqn.Compat (fun i => D.A.nG.root (X i)) (E.view.root x) l (E.clearLink l).fiber :=
  (E.clear l).choose_spec

/-- Neutral diagram from specified presentation. -/
@[implicit_reducible] def neutOf : E.toScreen.Rep f (E.view.obj x) :=
  E.toScreen.plain f (E.clearLink l) (fun _ => D.A.nb_neutral _)

theorem neutOf_bundle (z) :
    (E.neutOf f l).bundle z = E.B.nb (E.lift.obj x) := rfl

@[simp] theorem neutOf_form (z) :
    (E.neutOf f l).form z = (E.B.nb (E.lift.obj x)).form := rfl

theorem neutOf_link (z) : (E.neutOf f l).link z = E.clearLink l := rfl

theorem valid_neutOf : (E.neutOf f l).Valid 0 :=
  E.toScreen.valid_plain ..

@[simp] theorem rotate_neutOf (z) : (E.neutOf f l).rotate z = E.neutOf f l := rfl

end

variable (x : E.N.Obj)

/-- Neutral diagram, using the chosen presentation. -/
@[implicit_reducible] def neut : E.toScreen.Rep f (E.view.obj x) :=
  E.neutOf f (E.nLink x)

theorem neut_bundle (z) :
    (E.neut f x).bundle z = E.B.nb (E.lift.obj x) := rfl

@[simp] theorem neut_form (z) :
    (E.neut f x).form z = (E.B.nb (E.lift.obj x)).form := rfl

theorem neut_link (z) : (E.neut f x).link z = E.clearLink (E.nLink x) := rfl

theorem valid_neut : (E.neut f x).Valid 0 :=
  E.valid_neutOf f (E.nLink x)

@[simp] theorem rotate_neut (z) : (E.neut f x).rotate z = E.neut f x := rfl

theorem neutral_neut (z) : ((E.neut f x).bundle z).Neutral :=
  E.B.nb_neutral _

/-- Neutral decoration. -/
def badge : (E.toScreen.decor f 0).Mark (E.view.obj x) :=
  (E.valid_neut f x).mark

variable [(E.toScreen.decor f 0).Lawful]

@[simp] theorem badge_form : (E.badge f x).form = (E.B.nb (E.lift.obj x)).form :=
  (E.valid_neut f x).form_mark

theorem badge_rep_form (z) :
    (E.badge f x).rep.form z = (E.B.nb (E.lift.obj x)).form :=
  (E.valid_neut f x).form_rep_mark z

@[simp] theorem pushAs_badge (z : f.Zs I G) :
    (E.toScreen.pushAs z.scale_zero).map (E.badge f x) = E.badge f x := by
  rewrite [badge, pushAs_mark]
  exact Rep.Valid.mark_congr _ _ (E.rotate_neut ..)

end OAI.NumberTheory.BSD.Deck.Env
