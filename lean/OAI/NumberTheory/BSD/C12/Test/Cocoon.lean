module
public import OAI.NumberTheory.BSD.C12.Test.Degree
public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.Diag.Laws

/-!
# Cocoon

Like a `Full` diagram family but only representing on the acyclic locus
of the identity rotation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck.Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
  {S : LexChart}

structure Cocoon (s : D.Screen I) (S : LexChart) (f : Facet) where
  gen : LexMod S s.B.G
  b : I → ℝ
  turn (z : f.Zs I G) : BLex.Form s.B gen
  coat : (s.decor f b).Coat (turn 1)
  form (z : f.Zs I G) (U : S.Obj) (h) : (coat.obj U h).rep.form z = (turn z).obj U

namespace Cocoon
variable (c : s.Cocoon S f)

@[implicit_reducible] def eval (z) := (c.turn z).toBLex

@[acproj] theorem eval_gen (z) : (c.eval z).gen = c.gen := rfl

theorem eval_form (z) : (c.eval z).form = c.turn z :=
  BLex.Form.toBLex_form _

theorem push_form [s.Orbits f] (z) (U) (h) :
    ((s.push f c.b z).map (c.coat.obj U h)).form = (c.turn z).obj U :=
  (s.push_form _ _).trans (c.form ..)

@[implicit_reducible]
def full (h : (c.eval 1).Exact) : s.Full S f where
  gen := c.gen
  b := c.b
  lift := c.coat.lift h

theorem full_turn (h) (z) : (c.full h).turn z = c.turn z :=
  (c.full h).lift.turn_eq_of _ (fun _ => (c.form ..).symm)

theorem full_eval (h) (z) : (c.full h).eval z = c.eval z :=
  congrArg BLex.Form.toBLex (c.full_turn h z)

theorem mass [s.Rules f] (z) (U : S.Obj) (h : (c.turn 1).Acyclic U.vb) :
    ((c.eval z).obj U).mass = (z.lim s.u).freq * ((c.eval 1).obj U).mass := by
  have m (w) : ((c.eval w).obj U).mass = ((c.coat.obj U h).rep.form w).mass := by
    rw [c.form, ← ((c.eval w).obj U).form_mass]
    exact congrArg (fun a => (a.obj U).mass) (c.eval_form w)
  rw [m, m, (c.coat.obj U h).rep_valid.form_mass]

end Cocoon

@[implicit_reducible]
def Full.cocoon (L : s.Full S f) [s.Orbits f] : s.Cocoon S f where
  gen := L.gen
  b := L.b
  turn := L.turn
  coat := {
    obj := fun U _ => L.lift.obj U
    form_obj := fun U _ => by rw [L.turn_one]; rfl
    map_allows := fun U V _ _ => L.lift.map_allows U V }
  form z U _ := (L.turn_obj z U).symm

theorem Full.cocoon_eval (L : s.Full S f) [s.Orbits f] (z) :
    L.cocoon.eval z = L.eval z := rfl

namespace Flag

variable {H : BLex S s.B} (p : s.Flag f H)

def coat : (s.decor f 0).Coat H.form where
  obj U _ := p.obj U
  form_obj U _ := p.obj_form U
  map_allows U V _ _ := p.map_allows U V

@[implicit_reducible]
def cocoon : s.Cocoon S f where
  gen := H.gen
  b := 0
  turn _ := H.form
  coat := p.coat
  form z U _ := p.form z U

def cocoonIso (z) : H.Iso (p.cocoon.eval z) := H.formIso

end Flag

end OAI.NumberTheory.BSD.Deck.Screen

namespace OAI.NumberTheory.BSD.Deck.Screen

open RankCircuits.EC

class CocoonAPI : Prop where
  flag_box {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
    {E : Geo} {u v w : Scope}
    (L : s.Full (widthChart E u) f)
    {H : BLex (widthChart E v) s.B} (flag : s.Flag f H)
    (p : FParts₂ u v w)
    (l : ∀ z, (L.eval z).Regular s.k) (h : H.Regular s.k) :
    ∃ c : s.Cocoon (widthChart E w) f,
      ∀ z, Nonempty (BLex.IsBox₂ (L.eval z) H (c.eval z))
  full_box {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
    {E : Geo} {u v w : Scope}
    (L : s.Full (widthChart E u) f)
    (R : s.Full (widthChart E v) f)
    (p : FParts₂ u v w)
    (l : ∀ z, (L.eval z).Regular s.k)
    (r : ∀ z, (R.eval z).Regular s.k) :
    ∃ K : s.Full (widthChart E w) f,
      ∀ z, Nonempty (BLex.IsBox₂ (L.eval z) (R.eval z) (K.eval z))

namespace Full
export CocoonAPI (flag_box full_box)
end Full

end OAI.NumberTheory.BSD.Deck.Screen
