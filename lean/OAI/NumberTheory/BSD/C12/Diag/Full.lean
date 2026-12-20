module

public import OAI.NumberTheory.BSD.C12.Diag.Core
public import OAI.NumberTheory.BSD.C06.Decor.Form

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD
open Deck Screen AC AG

variable {G : PhaseGroup} {D : Deck G} {I : Type} {s : D.Screen I} {f : Facet}
variable {S : LexChart} {b c : I → ℝ} {F : LexMod S s.B.G}

namespace AC.Decor.Lift

variable (d : (s.decor f b).Lift F)

/-- Representative diagram on an object. -/
def rep (U : S.Obj) := (d.obj U).rep

theorem rep_valid (U : S.Obj) : (d.rep U).Valid b := (d.obj U).rep_valid

@[simp] theorem mark_rep (U : S.Obj) : (d.rep_valid U).mark = d.obj U :=
  (d.obj U).mark_rep

@[simp] theorem rep_form_one (U : S.Obj) : (d.rep U).form 1 = (d.obj U).form := rfl

theorem map_good (U V : S.Obj) (g : U.vb ⟶ᵥ V.vb) :
    (d.rep U).Good (d.rep V) (F.map U V g) :=
  (d.map_allows U V g).rep_good

open Classical in
/-- Form realizing a rotation (fallback to the original form). -/
def turn (z : f.Zs I G) : BLex.Form s.B F :=
  if h : ∃ m : BLex.Form s.B F, ∀ U, m.obj U = (d.rep U).form z then
    h.choose
  else d.form

@[implicit_reducible] def view (z : f.Zs I G) := (d.turn z).toBLex

@[acproj] theorem view_gen (z) : (d.view z).gen = F := rfl

theorem view_form (z) : (d.view z).form = d.turn z :=
  BLex.Form.toBLex_form _

theorem turn_eq_of {z} (m : BLex.Form s.B F)
    (hm : ∀ U, m.obj U = (d.rep U).form z) : d.turn z = m := by
  have h : ∃ n : BLex.Form s.B F, ∀ U, n.obj U = (d.rep U).form z := ⟨m, hm⟩
  rw [turn, dite_eq_left h]
  exact BLex.Form.ext fun U => (h.choose_spec U).trans (hm U).symm

theorem turn_one : d.turn 1 = d.form :=
  d.turn_eq_of _ (fun _ => rfl)

variable [s.Orbits f]

theorem turn_eq_pushAs {z : f.Zs I G} (e : z.scale b = c) :
    d.turn z = (d.push (s.pushAs e)).form :=
  d.turn_eq_of _ fun U => s.pushAs_form e (d.obj U)

theorem turn_eq_push (z : f.Zs I G) :
    d.turn z = (d.push (s.push f b z)).form :=
  d.turn_eq_pushAs rfl

theorem turn_obj (z) (U) : (d.turn z).obj U = (d.rep U).form z := by
  rw [d.turn_eq_push z]; exact s.push_form z (d.obj U)

theorem view_obj_form (z) (U) : ((d.view z).obj U).form = (d.rep U).form z :=
  (congrArg (fun m => m.obj U) (d.view_form z)).trans (d.turn_obj z U)

theorem turn_exact (z) : (d.turn z).Exact := by
  rw [d.turn_eq_push z]
  exact (d.push _).exact_form

theorem view_exact (z) : (d.view z).Exact := d.turn_exact z

@[simp] theorem pushAs_turn {z : f.Zs I G} (e : z.scale b = c) (w : f.Zs I G) :
    (d.push (s.pushAs e)).turn w = d.turn (z * w) := by
  refine BLex.Form.ext fun U => ?_
  rw [turn_obj, turn_obj]
  exact ((d.rep_valid U).rotateAs e).form_rep_mark w

@[simp] theorem pushAs_view {z : f.Zs I G} (e : z.scale b = c) (w : f.Zs I G) :
    (d.push (s.pushAs e)).view w = d.view (z * w) :=
  congrArg BLex.Form.toBLex (d.pushAs_turn e w)

end AC.Decor.Lift

namespace Deck.Screen

/-- A full (everywhere exact) diagram family. -/
structure Full (s : D.Screen I) (S : LexChart) (f : Facet) where
  gen : LexMod S s.B.G
  b : I → ℝ
  lift : (s.decor f b).Lift gen

namespace Full
variable (L : s.Full S f)

def rep (U : S.Obj) := L.lift.rep U

def turn (z) := L.lift.turn z

@[implicit_reducible] def eval (z) := L.lift.view z

theorem turn_one : L.turn 1 = L.lift.form := L.lift.turn_one

@[acproj] theorem eval_gen (z) : (L.eval z).gen = L.gen := rfl

theorem eval_form (z) : (L.eval z).form = L.turn z := L.lift.view_form z

theorem rep_valid (U) : (L.rep U).Valid L.b := L.lift.rep_valid U

@[simp] theorem mark_rep (U) : (L.rep_valid U).mark = L.lift.obj U := L.lift.mark_rep U

theorem map_good (U V : S.Obj) (g : U.vb ⟶ᵥ V.vb) :
    (L.rep U).Good (L.rep V) (L.gen.map U V g) := L.lift.map_good U V g

variable [s.Orbits f]

theorem turn_obj (z) (U) : (L.turn z).obj U = (L.rep U).form z := L.lift.turn_obj z U

theorem eval_obj_form (z) (U) : ((L.eval z).obj U).form = (L.rep U).form z :=
  L.lift.view_obj_form z U

theorem turn_exact (z) : (L.turn z).Exact := L.lift.turn_exact z
theorem eval_exact (z) : (L.eval z).Exact := L.lift.view_exact z

@[implicit_reducible] def rotate (z : f.Zs I G) : s.Full S f where
  gen := L.gen
  b := z.scale L.b
  lift := L.lift.push (s.push f L.b z)

@[acproj] theorem rotate_gen (z) : (L.rotate z).gen = L.gen := rfl
theorem rotate_b (z) : (L.rotate z).b = z.scale L.b := rfl

@[simp] theorem rotate_turn (z w) : (L.rotate z).turn w = L.turn (z * w) :=
  L.lift.pushAs_turn rfl w

@[simp] theorem rotate_eval (z w) : (L.rotate z).eval w = L.eval (z * w) :=
  congrArg BLex.Form.toBLex (L.rotate_turn z w)

theorem goodIso_rotate (z) (U) :
    ((L.rep U).rotate z).GoodIso ((L.rotate z).rep U) (.refl _) :=
  ((L.rep_valid U).rotate z).goodIso_rep

end Full

/-- A constant-through-rotations decoration. Unlike `Full`, we don't
request exactness. Used for test families. -/
structure Flag (s : D.Screen I) (f : Facet) (H : BLex S s.B) where
  obj (U : S.Obj) : (s.decor f 0).Mark (H.gen.obj U)
  form (z : f.Zs I G) (U) : (obj U).rep.form z = (H.obj U).form
  map_allows (U V : S.Obj) (g : U.vb ⟶ᵥ V.vb) :
    (obj U).Allows (obj V) (H.gen.map U V g)

namespace Flag
variable {H : BLex S s.B} (p : s.Flag f H)

theorem obj_form (U) : (p.obj U).form = (H.obj U).form := p.form 1 U

theorem pushAs_form [s.Orbits f] {z : f.Zs I G} (e : z.scale 0 = b) (U) :
    ((s.pushAs e).map (p.obj U)).form = (H.obj U).form :=
  (s.pushAs_form ..).trans (p.form z U)

theorem push_form [s.Orbits f] (z : f.Zs I G) (U) :
    ((s.push f 0 z).map (p.obj U)).form = (H.obj U).form :=
  p.pushAs_form rfl U

end Flag
end Deck.Screen
end OAI.NumberTheory.BSD
