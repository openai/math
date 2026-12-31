module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Compose

/-! # Producing a scene -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Low Display

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
  {I M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {Dpy : Rig S a U}
  {R : Stage B} {G : Stage (a.g.brew fun _ => B)}
  {E : Stage (U.brew fun _ => B)}
  {H : Stage (U.brew fun _ => a.g.brew fun _ => B)}


structure Draft (R : Stage B) (U : UFrame I) (S : Stage (U.brew fun _ => B)) where
  frame : Frame S R U (passT B U)
  pair {d} (hd : 0 < d) {X} (p : Raw R (passT B U) d X) :
    S.door.Pair hd (frame.stitch p) (U.bsub _ d X (fun i => R.door.cut hd (p i)))

namespace Draft

variable (hc : Dpy.ambient.Clear) (g : Draft R a.g G) (h : Draft G U H)
  (e : Draft R U E)

omit [B.Central] [Wires.ExtensionKit] in
lemma proj_mul (X Y) (i : I × D.Pt) :
    ((Dpy.ambient.F.seq ((passT (a.g.brew fun _ => B) U i.1).seq (passT B a.g i.2))).mul X Y).hom =
      ((passT B U i.1).mul X Y).hom := by
  change (aid _ ≫ₐ aid _) ≫ₐ aid _ = _
  simp
  rfl

def double : Frame (H.restrict hc) R (U.prod a.g) (fun i => passT B U i.1) :=
  let F := (h.frame.seq g.frame).restrict hc
  { F with
    rectangle {d X Y} hd p q := by
      refine Eq.trans ?_ (F.rectangle hd p q)
      refine congrArg F.stitch (funext fun i => ?_)
      rw [proj_mul] }


def scene : Scene Dpy R where
  act := H.restrict hc
  ends := E
  single := e.frame
  single_pair := e.pair
  double := double hc g h
  double_pair {d} hd {X} p q := by
    let p' : Raw G (passT _ U) d (Dpy.ambient.F X) :=
      fun i => g.frame.stitch (fun z => p (i,z))
    have t := h.pair hd p'
    have k i : G.door.cut hd (p' i) = _ :=
      (g.pair hd (X := passT _ U i (Dpy.ambient.F X)) (fun z => p (i,z))).cut
    simp only [k] at t
    exact ⟨fun r => (t.eq r).mpr rfl |>.symm, fun e => by
      change H.door.Pair hd _ (Dpy.ambient.sub q)
      rw [e]
      exact t⟩

end Draft
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
