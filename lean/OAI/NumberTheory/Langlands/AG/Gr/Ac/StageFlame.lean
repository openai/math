module

public import OAI.NumberTheory.Langlands.AG.Gr.Ac.StageRug
public import OAI.NumberTheory.Langlands.AG.Gr.StageLamp

/-! # Frame transport over torsors -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr.Ac

open Langlands
open Space QC IsTorsor

variable {k : Type} [Field k] {X Y G : Space k} [Gr G] {a : Ac G X}
    {A : CommAlgCat.{0} k} {x z : X A}
    {M : ELine a.gd} {f : X ⟶ Y} (D : Lobby f M)

@[expose] def blaze {g} (h : a.gd.Edge g x z) (u : M.val.Frame x) : M.val.Frame z :=
  ⟨(M.sheaf.actEquiv h).symm.trans u.coeffL⟩

lemma vec_blaze {g} (h : a.gd.Edge g x z) (u : M.val.Frame x) :
    (blaze h u).vec = M.sheaf.act h u.vec := rfl

private def tilt {y} (e : f.app x = y) : M.val.Frame x ≃ D.L.Frame y where
  toFun u := ⟨(D.read e).symm.trans u.coeffL⟩
  invFun u := ⟨(D.read e).trans u.coeffL⟩
  left_inv _ := Line.Frame.ext _ _ ((D.read e).symm_apply_apply _)
  right_inv _ := Line.Frame.ext _ _ ((D.read e).apply_symm_apply _)

private lemma vec_tilt {y} (e : f.app x = y) (u) :
    (tilt D e u).vec = D.read e u.vec := rfl

private def toHall (v : lamp M.val A) : lamp D.L A :=
  ⟨_,tilt D rfl v.2⟩

private lemma hall_mk {y} (e : f.app x = y) (u) :
    toHall D ⟨x,u⟩ = ⟨y,tilt D e u⟩ := by subst y; rfl

def hall : lamp M.val ⟶ lamp D.L where
  app := toHall D
  naturality := by
    rintro A B φ ⟨x,u⟩
    rw [lamp.map_mk φ rfl,hall_mk D (f.naturality φ x),hall_mk D rfl,lamp.map_mk φ rfl]
    refine congrArg (Sigma.mk _) (Line.Frame.ext _ _ ?_)
    rw [vec_tilt,Line.Frame.vec_map,Line.Frame.vec_map,vec_tilt]
    exact D.map ..

lemma square : IsPullback (lamp.base M.val) (hall D) f (lamp.base D.L) := by
  refine isPullback_of_app rfl ?_ ?_
  · rintro _ ⟨x,u⟩ ⟨_,v⟩ (rfl : x = _) e
    exact congrArg (Sigma.mk _) ((tilt D rfl).injective (lamp.mk_inj e))
  · rintro _ x ⟨y,w⟩ (rfl : _ = y)
    obtain ⟨u,rfl⟩ := (tilt D (x := x) rfl).surjective w
    exact ⟨⟨_,u⟩,rfl,rfl⟩

variable (t : a.IsTorsor f)
include t

set_option backward.isDefEq.respectTransparency.types false in
private lemma fixed (g : G A) (h : a.gd.Edge (g,x) x z) (u) :
    (hall D).app ⟨z,blaze h u⟩ = (hall D).app ⟨x,u⟩ := by
  have e : f.app z = f.app x := by rw [← h.tgt]; exact t.inv g x
  change toHall D _ = toHall D _
  rw [hall_mk D e,hall_mk D rfl]
  refine congrArg (Sigma.mk _) (Line.Frame.ext _ _ ?_)
  rw [vec_tilt,vec_tilt,vec_blaze,D.act _ _ h]


omit t in
private def rise (g : G A) (y : lamp M.val A) : lamp M.val A :=
  ⟨_,blaze (g := (g,y.1)) ⟨rfl,rfl⟩ y.2⟩

private lemma done (g : G A) (y) :
    (hall D).app (rise g y) = (hall D).app y :=
  fixed D t g ⟨rfl,rfl⟩ _

def flame : Ac G (lamp M.val) where
  act := rise
  one_act _ := (square D).app_ext (a.one_act _) (done D t _ _)
  mul_act _ _ _ := (square D).app_ext (a.mul_act ..) (by simp only [done D t])
  natural φ g y := (square D).app_ext (a.natural ..) (by
    rw [(hall D).naturality,done D t,done D t,(hall D).naturality])

lemma flame_base : (flame D t).Equivariant a (lamp.base M.val) := by
  intro _ _ _; rfl

lemma flame_torsor : (flame D t).IsTorsor (hall D) :=
  t.of_isPullback (square D) (flame_base D t) (fun _ => done D t)

lemma flame_mk (g : G A) (h : a.gd.Edge (g,x) x z) (u) :
    (flame D t).act g ⟨x,u⟩ = ⟨z,blaze h u⟩ := by obtain ⟨_,rfl⟩ := h; rfl

end OAI.NumberTheory.Langlands.AG.Gr.Ac
