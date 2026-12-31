module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.Low.Door.Tunnel

import OAI.NumberTheory.Langlands.UFrame.BlendWindow

/-! # Endpoint wash -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom

open scoped Ac
open Filter Topology Low

variable [Wires.ExtensionKit.{0,0}]

open Display

variable [Serre.Available.{0}] [Brew] [Blend]
  {I J M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D}
  {U : UFrame I} {P : Pod B D}

lemma clear_static {Dpy : Rig S a U} (h : Dpy.Holds P) : Dpy.static.Clear := by
  obtain ⟨m,n,hm⟩ := Dpy.actor.S.split
  exact Cloud.Emb.clear_of_twins h.static_central hm hm (h.static_move m) (h.static_move n)

namespace Scene

variable {Dpy : Rig S a U} {R : Stage B} (T : Scene Dpy R)

lemma full_ends : T.ends.Full := by
  intro d hd X p
  obtain ⟨q,rfl⟩ := T.single.onto p
  exact (T.single_pair hd q).on

def static (h : Dpy.Holds P) : Door.Tunnel T.ends.door T.act.door :=
  ⟨Dpy.static,clear_static h⟩

def ep (h : Dpy.Holds P) (z : a.Ends I) :
    Door.Wash T.act.door T.ends.door (.id _) where
  s := Dpy.ep z
  one := h.ep_scale z
  scalar := h.ep_scalar z
  whisk := h.ep_whisk z
  free := by
    intro _ _ p hp m n hm
    rw [← h.ep_move, ← h.ep_move]
    exact congrArg _ (hp hm)
  cover p := by
    obtain ⟨f,hf,hz⟩ := h.generator _ _ p
    exact ⟨f,hf,hz z⟩

end Scene

variable {Dpy : Rig S a U}

lemma ep_static_sub (h : Dpy.Holds P) (z : a.Ends I) {d X}
    (p : Sb ((U.brew fun _ => B).W.eval d X)) :
    (Dpy.ep z).sp (Dpy.static.sub p) = p := by
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · obtain ⟨Y,f,rfl⟩ := (U.brew fun _ => B).W.X_range_surj p
    rw [Dpy.static.sub_range,Dpy.static.arr_coeff]
    exact (h.ep_static z f d).range_le
  · rw [Sb.rk_eq, (Dpy.ep z).len_sp, h.ep_scale, one_mul, Dpy.static.sb_sub]
    exact le_rfl

lemma Scene.ep_static {R : Stage B} (T : Scene Dpy R) (h : Dpy.Holds P) (z : a.Ends I)
    {d} (hd : 0 < d) {X} (p : T.ends.Cut d X) :
    (T.ep h z).wash hd ((T.static h).wash hd p) = p := by
  obtain ⟨q,hq⟩ := T.full_ends hd p
  exact (((T.ep h z).pair ((T.static h).pair hq)).eq hq).mp (ep_static_sub h z q)

lemma ambient_static_sub (h : Dpy.Holds P) {d X}
    (p : Sb ((U.brew fun _ => B).W.eval d X)) :
    Dpy.ambient.sub (Dpy.static.sub p) = (U.tint B a.g).sub p := by
  obtain ⟨Y,f,rfl⟩ := (U.brew fun _ => B).W.X_range_surj p
  rw [Dpy.static.sub_range,Dpy.static.arr_coeff,Dpy.ambient.sub_range,Dpy.ambient.arr_coeff,
    (U.tint B a.g).sub_range,(U.tint B a.g).arr_coeff,h.ambient_static]

lemma Scene.static_stitch {R : Stage B} (T : Scene Dpy R) (h : Dpy.Holds P)
    {d} (hd : 0 < d) {X} (p : Raw R (passT B U) d X) :
    (T.static h).wash hd (T.single.stitch p) = T.double.stitch (fun i => p i.1) := by
  have hs := (T.static h).pair (T.single_pair hd p)
  refine (hs.eq (b := Dpy.static.sub _) ((T.double_pair hd _ _).mpr ?_)).mp rfl
  rw [ambient_static_sub h, U.tint_bsub]
  simp only [a.g.bdiag_sub]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
