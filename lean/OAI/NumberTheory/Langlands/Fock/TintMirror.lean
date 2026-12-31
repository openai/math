module

public import OAI.NumberTheory.Langlands.Fock.Mirror
public import OAI.NumberTheory.Langlands.Fock.Palette.Tint.TintIso
public import OAI.NumberTheory.Langlands.Fock.Portal
import OAI.NumberTheory.Langlands.SliceLift

/-!
# Action lifting

Interactions of passive generator extension with active mirror.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {V : Type} {wire : V → V → Type}
    {A B D : DGCat.{0}} {b : Palette wire B}
    {E : Ac.{0}} {X : Type} {tick : X → X → Type}
    {w : Wallpaper E wire tick} {j : E ⥤ A.Obj}
    {π : Enh B D} {m} {f : w.Move m} {M : Bia A D D}

theorem Portal.pure (p : Portal j) : (Touch.ofFunctor j).PureTest :=
  fun {_} _ {_ _} => (p.control _).tight

namespace Mirror

variable (k : Mirror b π) (q : (b.push π).Tint j f M)
    (h : ∀ x, k.lit ((M.left (j.obj x)).comp π))

/-- At one passive generator, a slice of the desired action with
compatible lift of the tint. -/
structure Pane (x : E) (F : Enh B B) where
  gentle : k.gentle F
  d : ∀ i, π.ob (F.ob (b.obj i)) ≅ M.obj (j.obj x) (π.ob (b.obj i))
  nat {i l} (a : k.steps.edge i l) :
    Through (d i) (d l)
      (π.h.map (F.h.map (k.steps.arr a))) ((M.left (j.obj x)).h.map (π.h.map (k.steps.arr a)))
  lift (i) : ∃ e : F.ob (b.obj i) ≅ b.obj (f.dest x i),
    d i ≪≫ q.hue x i = π.h.mapIso e

include h in
theorem pane (x : E) : ∃ F, Nonempty (k.Pane q x F) := by
  obtain ⟨F,g,u,l⟩ := k.lift (h x) (f.dest x)
    (fun a => b.arr (f.send (aid x) (k.steps.wireOf a))) (q.hue x)
    (fun a => by rw [DGCat.Obj.comp_h_map]; exact q.fixed x _)
  refine ⟨F,⟨g,fun i => π.h.mapIso (u i) ≪≫ (q.hue x i).symm, ?_, ?_⟩⟩
  · intro _ _ a
    exact (Through.map π.h (l a)).trans (q.fixed x _).symm
  · intro i
    exact ⟨u i, by simp⟩

namespace Pane

variable {k q} {x y : E} {F G : Enh B B} (p : k.Pane q x F) (r : k.Pane q y G)

theorem lift_at (g : x ⟶ y) (i) : ∃ a : F.ob (b.obj i) ⟶ G.ob (b.obj i),
    Through (p.d i) (r.d i) (π.h.map a)
      ((M.right (π.ob (b.obj i))).h.map (j.map g)) := by
  obtain ⟨u,h⟩ := p.lift i
  obtain ⟨v,l⟩ := r.lift i
  let t := Through.map π.h
    (Through.via u v (b.arr (f.send g (k.steps.loop i))))
  rw [← h, ← l] at t
  exact ⟨_, t.of_right (q.loop g _ (k.steps.arr_loop i))⟩

theorem arrow (g : x ⟶ y) : ∃ α : F ⟶ G, ∀ i,
    Through (p.d i) (r.d i) (π.h.map (atV α (b.obj i)))
      ((M.right (π.ob (b.obj i))).h.map (j.map g)) := by
  choose a h using p.lift_at r g
  obtain ⟨α,t⟩ := k.test_up.lift p.gentle r.gentle a (fun {i l} e => by
    apply k.faithful p.gentle r.gentle i l
    dsimp only
    rw [π.h.map_comp, π.h.map_comp]
    refine ((p.nat e).comp (h l)).unique ?_
    rw [M.swap_map]
    exact (h i).comp (r.nat e))
  exact ⟨α, fun i => by rw [t]; exact h i⟩

def change (e : G ≅ F) : k.Pane q x G where
  gentle := k.gentle_iso p.gentle e.symm
  d i := π.h.mapIso ((vert B (b.obj i)).h.mapIso e) ≪≫ p.d i
  nat a := by
    refine Through.trans (Through.map π.h ?_) (p.nat a)
    exact atV_nat e.hom (k.steps.arr a)
  lift i := by
    obtain ⟨u,t⟩ := p.lift i
    exact ⟨_ ≪≫ u, by rw [Iso.trans_assoc, t, Functor.mapIso_trans]⟩

theorem nat_link {i l} (a : k.steps.Link i l) :
    Through (p.d i) (p.d l)
      (π.h.map (F.h.map (k.steps.run a))) ((M.left (j.obj x)).h.map (π.h.map (k.steps.run a))) := by
  cases a with
  | path a => exact p.nat a
  | id =>
    have t := Through.id (p.d i)
    exact (congrArg₂ (Through (p.d i) (p.d i))
      ((congrArg π.h.map (F.h.map_id _)).trans (π.h.map_id _))
      ((congrArg (M.left (j.obj x)).h.map (π.h.map_id _)).trans
        ((M.left (j.obj x)).h.map_id _))).mpr t

end Pane

/-- The action with a vertexwise comparison. -/
structure Glass (F : Bia A B B) where
  pane : ∀ x, k.Pane q x (F.left (j.obj x))
  nat {x y : E} (g : x ⟶ y) (i) :
    Through ((pane x).d i) ((pane y).d i)
      (π.h.map ((F.right (b.obj i)).h.map (j.map g)))
      ((M.right (π.ob (b.obj i))).h.map (j.map g))

include h in
theorem glass [Stable B] [j.Additive] (portal : Portal j) :
    ∃ F, Nonempty (k.Glass q F) := by
  choose S p using k.pane q h
  let P (x) := (p x).some
  obtain ⟨F,e,t⟩ := portal.bia S b.obj π.h (fun i => j ⋙ (M.right (π.ob (b.obj i))).h)
    (fun x => (P x).d)
    (fun x y => k.test_up.noNeg (P x).gentle (P y).gentle)
    (fun x y _ _ a => k.test_up.inj (P x).gentle (P y).gentle _ _ (fun i =>
      k.faithful (P x).gentle (P y).gentle i i (a i)))
    (fun x y => (P x).arrow (P y))
  refine ⟨F, ⟨fun x => (P x).change (e x), ?_⟩⟩
  intro x y g i
  exact (t x y g i).trans (Category.assoc ..).symm

variable {k q} {F : Bia A B B} (g : k.Glass q F)

theorem Glass.through {x y : E} {i l} (u : x ⟶ y) (a : k.steps.Link i l) :
    Through ((g.pane x).d i) ((g.pane y).d l)
      (π.h.map (F.map (j.map u) (k.steps.run a)))
      (M.map (j.map u) (π.h.map (k.steps.run a))) := by
  rw [Bia.map, π.h.map_comp]
  exact (g.nat u i).comp ((g.pane y).nat_link a)

include h g in
theorem Glass.projection [Stable D] (portal : Portal j) :
    ∃ p : Projection π π F M, q.Lifts p := by
  have t : ((Touch.ofFunctor j).tensor k.steps.touch).Tight
      (F.bpost π) (M.bpre A.eta π) :=
    Touch.PureTest.reduce portal.pure fun x y => by
      change k.steps.touch.Tight ((F.bpost π).left (j.obj x)) ((M.bpre A.eta π).left (j.obj y))
      rw [F.bpost_left, M.bpre_left]
      exact k.test_down.tight (k.down (g.pane x).gentle) (h y)
  obtain ⟨e,he,d⟩ := t.rigid.link
    (fun i => cord ((g.pane i.1).d i.2).hom) (fun _ => Cord.links _) (by
      rintro ⟨x,i⟩ ⟨y,l⟩ ⟨u,a⟩
      let s := (cord (j.map u)).trip.tensor (cord (k.steps.run a)).trip
      change s.run _ ≫ₛ _ = _ ≫ₛ s.run _
      unfold s
      rw [Bia.run, Bia.run, Bia.twin_bpost, Bia.twin_bpre, DGCat.Obj.eta_route]
      exact (Cord.seq_cord ..).trans
        ((Cord.congr (g.through u a).eq).trans (Cord.seq_cord ..).symm))
  refine ⟨⟨e,he⟩, fun x i => ?_⟩
  obtain ⟨u,w⟩ := (g.pane x).lift i
  have l := congrArg (fun v => cord v.hom) w.symm
  refine ⟨cord u.hom,Cord.links u,l.trans ?_⟩
  have v := d (x,i)
  have m := (q.link x i).iso_cord
  rw [← m]
  exact (Cord.seq_cord ..).symm.trans (congrArg (· ≫ₛ _) v.symm)

variable (k q)

include h in
/-- Lift an action from tinted data. -/
theorem tint [j.Additive] [Stable B] [Stable D] (portal : Portal j) :
    ∃ F, (∀ x, k.gentle (F.left (j.obj x))) ∧ ∃ p : Projection π π F M, q.Lifts p := by
  obtain ⟨F,⟨g⟩⟩ := k.glass q h portal
  exact ⟨F, fun x => (g.pane x).gentle, Glass.projection h g portal⟩

end Mirror
end OAI.NumberTheory.Langlands.Fock
