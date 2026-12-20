module
public import OAI.NumberTheory.BSD.C10.Twins.Device.Reach
public import OAI.NumberTheory.BSD.C10.Twins.Device.Look
public import OAI.NumberTheory.BSD.Central.Deck.PlotStory
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Vert
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Ops

/-!
# Outer reach

Given compatible realization links, we obtain the generic link for
use with the middle-layer Ledger, by filling the fourth side in
a composite square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Reach

open ShaFiniteness Stage Obj

variable {G : PhaseGroup} {A D : Deck G} {p : A.Plot D} {I : Type}
variable {s : D.Shop I} {f : s.Flashback p.story}

variable {a a' : I → A.A.N.Obj} {x x' : s.M.Obj} {y y' : s.B.G.Obj}
variable (R : Reach p a) (S : Reach p a')
variable (H : f.PM.Link a x) (H' : f.PM.Link a' x')
variable (l : s.look.Link x y) (l' : s.look.Link x' y')

def h : s.tr.G.Link (fun i => D.A.nG.obj (R.d i)) y :=
  (f.sqm.vert s.sqn).bottom R.gen l H

theorem compat : (f.sqm.vert s.sqn).Compat R.gen l H (R.h H l) :=
  (f.sqm.vert s.sqn).compat_bottom ..

theorem h_tens :
    (R.tens S).h (H.tens H') (l.tens l') = (R.h H l).tens (S.h H' l') := by
  apply ((R.tens S).compat _ _).bottom_unique
  rw [funext (R.gen_tens S)]
  exact (f.monoidal_sqm.vert s.monoidal_sqn).tens (R.compat H l) (S.compat H' l')

theorem h_copies (κ : Type) [Finite κ] :
    (R.copies κ).h (.pi (fun _ : κ => H)) (.pi (fun _ => l)) =
    Transport.Link.pi (fun _ : κ => R.h H l) := by
  apply ((R.copies κ).compat _ _).bottom_unique
  rw [funext (R.gen_copies κ)]
  exact Transport.Square.Compat.pi (fun _ : κ => R.compat H l)

variable {H H' l l'}

theorem rel_d {U : ∀ i, (a i).Cut} {u : x.Cut}
    (ht : H.relCut U u) :
    (R.h H l).relCut
      (fun i => (R.g i).fiber.cut (p.B.A.nG.cut ((R.e i).cut (U i)))) (l.cut u) :=
  ((R.compat H l).relCut ht (fun i => R.gen_cut i _)).mp rfl

theorem compat_n {n : s.N.Obj} {m : s.PN.Link R.d n}
    {j : s.old.Link x n} (k : s.view.Link n y)
    (hm : f.sqm.Compat R.joint j H m) :
    s.sqn.Compat (fun i => D.A.nG.root (R.d i)) k m (R.h H (k.comp j)) :=
  (Transport.Square.compat_vert_iff hm).mp (R.compat ..)

variable {R S} {v : ∀ i, a i ≅ₒ a' i} {e : x ≅ₒ x'}

theorem Rel.outer {u w} {d : y ≅ₒ y'} (h : R.Rel S v u w)
    (ht : H.relIso H' v e) (hr : l.relIso l' e d) :
    (R.h H l).relIso (S.h H' l') (fun i => D.A.nG.mapIso (w i)) d :=
  ((R.compat H l).relIso (S.compat H' l') ht h.gen).mp hr

variable (R)

theorem h_via {l' : s.look.Link x' y} (ht : H.relIso H' v e) (hr : l.relIso l' e (.refl _)) :
    (R.via v).h H' l' = R.h H l := by
  have q := ((R.rel_via v).outer ht hr).hom
  simp only [AddFun.mapIso_refl] at q
  exact (Transport.Link.eq_of_rel_id q).symm

end OAI.NumberTheory.BSD.C10.Reach
