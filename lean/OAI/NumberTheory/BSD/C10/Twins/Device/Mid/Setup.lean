module

public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.C03.Strong.Ops
public import OAI.NumberTheory.BSD.C03.Strong.Flatten.Defs
public import OAI.NumberTheory.BSD.Central.Deck.Ext
public import OAI.NumberTheory.BSD.C10.Scan.Pick

/-!
# Setup for drawing and certification

Combine two limits. Ambient links needed:
a link along the inner diagonal extension gives an inner constant-family
link; this can then be combined with an outer link to give a joint ambient
link. Here we do this at the level of generic fibers, with compatibility
with arrows, cuts, tensors and powers.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C10.Mid

variable {G : PhaseGroup} {B D : Deck G} {I : Type} {u : Ultrafilter I}
variable {C : AC} [C.Tensor]

structure Setup (z : B.Ext D) (P : AC.Transport u (fun _ => D.A) C) where
  Q : AC.Transport free (fun _ => B.A) D.A
  [isLimit : Q.IsLimit]
  diag : Q.Accompanies z.F (fun _ => AC.Strong.id B.A)
  R : AC.Transport (plusJ u) (fun _ => B.A) C
  [isLimitR : R.IsLimit]
  f : P.Flatten (A := fun _ => B.A) (fun _ => Q) R

attribute [instance] Setup.isLimit Setup.isLimitR

namespace Setup

variable {z : B.Ext D} {P : AC.Transport u (fun _ => D.A) C} (p : Setup z P)

section inner
variable {a a' : B.A.G.Obj} {d d' : D.A.G.Obj}
variable (g : z.F.G.Link a d) (g' : z.F.G.Link a' d')

def row : p.Q.G.Link (fun _ => a) d :=
  p.diag.G.link (fun _ => .id a) g

@[implicit_reducible] def rowB {X : B.A.Bundle} {Y : D.A.Bundle}
    (l : z.F.Link X Y) : p.Q.Link (fun _ => X) Y :=
  p.diag.link (fun _ => .id X) l

theorem rowB_fiber {X : B.A.Bundle} {Y : D.A.Bundle} (l : z.F.Link X Y) :
    (p.rowB l).fiber = p.row l.fiber := rfl

private theorem compat : p.diag.G.Compat (fun _ => .id a) g (p.row g) :=
  p.diag.G.compat_link _ _

theorem row_tens : p.row (g.tens g') = (p.row g).tens (p.row g') := by
  have k := p.diag.monoidalG.tens (p.compat g) (p.compat g')
  rw [AddFun.Link.tens_id] at k
  exact k.link_eq

theorem row_pi (κ : Type) [Finite κ] :
    p.row (.pi (fun _ : κ => g)) = .pi (fun _ : κ => p.row g) := by
  have k := Transport.Accompanies.Compat.pi (fun _ : κ => p.compat g)
  rw [AddFun.Link.pi_id] at k
  exact k.link_eq

variable {g g'}

theorem row_relHom {v : a ⟶ₒ a'} {w : d ⟶ₒ d'} (h : g.relHom g' v w) :
    (p.row g).relHom (p.row g') (fun _ => v) w :=
  (p.compat g).relHom (p.compat g') (fun _ => AddFun.Link.id_rel_map v) h

theorem row_relCut {v : a.Cut} {w : d.Cut} (h : g.relCut v w) :
    (p.row g).relCut (fun _ => v) w :=
  (p.compat g).relCut (fun _ => AddFun.Link.id_rel_cut v) h

end inner

variable {a a' : I → B.A.G.Obj} {d d' : I → D.A.G.Obj} {y y' : C.G.Obj}
variable (g : ∀ i, z.F.G.Link (a i) (d i)) (h : P.G.Link d y)
variable (g' : ∀ i, z.F.G.Link (a' i) (d' i)) (h' : P.G.Link d' y')

def joint : p.R.G.Link (fun ij => a ij.1) y :=
  p.f.G.link (fun i => p.row (g i)) h

theorem joint_tens :
    p.joint (fun i => (g i).tens (g' i)) (h.tens h') = (p.joint g h).tens (p.joint g' h') := by
  simp only [joint, p.row_tens]
  exact p.f.monoidal.link_tens (X := fun ij => a ij.1) (X' := fun ij => a' ij.1)
    (fun i => p.row (g i)) h (fun i => p.row (g' i)) h'

theorem joint_pi (κ : Type) [Finite κ] :
    p.joint (fun i => .pi (fun _ : κ => g i)) (.pi (fun _ : κ => h)) =
      .pi (fun _ : κ => p.joint g h) := by
  simp only [joint, p.row_pi]
  exact p.f.G.link_pi (X := fun (_ : κ) ij => a ij.1) (fun _ i => p.row (g i)) (fun _ : κ => h)

variable {g g' h h'}

theorem joint_relHom {v : ∀ i, a i ⟶ₒ a' i} {w : ∀ i, d i ⟶ₒ d' i} {w' : y ⟶ₒ y'}
    (hg : ∀ i, (g i).relHom (g' i) (v i) (w i)) (hh : h.relHom h' w w') :
    (p.joint g h).relHom (p.joint g' h') (fun ij => v ij.1) w' :=
  p.f.G.relHom (X := fun ij => a ij.1) (X' := fun ij => a' ij.1)
    (f := fun ij => v ij.1) (l := fun i => p.row (g i)) (l' := fun i => p.row (g' i))
    (fun i => p.row_relHom (hg i)) hh

theorem joint_relCut {v : ∀ i, (a i).Cut} {w : y.Cut}
    (hv : h.relCut (fun i => (g i).cut (v i)) w) :
    (p.joint g h).relCut (fun ij => v ij.1) w := by
  unfold joint
  refine p.f.G.relCut ?_ hv
  intro i
  change (p.row (g i)).relCut (fun _ => v i) ((g i).cut (v i))
  exact p.row_relCut ((g i).rel_cut (v i))

end Setup
end OAI.NumberTheory.BSD.C10.Mid
