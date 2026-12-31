module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonCore
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic.Auto.Automation

public section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter

attribute [nc_via] Runs.up

variable {α β γ : Type*} {C : Ctx α} {D : Ctx β} {p : β → α}
variable {m : Mode}

namespace Bridges

@[nc_forward]
theorem poly {x : α → ℕ} (h : C.Poly x) (e : Ext C D p) :
    D.Poly (fun b => x (p b)) :=
  e.poly h

@[nc_forward]
theorem eventually {P : α → Prop} (h : ∀ᶠ a in C.l, P a) (e : Ext C D p) :
    ∀ᶠ b in D.l, P (p b) :=
  e.tendsto.eventually h

@[nc_forward]
theorem trans {E : Ctx γ} {q : γ → β} (e : Ext C D p) (e' : Ext D E q) :
    Ext C E (fun c => p (q c)) :=
  e.trans e'

@[nc_forward]
theorem runs [Encode γ] {x : α → γ} (h : Runs m C x) (e : Ext C D p) :
    Runs m D (fun b => x (p b)) :=
  h.lift e

@[nc_forward]
theorem polylog {x : α → ℕ} (h : Polylog C.l C.n x) (e : Ext C D p) :
    Polylog D.l D.n (fun b => x (p b)) :=
  e.polylog h

@[nc low]
theorem n (e : Ext C D p) :
    Runs m D (fun b => C.n (p b)) :=
  Runs.n.lift e

@[nc low]
theorem inp (e : Ext C D p) :
    Runs m D (fun b => C.inp (p b)) :=
  e.inp.up

@[nc low]
theorem poly_n (e : Ext C D p) :
    D.Poly (fun b => C.n (p b)) :=
  e.poly IsPoly.self

end Bridges

-- Typical usage:
example (e : Ext C D p) {x : α → ℕ} (hx : Runs .nc C x) :
    Runs m D (fun b => (x (p b), C.n (p b))) := by nc

example {x : α → ℕ → ℕ} {y : α → ℕ} {len}
    (hx : Each m C len x) (hy : Runs .nc C y) :
    Each m C len (fun a i => (y a, x a i)) := by nc

end OAI.MathematicalPhysics.NewtonianGravity.NC
