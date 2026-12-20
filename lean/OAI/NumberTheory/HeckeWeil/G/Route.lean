module
public import OAI.NumberTheory.HeckeWeil.G.Ops
public import OAI.NumberTheory.HeckeWeil.G.Recode

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-!
# Routing tensor expressions

An equality between expressions built from tensoring and gates
can be routinely simplified to `g ▷ᵍ x = y` with x, y free of gates.
We can then try an alternative path for g: invoking label-level
verification of equivalence.

* `route`: first task
* `reroute g`: second task
* `route_via g`: both tasks (omit g for identity)
-/

namespace Route

variable {F : Frame} {A B C D : F} {W : Web F}

/-- x takes the indicated route from y. -/
def Via (x : W A) (g : B ⟶ᵍ A) (y : W B) : Prop := x = g ▷ᵍ y

lemma raw (x : W A) : Via x (F.id A) x := (W.act_id x).symm

lemma act {x : W A} {y : W B} {g : B ⟶ᵍ A} (k : A ⟶ᵍ C) (h : Via x g y) :
    Via (k ▷ᵍ x) (g ≫ᵍ k) y := by
  unfold Via at *
  rw [h, Web.act_seq]

lemma ten {x : W A} {y : W B} {z : W C} {w : W D} {g : B ⟶ᵍ A} {k : D ⟶ᵍ C}
    (h : Via x g y) (h' : Via z k w) : Via (x ⊗ᵍ z) (g ⊠ᵍ k) (y ⊗ᵍ w) := by
  unfold Via at *
  rw [h, h', Web.act_par]

lemma start {x y : W A} {u : W B} {v : W C} {g : B ⟶ᵍ A} {k : C ⟶ᵍ A}
    (h : Via x g u) (h' : Via y k v) (p : (g ≫ᵍ k⁻¹ᵍ) ▷ᵍ u = v) : x = y := by
  unfold Via at *
  rw [h, h', ← p, Web.act_seq, Web.act_inv]

lemma changeGate {x : W A} {y : W B} {g : A ⟶ᵍ B} (k : A ⟶ᵍ B)
    (e : g = k) (h : k ▷ᵍ x = y) : g ▷ᵍ x = y :=
  e ▸ h

end Route

open Lean Meta Elab Tactic

private meta def mkRoute : Expr → MetaM Expr
  | .mdata _ x => mkRoute x
  | .app (.app f x) y => do
    if f.isAppOf ``Web.ten then
      mkAppM ``Route.ten #[← mkRoute x, ← mkRoute y]
    else if f.isAppOf ``Web.act then
      mkAppM ``Route.act #[x, ← mkRoute y]
    else mkAppM ``Route.raw #[mkApp2 f x y]
  | x => mkAppM ``Route.raw #[x]

/-- On an equality of gated tensor expressions, bring all the gates out and
combine, leaving a goal `g ▷ᵍ x = y`. Works syntactically, recognizing
`Web.act` and `Web.ten`. -/
scoped elab &"route" : tactic =>
  liftMetaTactic fun m => m.withContext do
    let goal ← instantiateMVars (← m.getType)
    let some (_, x, y) := goal.eq? | throwError "expected equality"
    m.apply (← mkAppM ``Route.start #[← mkRoute x, ← mkRoute y])

/-- Given `g ▷ᵍ x = y`, replace g by the supplied gate, checking the gate
equality by `chase_gate` (optional `using [extra_simp_lemmas]`). -/
scoped syntax &"reroute" ppSpace term (" using " "[" Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| reroute $g $[using [$args,*]]?) =>
    `(tactic|
      refine Route.changeGate $g (by chase_gate $[[$args,*]]?) ?_)

/-- `route` then `reroute` (default rerouting to the identity gate), then
try to simplify the resulting action, often closing the goal. -/
scoped syntax &"route_via" (ppSpace colGt term)?
  (" using " "[" Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| route_via $[$g]? $[using [$args,*]]?) => do
    let g ← match g with
      | some x => pure x
      | none => `(Frame.id _ _)
    `(tactic|
      (route
       reroute $g $[using [$args,*]]?
       try simp))

section
variable {F : Frame} {A B : F} {W : Web F} (g : A ⟶ᵍ B) (x : W A)

example :
    g ▷ᵍ x ⊗ᵍ x = F.swap _ _ ▷ᵍ (x ⊗ᵍ g ▷ᵍ x) := by
  route_via F.swap _ _

example :
    g ▷ᵍ x ⊗ᵍ x = (g ⊠ᵍ F.id _) ▷ᵍ (x ⊗ᵍ x) := by route_via

end

end OAI.NumberTheory.HeckeWeil.G
