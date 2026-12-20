module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.World
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Ops
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.World
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} [C.Tensor] (W : World T C)

/-- Right action of W on grid P over scope r. -/
structure Action (r : Scope) (P : PadGrid T C) : Prop where
  left {t u F A} :
    W.On r t F A → W.Has u → Disjoint t u →
    ((W.grid u).tensorLeft ((P.grid t).X F A)).Iso (W.dom u)
      ((P.grid (t ∪ u)).freeze F A) (fun G B => P.mul t u F G A B)
  right {t u G B} :
    r.axes t → W.At u G B → Disjoint t u →
    ((P.grid t).tensorRight (W.X u G B)).Iso (W.domain r t)
      ((P.grid (t ∪ u)).freeze G B) (fun F A => P.mul t u F G A B)
  mul_unit {t F A} :
    W.On r t F A → P.mul t ∅ F ∅ A 0 = ((P.grid t).X F A).id
  assoc {t u v F G H A B D} :
    W.On r t F A → W.At u G B → W.At v H D →
    Disjoint t u → Disjoint t v → Disjoint u v →
    P.mul (t ∪ u) v (F ∪ G) H (A + B) D ⊚ P.mul t u F G A B * (W.X v H D).id =
      P.mul t (u ∪ v) F (G ∪ H) A (B + D) ⊚ ((P.grid t).X F A).id * W.mul u v G H B D

/-- World axioms. Use the self-action as `W.action`. -/
class Good [C.Linear KB] [C.Length] : Prop where
  infinite (c : Bool) : {i ∈ W.pool | W.k i = c}.Infinite
  regular {s} : W.Has s → (W.grid s).Regular (W.dom s)
  cuts {s} : W.Has s → (W.grid s).Cuts (W.dom s)
  rk {s F A} :
    W.At s F A → (W.X s F A).rk = (HMat.diagId s).capacity F.cost A
  action : W.Action W.all W.toPadGrid
  unit : W.X ∅ ∅ 0 = 1
  comm {s t F G A B} :
    W.At s F A → W.At t G B → Disjoint s t →
    W.mul t s G F B A ⊚ (W.X s F A).swap (W.X t G B) = W.mul s t F G A B


variable {W} {r : Scope} {P : PadGrid T C}
  {s t : Finset ℕ} {F G : Face} {A B : HMat ℕ}

theorem Action.on (h : W.Action r P) (hF : W.On r s F A) (hG : W.At t G B)
    (hd : Disjoint s t) :
    P.mul s t F G A B :ₒ (P.grid s).X F A * W.X t G B ⟶ (P.grid (s ∪ t)).X (F ∪ G) (A + B) :=
  (h.left hF hG.axes hd).on hG.face hG.valid

theorem Action.iso (h : W.Action r P) (hF : W.On r s F A) (hG : W.At t G B)
    (hd : Disjoint s t) : (P.mul s t F G A B).Iso :=
  (h.left hF hG.axes hd).iso hG.face hG.valid

/-! Wrappers for the good world class projections, taking W explicitly. -/

variable (W) [C.Linear KB] [C.Length] [h : W.Good]
include h

theorem infinite (c : Bool) : {i ∈ W.pool | W.k i = c}.Infinite :=
  h.infinite c

theorem regular (hs : W.Has s) : (W.grid s).Regular (W.dom s) :=
  h.regular hs

theorem cuts (hs : W.Has s) : (W.grid s).Cuts (W.dom s) :=
  h.cuts hs

theorem rk (hF : W.At s F A) :
    (W.X s F A).rk = (HMat.diagId s).capacity F.cost A :=
  h.rk hF

theorem action : W.Action W.all W.toPadGrid := h.action

theorem unit : W.X ∅ ∅ 0 = 1 := h.unit

theorem comm (hF : W.At s F A) (hG : W.At t G B) (hd : Disjoint s t) :
    W.mul t s G F B A ⊚ (W.X s F A).swap (W.X t G B) = W.mul s t F G A B :=
  h.comm hF hG hd

end OAI.NumberTheory.BSD.RADCOM.C05.World
