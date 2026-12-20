module
public import OAI.NumberTheory.EllipticRank.Engine.Budget
public import OAI.NumberTheory.RankCircuits.HX.Signature

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

variable {s : AlphabetH} {a b : Target s}
variable {G : Scale} {B : Budget G s}

/-- Finite-length price calculus on all admissible guards, in residue. -/
structure Market (B : Budget G s) where
  cost : Guard s → G.R
  legalCost : Legal (fun g (_ : B.Ok g) => cost g)

  cost_empty : cost ⊥ = 0
  mono {g h} (hh : B.Ok h) : g ≤ h → cost g ≤ cost h

  null {g} (hg : B.Ok g) {a : Target s} {r : Sensor a} (hr : B.sense r)
    {d} (md : G.Mod d) : cost (g ⊔ {see r d 0}) ≤ cost g
  diff {g} (hg : B.Ok g) {a : Target s} {r : Sensor a} {d x y}
    (i : see r d x ∈ g) (j : see r d y ∈ g) : cost (g ⊔ {see r d (x-y)}) ≤ cost g
  earlier {g} (hg : B.Ok g) {a : Target s} {r : Sensor a} {d e x}
    (i : see r d x ∈ g) (me : G.Mod e) (h : e ≤ d) : cost (g ⊔ {see r e x}) ≤ cost g
  close {a : Target s} {r : Sensor a} (hr : B.sense r) {d} (hd : G.Tiny d)
    {x} (hx : B.Good x) : cost {see r 0 x} ≤ cost {see r d x}

  triangle {g h} (hg : B.Ok g) (hh : B.Ok h) {U} (i : g.On Uᶜ) :
    cost g + cost (cut U ▷ h) ≤ cost (g ⊔ h)
  separate {g h} (hg : B.Ok g) (hh : B.Ok h) {U} (i : g.On U) (j : h.On Uᶜ) :
    cost (g ⊔ h) = cost g + cost h

  move {g} (hg : B.Ok g) (f) {d} (md : G.Mod d) :
    cost (g.move f d) = cost g
  shear {g} (hg : B.Ok g) {f i : Socket s} (h : f.Apart i)
    {d} (md : G.Mod d) (hd : 0 ≤ d) :
    cost ((1 + post i d * peek f) ▷ g) ≤ cost g ∧
    cost ((1 - post i d * peek f) ▷ g) ≤ cost g

open HX

/-- Interface to HX wires, independent of prices. -/
structure Layout (B : Budget G s) (K : Sig G) where
  port : K.Wire → Target s
  eye (A) : Sensor (port A)
  sense_eye (A) : B.sense (eye A)

  route {A D} : K.Arr A D → WireMap (port A) (port D)
  safe_route {A D} (f : K.Arr A D) {k} (v : Coef k (port A)) :
    v ∈ B.pool _ _ → (route f).mapCoef v ∈ B.pool _ _

  legal_port : Legal port
  legal_eye : Legal eye
  legal_route : Legal (@route)

  route_id {A k} (v : Coef k (port A)) :
    (route (Knobs.id A)).mapCoef v = v
  route_comp {A D E} (g : K.Arr D E) (f : K.Arr A D) {k} (v : Coef k (port A)) :
    (route (g.comp f)).mapCoef v = (route g).mapCoef ((route f).mapCoef v)
  route_add {A D} (f g : K.Arr A D) {k} (v : Coef k (port A)) :
    (route (f+g)).mapCoef v = (route f).mapCoef v + (route g).mapCoef v
  route_faithful {I : NSA.Obj.{0}} [G.Small I] {W : I → K.Wire}
    (h : Legal W) {k} (v : Coef k (port (Knobs.pi W))) :
    (∀ i, (route (Knobs.eval W i)).mapCoef v = 0) → v = 0

attribute [legal] Layout.legal_port Layout.legal_eye Layout.legal_route

/-- Input sufficient for the engine. -/
structure Motor (B : Budget G s) (K : Sig G) extends Market B, Layout B K where
  wire {A D} (f : K.Arr A D) {g} (hg : B.Ok g)
    {x} (i : see (eye A) 0 x ∈ g) :
    cost (g ⊔ {see (eye D) 0 ((route f).map x)}) ≤ cost g
