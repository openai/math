module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.CY.BrakeTwo.Double

/-!
Negating the readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {M : Type}

namespace Spindle
variable [GeneralizedBooleanAlgebra M]
  {d : Spindle K S M}

abbrev Reel.neg {w} (l : d.Reel w) : d.Reel w :=
  {l with yy := -l.yy}

abbrev Stock.neg (l : d.Stock) : d.Stock :=
  fun w => (l w).neg

lemma Press.neg {l : d.Stock} (h : d.Press l) : d.Press l.neg where
  ready := by
    obtain ⟨a,b,c,e,f,p⟩ := h.ready
    exact ⟨a,b,c,e,f,⟨p.valid,p.graft,p.white,p.threshold,p.good,p.cross⟩⟩
  axis := h.axis
  slim := h.slim
  slender := h.slender
  charge w _ _ _ t := (congrArg Neg.neg (h.charge w t)).trans (neg_add ..)
  transfer e V := (congrArg Neg.neg (h.transfer e V)).trans (mul_neg ..).symm

variable [Brew]

namespace CY
variable {w} {l : d.Reel w}

abbrev neg (z : CY l) : CY l.neg :=
  ⟨z.C,z.i,z.V,z.seed,z.Γ,z.L,z.spot,z.window,z.fuse⟩

lemma Valid.neg {z : CY l} (v : z.Valid) : z.neg.Valid :=
  ⟨v.include_exact,v.full_i,v.faithful_i,v.exact_Γ,v.exact_L,v.opens,v.rent⟩

lemma brakeTwo {z : CY l} {a : d.wr} (h : z.Brake a) (h' : z.neg.Brake a) :
    z.BrakeTwo a := by
  intro ε pos
  filter_upwards [h ε pos, h' ε pos] with r p q
  intro Z e t k f B g htri
  refine ⟨p Z e t k f B g htri, ?_⟩
  obtain ⟨b,hb,u⟩ := q Z e t k f B g htri
  exact ⟨b,hb,neg_le.mp u⟩

end CY

lemma run_both (go : BrakeLaw) (l : d.Stock) (press : d.Press l) (a : d.wr)
    (wa : Washed fun w => (l w).badge a)
    (wn : Washed fun w => (l.neg w).badge a)
    (w) (z : CY (l w)) (ok : z.Valid) :
    z.BrakeTwo a :=
  CY.brakeTwo (go d l press a wa w z ok) (go d l.neg press.neg a wn w z.neg ok.neg)

end Spindle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
