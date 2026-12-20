module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Record
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.RunOK
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Closing slot evaluations

Assume compatible evaluations of program templates on a portfolio,
realizing degrees at each probe, exact for pressure and length.
Build the Slots with visibility the rank closure of these evaluations.
Still no arithmetic realization required.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Portfolio.Record

variable {s : Kit} {Ω : Samples} {I : Type 1} [Preorder I]
    {p : Portfolio s Ω I} {G : Sheet} [G.Length]
    {Φ : s.N.Map G} (r : p.Record Φ)

def vis (C : Type) [Fintype C] (y : Φ.Link) (X : G.Cut) : Prop :=
  X ∈ closure {U | ∃ i T, (r.eval i).atWord C y T = U}

/-- Close a record, given choices of letter and horizontal degrees. -/
def slots (M : G.Ob) (h : (C : Type) → [Fintype C] →
    Φ.Link → QCol C → Deg G.Cut ℝ) : Slots Φ :=
  ⟨M, r.vis, h⟩

variable [G.Tensor] [G.Rectangle] [Φ.PP] [Φ.Sym]

/-- Inputs: slots by closure, realization before closure. -/
structure Presses (S : Slots Φ) : Prop extends r.Coherent S.M where
  vis_eq : S.Vis = r.vis
  rk : S.M.rk = 1
  len {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
      (a : D ↪ C) (i) (y : Φ.Link) (T) :
    len ((r.eval i).atWord C y T) = ((p.prog i).stage a y.src).ρ 0 T
  full {C : Type} [Fintype C] [Nonempty C] (y) (x : QCol C) :
    (S.h C y x).FullOn (S.host C y).full
  deg_nonpos {C : Type} [Fintype C] [Nonempty C] {y x U} :
    (S.h C y x).Reg U → (S.h C y x).deg U ≤ 0
  deg_host {C : Type} [Fintype C] [Nonempty C] (y) (x : QCol C) :
    (S.h C y x).deg (S.host C y).full = 0
  exact_P {C D : Type} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
      (a : D ↪ C) (i) (y : Φ.Link) {κ : Type} [Fintype κ] (x : QCol D)
      {b : Pens κ ((p.prog i).Tpl C y.src)} :
    b.Nonneg → ∀ t,
      ((S.read a y).h x).P (b.map ((r.eval i).atWord C y)) t =
      ((p.prog i).stage a y.src).W 0 x b t

end Portfolio.Record

class Platen : Prop where
  close {s : Kit} [s.Law] [s.CostLimit] [s.Recovery]
      {Ω : Samples} {I : Type 1} [Preorder I] [Nonempty I] [IsDirectedOrder I]
      {p : Portfolio s Ω I} (hp : p.Law)
      {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Biexact]
      [G.Length] [G.Ranked] [G.ProductLength] [G.Complete]
      {Φ : s.N.Map G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving]
      {r : p.Record Φ} {S : Slots Φ} (hr : r.Presses S) :
    r.StageLaw S ∧ S.Law
  root {s : Kit} (g : Root s) {I : Type 1} [Preorder I]
      {p : Portfolio s g.Ω I}
      {G : Sheet} [G.Ab] [G.Tensor] [G.Rectangle] [G.Biexact]
      [G.Length] [G.Ranked] [G.ProductLength]
      {Φ : s.N.Map G} [Φ.Total] [Φ.PP] [Φ.Sym] [Φ.LengthPreserving]
      {r : p.Record Φ} {S : Slots Φ} (hr : r.StageLaw S)
      {i : I} (he : p.prog i = g.prog) :
    ∃ e : SlotEval g Φ, e.Natural S ∧ e.RunOK S

end OAI.NumberTheory.BSD.RADCOM.C10
