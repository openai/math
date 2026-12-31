module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.EmporiumSale
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Padder

/-!
# Invoice as seen in other hedges

The two sides of the EP sale each see a widened hedge on the
same years. For example one can include both hedges via book revisions;
another application is widening the D side by changing the guard,
keeping the actual side unchanged.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open LatticeModifications PIT Cart

variable {I J : Type} {M M' : Machine I} {N N' : Machine J}

/-- Map of sparse graphs, identical on vertices. -/
structure Relabel (H : Hedge M) (K : Hedge M') where
  grown {x} : Grown H x → Grown K x
  map {x y} : Grown H x → Grown H y → Edge H x y → Edge K x y

namespace Relabel
variable {H : Hedge M} {H' : Hedge M'} {K : Hedge N} {K' : Hedge N'}

abbrev id (H : Hedge M) : Relabel H H := ⟨fun x => x, fun _ _ f => f⟩

abbrev revise {R : M.Revision} {G : Hedge (M.revise R)}
    (h : H.Includes G) : Relabel H G where
  grown := h.grown
  map x y f := ⟨_,h.legal x y f.legal⟩

abbrev widen (H : Hedge M) {g : Guard M} (h : g.Narrower H.guard H.st.U) :
    Relabel (H.withGuard g) H where
  grown x := ⟨x.usage,x.width,x.bound⟩
  map _ _ f := ⟨_,f.legal.widen h⟩

variable (d : Relabel H H') (a : Relabel K K')

abbrev graph : (sparse H).graph.Map (sparse H').graph where
  obj x := ⟨_,d.grown x.property⟩
  map {x y} := d.map x.property y.property

variable {π : J → I}

abbrev relabel (r : Honors π H K) {x y} {f : (sparse H).graph.edge x y}
    (c : Invoice π K f) : Invoice π K' (d.graph.map f) where
  x' := d.graph.obj c.x'
  y' := d.graph.obj c.y'
  z := d.graph.obj c.z
  f' := d.graph.map c.f'
  i := a.map (r x) (r c.x') c.i
  a := a.map (r c.z) (r c.x') c.a
  b := a.map (r c.z) (r c.y') c.b
  j := a.map (r y) (r c.y') c.j

/-- Good invoices can be reused, in particular clearance of
their two squares is preserved. -/
def Compatible (π : J → I) (B : Bridge M N) (B' : Bridge M' N') : Prop :=
  ∀ (r : Honors π H K) {x y} {f : (sparse H).graph.edge x y}
    {c : Invoice π K f}, c.Good B → (d.relabel a r c).Good B'

end Relabel

/-- Vacancy restricts to the second lamp. -/
def Offers (K : Hedge N) (p q : Lamps N) : Prop :=
  ∀ {x y} {f : Edge K x y}, Vacates f p → Vacates f q

theorem Offers.pivots {K : Hedge N} {p q : Lamps N} (h : Offers K p q)
    {H : Hedge M} {H' : Hedge M'} (d : Relabel H H') {π : J → I} (r : Honors π H K)
    {x y} {f : (sparse H).graph.edge x y} {c : Invoice π K f}
    (w : c.Pivots p) : (d.relabel (.id K) r c).Pivots q :=
  ⟨h w.left,h w.right,h w.via⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
