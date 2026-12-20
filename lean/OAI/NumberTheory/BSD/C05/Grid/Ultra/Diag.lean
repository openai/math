module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Rep

/-!
# Transport of relations on grids
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05

namespace Rep.Link

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)] {ok : DFace ι → Prop}
variable {I : Type*} {C : I → Stage} {D : Stage} {P : Transport C D}
variable {X : ∀ i, Diagram M ι ok (C i)} {x : Diagram M ι ok D}
variable (l : Link P X x)

@[implicit_reducible]
def cell (f) (W) : P.Link (fun i => (X i).cell f W) (x.cell f W) :=
  l.app ⟨f, W⟩

theorem rel_res {f g} (h : f ≤ g) (W) :
    (l.cell f W).relHom (l.cell g W) (fun i => (X i).res h W) (x.res h W) :=
  l.rel_map _ _

theorem rel_op (f) (a) (U V) :
    (l.cell f U).relHom (l.cell f V)
      (fun i => ((X i).op f a).run U V) ((x.op f a).run U V) := by
  by_cases h : U + a.deg = V
  · simp only [op_run _ _ _ h]
    exact l.rel_map _ _
  · rw [(x.op f a).off h]
    exact ((l.cell f U).rel_zero _).congr fun i => (((X i).op f a).off h).symm

include l in
/-- Relations transfer, provided scalars do. In an environment extension,
use `l.rels e.rel_scalar`. -/
theorem rels {K : ∀ i, (C i).Scalars Kalg} {k : D.Scalars Kalg}
    (hs : ∀ {A a} (r : P.Link A a) (c : Kalg),
      r.relHom r (fun i => (K i).map (A i) c) (k.map a c))
    (h : ∀ i, (X i).Rels (K i)) : x.Rels k where
  add f {_ _ _} g U V :=
    ((l.rel_op f _ U V).add (l.rel_op f _ U V)).congr_eq (l.rel_op f _ U V)
      fun i => (h i).add f g U V
  scalar f r U :=
    (l.rel_op f _ U U).congr_eq (hs (l.cell f U) r)
      fun i => (h i).scalar f r U
  zero f w {_} ht g U V :=
    (l.rel_op f _ U V).congr_eq ((l.cell f U).rel_zero (l.cell f V))
      fun i => (h i).zero f w ht g U V

end Rep.Link
end OAI.NumberTheory.BSD.C05
