module

public import OAI.NumberTheory.BSD.C05.Env.Basic
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Extensions of the C05 environment by ultralimits

For chaining several constructions. Always unscaled: when we need to
rescale certain diagrams, do it before taking the limit by tensoring
with a common spectator of the appropriate volume. Thus the target
category is again tensor, and we have a genuine diagonal functor
`e.F`. The `Ext` groups this with ultraproduct transport `e.P` and
compatibility data.

Allowing any index type `I : Type` and ultrafilter `u : Ultrafilter I`
lets this interface also be used in a chain where each step's output
lives in some extension of a common starting category. We ultimately
need just one `Ext` from this starting category: the composite of steps.

This file contains definitions and basic lemmas, not existence (nor
composition).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Env
open ShaFiniteness Stage

/-- Extending `A` to `B` by an (unscaled) rank ultraproduct indexed by
`u`. The diagonal functor `F` is part of the data. -/
structure Ext (A B : Env) {I : Type} (u : Ultrafilter I) where
  /-- Diagonal functor. -/
  F : AddFun A.C B.C
  [monF : F.Monoidal]
  [exactF : F.Exact]
  linear : F.Linear A.scalars B.scalars
  /-- Rank ultraproduct. -/
  P : Transport (fun _ : I => A.C) B.C
  [monP : P.Monoidal]
  [exactP : P.Exact]
  ultra : P.Ultra u
  diag : P.Accompanies F (fun _ => AddFun.id A.C)
  diagMonoidal : diag.IsMonoidal

namespace Ext
attribute [instance] monF exactF monP exactP

variable {A B : Env} {I : Type} {u : Ultrafilter I} (e : A.Ext B u)

/-- Canonical link on diagonal objects. -/
def link (X : A.C.Obj) : e.P.Link (fun _ => X) (e.F.obj X) :=
  e.diag.app X

theorem rel_map {X Y : A.C.Obj} (f : X ⟶ₒ Y) :
    (e.link X).relHom (e.link Y) (fun _ => f) (e.F.map f) :=
  e.diag.rel_map f

theorem rel_tens (X Y : A.C.Obj) :
    (e.link (X ⊗ₒ Y)).relIso ((e.link X).tens (e.link Y))
      (fun _ => .refl _) (e.F.tensIso X Y) :=
  e.diagMonoidal.rel_tens X Y

theorem rel_unit :
    (e.link A.C.unit).relIso e.P.unitLink (fun _ => .refl _) e.F.unitIso :=
  e.diagMonoidal.rel_unit

open Filter Topology in
theorem tendsto_vol {X x} (l : e.P.Link X x) :
    Tendsto (fun i => (X i).vol) u (𝓝 x.vol) := by
  simpa using e.ultra.tendsto_vol l

open Filter in
theorem vol (X : A.C.Obj) : (e.F.obj X).vol = X.vol :=
  tendsto_nhds_unique (e.tendsto_vol (e.link X)) tendsto_const_nhds

/-- Compatibility with scalars on arbitrary families. -/
theorem rel_scalar {X x} (l : e.P.Link X x) (r : Kalg) :
    l.relHom l (fun i => A.k.map (X i) r) (B.k.map x r) := by
  have go {Y Z y z} {p : e.P.Link Y y} {q : e.P.Link Z z} {f g}
      (h : p.relIso q f g)
      (s : p.relHom p (fun i => A.k.map (Y i) r) (B.k.map y r)) :
      q.relHom q (fun i => A.k.map (Z i) r) (B.k.map z r) := by
    apply h.hom.of_comp_surjective g.surjective
    rw [← B.k.comm]
    exact (h.hom.comp s).congr fun i => A.k.comm _ _
  have s : e.P.unitLink.relHom e.P.unitLink (fun _ => A.k.map A.C.unit r)
      (B.k.map B.C.unit r) := by
    apply go e.rel_unit
    rw [← e.linear]
    exact e.rel_map _
  apply go l.rel_unitLeft
  simp only [A.k.map_tens, B.k.map_tens]
  exact s.tens l.rel_id

end Ext
end OAI.NumberTheory.BSD.C05.Env
