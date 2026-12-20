module
public import OAI.NumberTheory.BSD.Cat.Ultra.Defs

/-!
# External objects for family transport

The wrapper `P.External` (defined in `OAI.NumberTheory.BSD.Cat.Ultra.Defs`) consists of:

* an admitted family `fin : ∀ i, (C i).Obj`;
* its transported object `lim : D.Obj`;
* a link certifying the transport.

Basic operations on objects, arrows, isomorphisms and cuts will be defined
**strictly** pointwise, on both `fin` and `lim` sides. In particular one can
do coherence calculations once, on the `fin` side. The `extproj` simp set
distributes projections through operations; try
`ext i : 1; dsimp only [extproj]`. Derived operations like finite sums
project propositionally; use `simp only [extproj]` there.

This file just defines the types and extensionality.
-/

public section

/-- Distribute projections `.fin` and `.lim` through operations on Externals. -/
register_simp_attr extproj

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : P.External}

structure Hom (X Y : P.External) where
  fin : ∀ i, X.fin i ⟶ₒ Y.fin i
  lim : X.lim ⟶ₒ Y.lim
  link : X.link.relHom Y.link fin lim

structure Iso (X Y : P.External) where
  fin : ∀ i, X.fin i ≅ₒ Y.fin i
  lim : X.lim ≅ₒ Y.lim
  link : X.link.relIso Y.link fin lim

structure Cut [P.Exact] (X : P.External) where
  fin : ∀ i, (X.fin i).Cut
  lim : X.lim.Cut
  link : X.link.relCut fin lim

scoped infixr:25 " ⟶ₓ " => Hom
scoped infixr:25 " ≅ₓ " => Iso

@[ext] theorem Hom.ext {f g : X ⟶ₓ Y} (h : ∀ i, f.fin i = g.fin i) : f = g := by
  cases f
  cases g
  cases funext h
  rename_i p _ q
  unfold Link.relHom at p q
  cases p.symm.trans q
  rfl

@[ext] theorem Iso.ext {f g : X ≅ₓ Y} (h : ∀ i, f.fin i = g.fin i) : f = g := by
  cases f
  cases g
  cases funext h
  rename_i x p y q
  unfold Link.relIso Link.relHom at p q
  have : x = y := by
    have ht := DFunLike.congr_fun (p.symm.trans q)
    exact Obj.Iso.ext ht
  cases this
  rfl

@[ext] theorem Cut.ext [P.Exact] {f g : X.Cut} (h : ∀ i, f.fin i = g.fin i) : f = g := by
  cases f
  cases g
  cases funext h
  rename_i p _ q
  unfold Link.relCut at p q
  cases p.symm.trans q
  rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
