module

public import OAI.NumberTheory.BSD.AG.Widths.Sq
public import OAI.NumberTheory.BSD.FParts

/-!
# Width predicates for plain horizontal modules

The plain module is on a uniform divided scope (`UniformDiv`). Its
literal realization is for valid widths with positive definite
width. The actual module and its actions will make sense at **all**
valid widths.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz

open scoped ComplexOrder

/-- The scope is divided and single-color; the width is valid. -/
structure Valid (J : Scope) (W : Width) : Prop where
  unif : UniformDiv J
  good : GoodWidthIn J W

/-- Validity and positive definiteness (the domain of interest). -/
structure Pos (J : Scope) (W : Width) : Prop extends Valid J W where
  pd : W.PD J

/-- Widths for a multiplier along `D`. -/
structure Step (J : Scope) (U V D : Width) : Prop where
  src : Valid J U
  tgt : Valid J V
  diff : V - U = D

/-- Unary comparison shape. -/
structure Unary (i : Axis) (W : Width) (w : ℚ) : Prop where
  div : i.div = true
  eq : W = w • i.sq

/-- Binary splitting. -/
structure Parts₂ (I I' J : Scope) (U U' V : Width) : Prop where
  parts : FParts₂ I I' J
  unif : UniformDiv J
  first : GoodWidthIn I U
  second : GoodWidthIn I' U'
  add : U + U' = V

/-- Finite splitting. -/
structure Parts {ι : Type} [Fintype ι] (s : ι → Scope) (J : Scope)
    (U : ι → Width) (V : Width) : Prop where
  parts : FParts s J
  unif : UniformDiv J
  each (i : ι) : GoodWidthIn (s i) (U i)
  sum : (∑ i, U i) = V

/-- Diagonal splitting. No `Fintype` choice in the predicate. -/
structure Diag {ι : Type} (z : ι → Axis) (J : Scope) (c : ι → ℚ) (V : Width) : Prop where
  inj : Function.Injective z
  range : Set.range z = J
  unif : UniformDiv J
  sum : (∑ᶠ i, c i • (z i).sq) = V

end OAI.NumberTheory.BSD.Horiz
