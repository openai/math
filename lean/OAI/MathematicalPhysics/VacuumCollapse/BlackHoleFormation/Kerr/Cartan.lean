module

public import Mathlib.Util.TermReduce
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PolyFamily
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Linearity rules for Cartan calculations

Macro to prove linearity of operations and generate corresponding
distributivity lemmas in a named simp set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan

set_option autoImplicit false

public meta section
open scoped Attributes SmoothBranching.PolyFamily

/-- Simp set for linearity identities on Cartan objects. -/
scoped register_simp_attr cartan_lin

open Lean Parser.Term

/--
For example, `cartan_linear mdot₁ (v : V 4) : fun u : V 4 => mdot u v`
produces the lemma `mdot₁` saying the displayed function is an
`IsLinearMap` (proof by `poly_fam`), and lemmas `mdot₁_add`,
`mdot₁_smul`, etc., the latter in the `cartan_lin` simp set.
Arguments before the colon should be explicit binders.
-/
scoped macro "cartan_linear " name:ident bs:bracketedBinder* " : "
    "fun " x:ident " : " ty:term " => " body:term : command => do
  let mut args : Array Term := #[]
  for b in bs do
    let `(bracketedBinder| ($ids* : $_)) := b
      | Macro.throwErrorAt b "expected explicit binders"
    args := args ++ (ids.map fun id => ⟨id⟩)
  let zero := mkIdent (name.getId.appendAfter "_zero")
  let add := mkIdent (name.getId.appendAfter "_add")
  let neg := mkIdent (name.getId.appendAfter "_neg")
  let sub := mkIdent (name.getId.appendAfter "_sub")
  let smul := mkIdent (name.getId.appendAfter "_smul")
  let f ← `(fun $x : $ty => $body)
  `(
    theorem $name:ident $bs* : IsLinearMap ℝ $f := by poly_fam
    @[cartan_lin] theorem $zero:ident $bs* : (beta% $f 0) = 0 :=
      IsLinearMap.map_zero ($name $args*)
    @[cartan_lin] theorem $add:ident $bs* (a b : $ty) :
        (beta% $f (a + b)) = (beta% $f a) + (beta% $f b) :=
      IsLinearMap.map_add ($name $args*) a b
    @[cartan_lin] theorem $neg:ident $bs* (a : $ty) :
        (beta% $f (-a)) = -(beta% $f a) :=
      IsLinearMap.map_neg ($name $args*) a
    @[cartan_lin] theorem $sub:ident $bs* (a b : $ty) :
        (beta% $f (a - b)) = (beta% $f a) - (beta% $f b) :=
      IsLinearMap.map_sub ($name $args*) a b
    @[cartan_lin] theorem $smul:ident $bs* (t : ℝ) (a : $ty) :
        (beta% $f (t • a)) = t • (beta% $f a) :=
      IsLinearMap.map_smul ($name $args*) t a
    )

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Cartan
