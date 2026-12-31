module

public import Mathlib.Algebra.Algebra.Rat

/-!
# Scalar conventions for chosen field extensions

When building a chosen opaque extension field `L` of `K`, we give it an algebra
instance over every field over which `K` is an algebra.  In particular, when
`K = ℚ`, we want the resulting algebra instance to agree definitionally with
the one coming from characteristic zero.  For this reason we define rational
casts into `L` as composites through the base field.

This file provides a tiny constructor to adjust a field accordingly. There is
no mathematical change; all operations except the rational cast and scalar
action are definitionally unchanged.
-/

@[expose] public section

namespace OAI.FieldTheory.Langlands

variable {K L : Type*} [Field K] [Field L]

/-- Copy of a field structure with rational casts and scalar action defined
using the base field. -/
@[instance_reducible]
def rebaseField (f : K →+* L) : Field L :=
  { ‹Field L› with
    ratCast := fun q => f q
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q x => f q * x
    qsmul_def := fun _ _ => rfl }

end OAI.FieldTheory.Langlands
