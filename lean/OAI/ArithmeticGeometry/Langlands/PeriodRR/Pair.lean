module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Algebraic interface for a local period-ring Riemann–Roch argument

For the p-adic foundations (especially P7 including the p-adic monodromy theorem).
This is an abstraction for linear algebra over the Fargues–Fontaine curve.
`Pair` contains `O`, the local DVR (BdR+), and `A`, functions away from
that point (Be), inside a common field `K` (BdR).

We derive the section existence theorem with an auxiliary scalar
extension (`Extension`). Think of passing from Cp to a much bigger
algebraically closed complete field and exploiting the symmetries
of the latter. We won't need group data: only enough endomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

/-- Basic (algebraic) period-ring data. -/
structure Pair (K : Type) [Field K] where
  /-- The DVR. -/
  O : Subring K
  /-- Uniformizer. -/
  t : K
  t_ne : t ≠ 0
  t_mem : t ∈ O
  /-- Residue field. -/
  k : Type
  [field_k : Field k]
  [charZero_k : CharZero k]
  res : O →+* k
  surj_res : Function.Surjective res
  res_t : res ⟨t, t_mem⟩ = 0
  div_mem : ∀ x : O, res x = 0 → (x : K) / t ∈ O
  inv_mem : ∀ x : O, res x ≠ 0 → (x : K)⁻¹ ∈ O
  clear : ∀ x : K, ∃ n : ℕ, t ^ n * x ∈ O
  /-- The affine ring (`Be`). -/
  A : Subring K
  constants : ∀ {x : K}, x ∈ A → x ∈ O → x⁻¹ ∈ A ∧ x⁻¹ ∈ O
  fundamental : ∀ x : K, ∃ a ∈ A, x - a ∈ O

attribute [instance] Pair.field_k Pair.charZero_k

variable {K L : Type} [Field K] [Field L]

/-- Map data for `Pair`s. -/
structure PairHom (P : Pair K) (Q : Pair L) where
  fieldMap : K →+* L
  residue : P.k →+* Q.k
  affine_mem : ∀ {x : K}, x ∈ P.A → fieldMap x ∈ Q.A
  int_mem : ∀ {x : K}, x ∈ P.O → fieldMap x ∈ Q.O
  compat : ∀ x : P.O, Q.res ⟨fieldMap x, int_mem x.property⟩ = residue (P.res x)
  map_t : fieldMap P.t = Q.t

/--
Extension data. `move` gives endomorphisms moving a non-base
residue in any direction up to a nonzero natural-number multiplier.
`obstruction` asserts the absence (for one residue) of an invariant lift
under its stabilizer. In particular this obstructs equivariant splitting
of the residue map.
-/
structure Extension (P : Pair K) where
  L : Type
  [field_L : Field L]
  Q : Pair L
  base : PairHom P Q
  constants : ∀ {x : L}, x ∈ Q.A → x ∈ Q.O →
    ∃ a ∈ P.A, base.fieldMap a = x
  /-- Index for the family of endomorphisms. -/
  I : Type
  action : I → PairHom Q Q
  fixed : ∀ i x, (action i).fieldMap (base.fieldMap x) = base.fieldMap x
  move : ∀ x : Q.k, (¬ ∃ a, base.residue a = x) → ∀ y : Q.k,
    ∃ i, ∃ n : ℕ, n ≠ 0 ∧ (action i).residue x = x + n * y
  obstruction : ∃ x : Q.k, ∀ z : Q.O, Q.res z = x →
    ∃ i, (action i).residue x = x ∧ (action i).fieldMap z ≠ z

attribute [instance] Extension.field_L

end OAI.ArithmeticGeometry.Langlands.PeriodRR
