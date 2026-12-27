module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotColumns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet

/-!
# Horizontal identification

A knot identifying a target raw object with an external tensor by
the homology of V, by reading jet rows at the finite places. See
`HdrLaw` for support,
`HdrTest` for the pair-transfer criterion.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} (P : Pool C) {V : Primary} {X Y : Raw C.R.W.AQ}

/-- Proposed horizontal rows (the "native jet" rows). -/
abbrev Native (C : Context) (V : Primary) (X Y : Raw C.R.W.AQ) :=
  ∀ p : Nat.Primes, Module.Dual ℚ_[p] (V.dR p) → (Y.toFinite p ⟶ X.toFinite p)

variable (j : Native C V X Y)

/-- The knot has the prescribed rows in every finite realization. -/
structure Reads (K : Knot X (P.D V).rational Y) : Prop where
  tight : K.Tight
  read p u :
    (K.push (C.R.af p)).map (Knot.waist _ _) (𝟙 _) ((P.jetD V p).row u) = j p u

open Classical in
/-- Canonical knot from jet rows, with an arbitrary fallback outside applicability. -/
def hdr : Knot X (P.D V).rational Y :=
  if h : ∃ K, P.Reads j K then h.choose else 0

abbrev Horizontal : Prop := P.Reads j (P.hdr j)

theorem Reads.horizontal {P : Pool C} {j : Native C V X Y} {K}
    (h : P.Reads j K) : P.Horizontal j := by
  have a := Exists.intro _ h
  unfold Horizontal hdr
  rw [dite_eq_left a]
  exact a.choose_spec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
