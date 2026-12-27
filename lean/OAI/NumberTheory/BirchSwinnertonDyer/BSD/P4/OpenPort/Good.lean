module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OpenPortLit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShoreCategory

/-! # The archive after inverting cutoff transitions: objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory Depth P2 P3.Vol Log Wide Shore

variable {R : Realization} {q r : ℝ}

local notation "Places" => Place ℚ

abbrev archL (X : Shore R) (v : Places) :=
  litL (X.sea 0) v

abbrev archY (X : Shore R) (s : Finset Places) (a) (hs : arch ∈ s) :=
  litY (X.sea 0) s a hs

abbrev riseL (X : Shore R) (v) (h : q ≤ r) :=
  litLMap v (X.rise h)

abbrev riseY (X : Shore R) (s : Finset Places) (a) (hs : arch ∈ s) (h : q ≤ r) :=
  litYMap s a a hs (X.rise h)

/-- Formal cutoff properties needed to define static analytic systems. -/
structure Good (X : Shore R) : Prop where
  isoY (q : ℝ) (hq : 0 ≤ q) (s : Finset Places) (hs : arch ∈ s) (a) :
    IsIso (riseY X s a hs hq)
  isoL (q : ℝ) (hq : 0 ≤ q) (v) : IsIso (riseL X v hq)
  inverse (q : ℝ) (hq : 0 ≤ q) (v) (hv : v ≠ arch) :
    letI := isoL q hq v
    (inv (riseL X v hq)).mat.Nondec

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
