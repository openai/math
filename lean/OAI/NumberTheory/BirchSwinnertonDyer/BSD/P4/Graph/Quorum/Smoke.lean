module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum.Note
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mark

/-!
# Reading a filled fiber at the finite places
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι] {Q : Quorum B Y ι}

/-- Local tests on a quorum with designated markings.

* Dimension is tested by degree-two vanishing.
* A place is heard precisely in the full case; then the folded shift
  is given by the p-volume formula (with correction away from the punctures).
* Arbitrarily many more markings can be tested simultaneously in degree one.
  We state it for integral coefficients here (clear denominators).
-/
structure Smoke (b : ∀ p : Nat.Primes, Module.Basis ι ℚ_[p] (Y.tangent p))
    {s : Soundings} {S : Finset Nat.Primes} (h : Q.Call s S) (k : h.Load) : Prop where
  frost (p : Nat.Primes) : Y.obj.Frost p ↔ k.Luck
  played (p : Nat.Primes) :
    (k.whistle p).Heard ↔ Y.obj.Frost p ∧ LinearIndependent ℚ_[p] (fun i => (Q.ms i).z p)
  wage (p : Nat.Primes) :
    (k.whistle p).Heard →
      (k.whistle p).shift =
        -(Y.obj.thawIx S p (fun i => (Q.ms i).z p) (b p) : ℝ) * Real.log p
  chord (p : Nat.Primes) {κ : Type} [Fintype κ] (ms : κ → Marking Y) (a : κ → ℤ_[p]) :
    k.NoteRel p ms (fun i => (a i : ℚ_[p])) ↔
      ∑ i, (a i : ℚ_[p]) • (ms i).z p = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Quorum
