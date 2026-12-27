module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimaryLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Transport.Realized
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Provider

/-!
# Specializing the package of primary claims

The `Addenda.Package` needed is for `specialist` here:
we include all the local tests, and claim that arithmetic
realization is available (in a setting that includes
matrix actions, binary data and cloning into a Gaussian category).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat

/-- Flag identification property, and existence of a realization. -/
def realizable {X : ℕ → Type} [∀ n, CompleteLattice (X n)] [∀ n, MetricSpace (X n)]
    [∀ n, LengthLattice (X n)] [∀ n, CompleteSpace (X n)]
    (L : ∀ n, LocTests (X n)) :
    Rider X :=
  fun _ _ _ _ _ _ tr =>
    tr.Receives L ∧
    ∃ (A : Arith.{0}) (_ : Shifts A) (_ : Provider A) (T : A.C),
      Nonempty (tr.Realized L T)

def specialist : Addenda where
  tests r _ _ w c _ := w.Local r c
  support w c W := realizable (fun n => (w n).loc (c n) W)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary
