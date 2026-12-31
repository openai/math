module

public import OAI.NumberTheory.Langlands.AG.Todd.Certificate
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Todd.Proof
import OAI.NumberTheory.Langlands.AG.Concrete.VouchClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-! Companion for Chow calibration. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open Space
open scoped ChowBuild

theorem todd {k : Type} [Field k] [ChowField k] (X : Space k) [QP X] (n : ℕ)
    (sm : Smooth (toPt X)) (dim : PureDim X n) :
    Todd.Certificate X n := by
  obtain ⟨-, v, -, -, _, -, _, -⟩ := anchorVouched k
  exact Todd.certificate (ringChar k) rfl v sm dim

end OAI.NumberTheory.Langlands.AG.Concrete
