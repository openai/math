module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Splitting and ramification conditions for the regular lattice criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII

open BSD.Common

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K) (F : Type) [Field F] [NumberField F] [Places F] [Algebra K F]

structure Room : Prop where
  arch (v : IPlace K) : Nonempty (F →ₐ[K] v.Completion)
  doors (v : FPlace K) : Nonempty (F →ₐ[K] v.Completion) ∨
    (A.GoodAt v ∧ v.p.val ≠ 2 ∧
      ((∀ x : A.pts v.Completion, (2:ℕ) • x = 0 → x = 0) ∨
       ∀ w : FPlace F, w.below K = v → w.ramificationIdx K = 1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
