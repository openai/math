module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Realization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Approx.Warm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Compat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Impl

/-!
# Existence of arithmetic realization of a component
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open CAT H2 P2.H P2.Gauss P2.Clone Opposite

theorem exists_realization {P : Places} {R : Rig}
    (S : HSystem P R) {l : Set Law} (h : Approx.Warm l)
    (g : ∀ L ∈ l, S.gen.Obeys L) :
    ∃ (A : Arith.{0}) (r : Realization S.toSystem S.h A),
      FrameCompat A ∧ ∃ d : Desk (TensorCat.of A.G),
      ∀ X : R, d.Covers (A.η.obj (r.F.obj (op X))) (fun U => ∃ x, r.Matches x U) := by
  exact Impl.exists_realization S h g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
