module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh.Optimize


public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh

open _root_.CategoryTheory CategoryTheory BSD.SharedCat
universe u v w

section
variable {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}
  {R : Type w} [Ring R]

/-- With an early/late split admitting excision, optimize an early objective and
get independence for early PP spaces and late kernels. -/
theorem optimize (ρ : R →+* End X) (ne : 0 < len X) (A B : Subring R) (σ : R →+* R)
    (fixes : ∀ x ∈ A, σ x = x)
    (comm : ∀ r, ∀ x ∈ B, Commute (σ r) x)
    (q : Challenge R) (hq : q.In A) :
    Optimized ρ A B q := by
  exact improve ρ ne A B σ fixes comm q hq

end

/-- Grade all the nets on a given cell object. -/
theorem «exists» {C : Type u} [SmallCategory C] [Abelian C] [Length C]
    (X : C) (E : Type) [Fintype E] :
    ∃ (D : Type u) (_ : SmallCategory D) (_ : Abelian D)
      (_ : Length D) (_ : Length.Complete D) (Y : D), Nonempty (Mesh X Y E) := by
  exact grading X E

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Mesh
