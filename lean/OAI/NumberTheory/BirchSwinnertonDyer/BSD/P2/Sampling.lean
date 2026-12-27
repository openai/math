module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat CategoryTheory MonoidalCategory Limits Filter
open scoped Topology

namespace BSD.P2

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Length C]

/-- Data for an approximate sample map. -/
structure Sample (V : C) where
  D : C
  pos : 0 < len D
  I : Type
  [fin : Fintype I]
  e : I → (V ⟶ D)
  proj : I → (V ⟶ V)
  idem (i) : proj i ≫ proj i = proj i
  orth {i j} (ne : i ≠ j) : proj i ≫ proj j = 0
  proj_sum : ∑ i, proj i = 𝟙 V

attribute [instance] Sample.fin

variable [MonoidalCategory C] {V : C}

namespace Sample

/-- The multiplication sample map. -/
def mu (s : Sample V) : V ⊗ V ⟶ s.D ⊗ V :=
  ∑ i, s.e i ⊗ₘ s.proj i

def obstruction (s : Sample V) (A B T : Subobject V) :
    (A:C) ⊗ (B:C) ⟶ s.D ⊗ cokernel T.arrow :=
  (A.arrow ⊗ₘ B.arrow) ≫ s.mu ≫ s.D ◁ cokernel.π T.arrow

end Sample

structure Sampling (V : C) where
  pos : 0 < len V
  filter : Filter (Sample V)
  [neBot : filter.NeBot]
  small : Tendsto (fun s => len s.D) filter (𝓝 0)
  rk_bound (S : Subobject V) :
    ∀ᶠ s in filter, ∀ i, len s.D / len V * size S ≤ rk (S.arrow ≫ s.e i)

attribute [instance] Sampling.neBot

/-- Preservation of a ternary constraint with relative error tending to zero. -/
def Sampling.Ok (p : Sampling V) (A B T : Subobject V) : Prop :=
  Tendsto (fun s => rk (s.obstruction A B T) / len s.D) p.filter (𝓝 0)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
