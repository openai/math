module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sampling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.GaussDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.TensorCat
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor.LenPres
public import Mathlib.CategoryTheory.Linear.LinearFunctor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter BSD.SharedCat
open scoped Topology

namespace BSD.P2.Ops.Curtain

universe u

variable {C : Type u} [SmallCategory C] [Abelian C] [Length C]

open Gauss

/-- Sample data without a rank condition. -/
structure Sampled (V : C) where
  filter : Filter (Sample V)
  [neBot : filter.NeBot]
  small : Tendsto (fun s => len s.D) filter (𝓝 0)

attribute [instance] Sampled.neBot

variable {V S : C}

/-- Arrows on which the code must be injective (meaning an injective operator). -/
def Eligible (p : Sampled V) (f : S ⟶ V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in p.filter, ∀ i, len s.D * c ≤ rk (f ≫ s.e i)

variable [MonoidalCategory C]

/-- Error to be controlled at a single sample; rank of this composite. -/
def error (s : Sample V) (f : S ⟶ V) (B X : Subobject V) :
    S ⊗ (B : C) ⟶ s.D ⊗ cokernel X.arrow :=
  (f ⊗ₘ B.arrow) ≫ s.mu ≫ s.D ◁ X.proj

/-- Hypothesis on an arrow and a pair of cuts to guarantee transport. -/
def Passes (p : Sampled V) (f : S ⟶ V) (B X : Subobject V) : Prop :=
  Tendsto (fun s => rk (error s f B X) / len s.D) p.filter (𝓝 0)

variable [Linear ℚ C]

/-- Coding all incoming arrows as commuting operators on the realized V. -/
structure Encoding (V : C) where
  D : TensorCat.{u}
  gaussian : Gaussian C → Gaussian D
  F : C ⥤ D
  [lim : PreservesFiniteLimits F]
  [colim : PreservesFiniteColimits F]
  [add : F.Additive]
  lenPres : F.LenPres
  code (S : C) : (S ⟶ V) →ₗ[ℚ] End (F.obj V)
  comm S T f g : Commute (code S f) (code T g)

attribute [instance] Encoding.lim Encoding.colim Encoding.add

/-- All the conclusions of the sample lemma, on all eligible/transport requests. -/
structure Session (p : Sampled V) extends Encoding V where
  unit S f : Eligible p f → IsUnit (code S f)
  shift S f {B X} : Passes p f B X → (B.fmap F).push (code S f) ≤ X.fmap F

end BSD.P2.Ops.Curtain

end OAI.NumberTheory.BirchSwinnertonDyer
