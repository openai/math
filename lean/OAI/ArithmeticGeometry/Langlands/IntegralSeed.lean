module

public import OAI.NumberTheory.Langlands.HeartDef
public import OAI.NumberTheory.Langlands.Price.IntegralSplit
public import OAI.NumberTheory.Langlands.TriCat.Stable
public import OAI.NumberTheory.Langlands.TriCat.TriShift
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.EquivDefs

/-!
# Heart criterion to build an integral price

Start with a measured abelian category embedded in a triangle category.
Under the hypotheses below, including generation and extension closure, we
get an integral price with the given heart and measurement.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open CategoryTheory Limits

variable {C : TriCat.{0}} {A : Ac.{0}}

/-- Hypotheses on an embedding to give a bounded heart. -/
structure IntegralSeed [Abel A] (F : AF A C.ac) : Prop where
  full : F.Full
  faithful : F.Faithful
  short {X Y Z : A} {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g →
    C.tri (F.map f).untri (F.map g).untri
  neg : ∀ n : ℤ, n < 0 → ∀ X Y (f : C.unpack (F X) ⟶ C.shift (C.unpack (F Y)) n), f = 0
  closed {X Y Z} : C.ext (C.unpack (F X)) Y (C.unpack (F Z)) →
    ∃ W, Nonempty (C.unpack (F W) ≅ Y)
  gen : ∀ P, C.Stable P → (∀ X, P (C.unpack (F X))) → ∀ X, P X

namespace IntegralSeed

/-- Restrict an AF landing in a heart. -/
def heartFunctor {F : AF A C.ac} {P : Cuts C} {p : ℝ}
    (h : ∀ X, P.Ioc p (p + 1) (C.unpack (F X))) : AF A (P.heart p) where
  obj X := ⟨_, h X⟩
  map f := .heart (F.map f).untri
  map_aid X := F.map_aid X
  map_seq f g := F.map_seq f g
  map_add f g := F.map_add f g

/-- Vanishing of positive Ext's. -/
def PosVanishing (F : AF A C.ac) : Prop :=
  ∀ n : ℤ, 0 < n → ∀ X Y (f : C.unpack (F X) ⟶ C.shift (C.unpack (F Y)) n), f = 0

/-- Output of integer price construction. -/
structure Priced [Abel A] [Measured A] (F : AF A C.ac) (P : Price C) : Prop where
  integral : P.IsIntegral
  lands : ∀ X, P.Ioc (-1/2) (-1/2 + 1) (C.unpack (F X))
  equiv : (heartFunctor lands).IsEquiv
  charge : ∀ X, P.Z (C.unpack (F X)) = len A X
  split : PosVanishing F → P.OrthoSplit

end IntegralSeed

end OAI.ArithmeticGeometry.Langlands
