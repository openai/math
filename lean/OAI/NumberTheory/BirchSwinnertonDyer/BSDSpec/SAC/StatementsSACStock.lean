module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACSensors

/-! # Category and system of arithmetic sections -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open CategoryTheory

attribute [local instance 2000] Preorder.smallCategory

/--
The stock of arithmetic sections for a solution of the main theorem.
-/
structure Stock (w : Weights) where
  C : Type 1
  [category : SmallCategory C]
  [abelian : Abelian C]
  [linear : Linear ℚ C]
  [monoidal : MonoidalCategory C]
  [symmetric : SymmetricCategory C]
  [length : Length C]
  W : Pole ⥤ C
  sections : Sections w W
  jets : Jets W

attribute [instance] Stock.category Stock.abelian Stock.linear Stock.monoidal
  Stock.symmetric Stock.length

attribute [local instance] meetSet

/-- Closure properties of sensors (also useful for the link to Laurent expansion). -/
structure SensorClosure {w} (A : Stock w) : Prop where
  top (I : Type) [Finite I] (d : I → Pole) : Sensor A.jets d ⊤
  bot (I : Type) [Finite I] (d : I → Pole) : Sensor A.jets d ⊥
  inf {I : Type} [Finite I] (d : I → Pole) {u v} :
    Sensor A.jets d u → Sensor A.jets d v → Sensor A.jets d (u ⊓ v)
  sInf {I : Type} [Finite I] (d : I → Pole) (s : Set (Subobject (rectangle A.W d))) :
    (∀ u ∈ s, Sensor A.jets d u) → Sensor A.jets d (sInf s)
  push {I : Type} [Finite I] {d e : I → Pole} (h : d ≤ e) {u} :
    Sensor A.jets d u →
      Sensor A.jets e (Limits.imageSubobject (u.arrow ≫ transition A.W h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
