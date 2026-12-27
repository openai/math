module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.ActorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Companion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Window.Key

/-!
# A local action on a window: sharp shifts and depth estimates
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open SharedCat FM Marker Common.Hodge Set
open scoped RankMetric
attribute [-simp] End.one_def End.mul_def

variable {p : Nat.Primes}

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}

variable [Length.Complete C]

namespace Window

structure Performs (W : Window p C) (n : ℕ) (A : Actor p W.V) : Prop where
  sharp (u) : A.Sharp (W.key u)
  vanishes : A.Vanishes W.D
  depth (a : TiltInt p) (B : Set ℝ) {g} (hg : 0 ≤ g)
      (hd : ∀ x ∈ B, ↑(g * Real.exp x) ≤ Tilt.v a.val) (d) :
    Sends (A.scalar (AInf.teich a) * A.time B) (W.tail d) (W.tail (d+g))
  return_depth (hn : n = 1) (a : TiltInt p) (B : Set ℝ) (d) {t} (ht : t ≤ W.D)
      (hd : ∀ x ∈ B, Tilt.v a.val ≤ ↑((t-d)*Real.exp x)) :
    A.space B ⊓ (W.tail t).pull (A.scalar (AInf.teich a)).coeHom ≤ W.tail d

end Window
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
