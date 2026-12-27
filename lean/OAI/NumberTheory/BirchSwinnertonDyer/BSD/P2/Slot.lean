module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotProof.SlotProof

/-!
# Comparisons descend to regular quotient slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter BSD.SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}

namespace Txn

variable {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {τ : TMap T U}

theorem descends (S : Txn F τ X Y)
    (rays : τ.Rays r s)
    (hX : r.IsWeak X) (hY : s.IsWeak Y) (cx : r.ConcentratedHigh (RΓ X))
    (hp : QSlot.Regular X ps) (hq : QSlot.Regular Y qs)
    (cuts : ∀ q, q ∈ qs ↔ q ∈ ps.map τ.cut) :
    S.Descends ps qs := by
  exact SlotProof.txn S rays hX hY cx hp hq cuts

end Txn

namespace Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V}

theorem descends (S : Stack μ τ X Y Z)
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hX : r.IsWeak X) (hY : s.IsWeak Y) (hZ : t.IsWeak Z)
    (cx : r.ConcentratedHigh (RΓ X)) (cy : s.ConcentratedHigh (RΓ Y))
    (hp : QSlot.Regular X ps) (hq : QSlot.Regular Y qs) (hl : QSlot.Regular Z ls)
    (cuts : ∀ l, l ∈ ls ↔ l ∈ ps.map (τ.right 0).cut ++ qs.map (τ.left 0).cut)
    (ex₁ : ∀ᶠ x in r.high,
      let G := μ.left ((Γ (QSlot X ps)).obj x)
      PreservesFiniteLimits G ∧ PreservesFiniteColimits G)
    (ex₂ : ∀ b, PreservesFiniteLimits (μ.right b) ∧ PreservesFiniteColimits (μ.right b)) :
    S.Descends ps qs ls := by
  exact SlotProof.stack S rl rr hX hY hZ cx cy hp hq hl cuts ex₁ ex₂

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
