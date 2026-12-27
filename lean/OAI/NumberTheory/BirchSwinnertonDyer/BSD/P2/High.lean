module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.HighProof.HighProof

/-!
# High extension of comparisons

`Txn.ofHigh` and `Stack.ofHigh` extend a comparison from an arbitrary
region of twists true eventually at high. For Stack we work on
products of such regions and extend one argument at a time.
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

namespace Txn

variable {F F' : C ⥤ D} {τ σ : TMap T U}

/-- To compare transactions (including composites), suffice high twists. -/
theorem agrees_high (hY : s.IsWeak Y) (hσ : σ.Rays r s)
    (S : Txn F τ X Y) (S' : Txn F' σ X Y) (u : F ⟶ F') (h : ∀ x, τ x ≤ σ x)
    (e : ∀ᶠ x in r.high,
      u.app _ ≫ (S'.app x).hom = (S.app x).hom ≫ (Γ Y).map (homOfLE (h x))) :
    S.Agrees S' u h := by
  exact HighProof.agrees hY hσ S S' u h e

theorem ext_high (hY : s.IsWeak Y) (hτ : τ.Rays r s)
    {S S' : Txn F τ X Y} (e : ∀ᶠ x in r.high, S.app x = S'.app x) :
    S = S' := by
  have h := agrees_high hY hτ S S' (𝟙 F) (fun _ => le_rfl)
    (e.mono fun _ eq => by rw [eq]; simp)
  apply ext
  intro x
  ext : 1
  simpa using (h x).symm

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

theorem extendable (S : Txn.Seed F τ r s X Y) :
    ∃ R : Txn F τ X Y, ∀ {x} (hx : S.p x), R.app x = S.app hx := by
  exact HighProof.extendTxn S

def ofHigh (S : Txn.Seed F τ r s X Y) : Txn F τ X Y :=
  (extendable S).choose

theorem ofHigh_app (S : Txn.Seed F τ r s X Y) {x : T} (hx : S.p x) :
    (ofHigh S).app x = S.app hx :=
  (extendable S).choose_spec hx

end Txn

namespace Stack

variable {μ : BiAdd C D E} {τ : TMap₂ T U V}

/-- Equality tested high. -/
theorem ext_high (hZ : t.IsWeak Z)
    (hl : ∀ x, (τ.left x).Rays s t)
    (hr : ∀ y, (τ.right y).Rays r t)
    {S S' : Stack μ τ X Y Z} (e : ∀ᶠ x in r.high, ∀ᶠ y in s.high, S.app x y = S'.app x y) :
    S = S' := by
  exact HighProof.extStack hZ hl hr e

theorem extendable (S : Stack.Seed μ τ r s t X Y Z) :
    ∃ R : Stack μ τ X Y Z, ∀ {x y} (hx : S.p x) (hy : S.q y), R.app x y = S.app hx hy := by
  exact HighProof.extendStack S

def ofHigh (S : Stack.Seed μ τ r s t X Y Z) : Stack μ τ X Y Z :=
  (extendable S).choose

theorem ofHigh_app (S : Stack.Seed μ τ r s t X Y Z) {x y} (hx : S.p x) (hy : S.q y) :
    (ofHigh S).app x y = S.app hx hy :=
  (extendable S).choose_spec hx hy

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
