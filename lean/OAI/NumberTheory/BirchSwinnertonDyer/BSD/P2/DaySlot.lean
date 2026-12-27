module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic

/-!
# Comparisons on universal realizations

Automatic exactness when using the Day extension.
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
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}


theorem day_left_exact (μ : BiAdd P Q R) {a : Obj P} (ha : (reps P).essImage a) :
    PreservesFiniteLimits (μ.day.left a) ∧ PreservesFiniteColimits (μ.day.left a) := by
  obtain ⟨A,⟨e⟩⟩ := ha
  let e' : (AdditiveFunctor.forget P _ ⋙ (evaluation _ _).obj A) ≅ a.obj :=
    (AdditiveFunctor.forget _ _).mapIso e
  have := preservesFiniteLimits_of_natIso e'
  have := preservesFiniteColimits_of_natIso e'
  exact ⟨inferInstance, inferInstance⟩

namespace Stack

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}
variable {ps : List (Cut T)} {qs : List (Cut U)} {ls : List (Cut V)}

theorem descends_day (S : Stack μ.day τ X Y Z)
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hX : IsPMat r X) (hY : IsPMat s Y) (hZ : IsPMat t Z)
    (hp : QSlot.Regular X ps) (hq : QSlot.Regular Y qs) (hl : QSlot.Regular Z ls)
    (cuts : ∀ l, l ∈ ls ↔ l ∈ ps.map (τ.right 0).cut ++ qs.map (τ.left 0).cut)
    (hQ : IsPMat r (QSlot X ps)) :
    S.Descends ps qs ls :=
  S.descends rl rr hX.toIsWeak hY.toIsWeak hZ.toIsWeak hX.conc_high hY.conc_high hp hq hl cuts
    (hQ.repr_high.mono fun _ => day_left_exact μ)
    (fun _ => ⟨inferInstance, inferInstance⟩)

end Stack
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
