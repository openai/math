module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRebase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Building comparisons directly on sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat QSlot
open scoped SharedCat.Cut

universe v
variable {I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {T U V : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {P Q R : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
variable [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
variable {F : Obj P ⥤ Obj R} {ν : BiAdd P Q R}
variable {σ : TMap T V} {τ : TMap₂ T U V}

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}


theorem IsPMat.sections_lex (h : IsPMat r X) (x : T) :
    PreservesFiniteLimits ((Γ X).obj x).obj := by
  let F := AdditiveFunctor.forget (TestAb P) AddCommGrpCat
  have : PreservesFiniteLimits (X.obj x ⋙ F).flip :=
    preservesFiniteLimits_of_evaluation _ (fun c => (h.exact_chart x c).1)
  let e := preservesLimitIso F (X.obj x) ≪≫ limitFlipIsoCompLim (X.obj x ⋙ F).flip
  exact preservesFiniteLimits_of_natIso e.symm

theorem IsPMat.day_left_lex (h : IsPMat r X) (ν : BiAdd P Q R) (x : T) :
    PreservesFiniteLimits (ν.day.left ((Γ X).obj x)) :=
  letI := h.sections_lex x
  inferInstance

/-- Build a transaction directly at every twist. -/
theorem Txn.lift_app [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (rays : σ.Rays r t) (hx : IsPMat r X) (hz : IsPMat t Z)
    (conc : ∀ᶠ x in r.high, Concentrated Z (σ x))
    (e : ∀ x, F.obj ((Γ X).obj x) ≅ (Γ Z).obj (σ x))
    (w : ∀ {x y} (h : x ≤ y), F.map ((Γ X).map (homOfLE h)) ≫ (e y).hom =
      (e x).hom ≫ (Γ Z).map (homOfLE (σ.monotone h))) :
    ∃ S : Txn F σ X Z, S.app = e :=
  ⟨⟨e, w, fun h => transfers (NatIso.ofComponents e (fun f => w f.le))
    rays hx.toIsWeak hz.toIsWeak hx.conc_high conc h⟩, rfl⟩

/-- Build a Day stack directly at every pair of twists. -/
theorem Stack.lift_app
    (rl : ∀ x, (τ.left x).Rays s t)
    (rr : ∀ y, (τ.right y).Rays r t)
    (hx : IsPMat r X) (hy : IsPMat s Y) (hz : IsPMat t Z)
    (conc : ∀ᶠ x in r.high, ∀ᶠ y in s.high, Concentrated Z (τ x y))
    (e : ∀ x y, ν.day.obj ((Γ X).obj x) ((Γ Y).obj y) ≅ (Γ Z).obj (τ x y))
    (w : ∀ {x x' y y'} (h : x ≤ x') (k : y ≤ y'),
      ν.day.map ((Γ X).map (homOfLE h)) ((Γ Y).map (homOfLE k)) ≫ (e x' y').hom =
        (e x y).hom ≫ (Γ Z).map (homOfLE (τ.monotone h k))) :
    ∃ S : Stack ν.day τ X Y Z, S.app = e := by
  refine ⟨⟨e, w, ?_⟩, rfl⟩
  intro x y hx' hy'
  refine Txn.transfers (F := ν.day.right ((Γ Y).obj y))
    (X := X) (Y := Z) (τ := τ.right y)
    (NatIso.ofComponents (fun x => e x y) (fun f => by simpa using! w f.le (le_refl y)))
    (rr y) hx.toIsWeak hz.toIsWeak hx.conc_high ?_ hx'
  filter_upwards [conc, hx.repr_high] with x hc hr
  obtain ⟨_,_⟩ := day_left_exact ν hr
  exact Txn.transfers (F := ν.day.left ((Γ X).obj x))
    (X := Y) (Y := Z) (τ := τ.left x)
    (NatIso.ofComponents (e x) (fun g => by simpa using! w (le_refl x) g.le))
    (rl x) hy.toIsWeak hz.toIsWeak hy.conc_high hc hy'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
