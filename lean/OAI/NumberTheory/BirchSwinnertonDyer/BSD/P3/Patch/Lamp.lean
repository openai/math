module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Compatibility of transactions with window actions

A Lamp comparison consists of respective descents to level slots,
compatible with the window actions. Similarly for an active side of a stack.
This file gives criteria to build such comparisons; in particular one can
check a stack after freezing the spectator in high twists.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch

open _root_.CategoryTheory CategoryTheory Limits Filter SharedCat P2 QSlot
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
variable {N : Net I T} {M : Net J U} {L : Net K V}
variable {F : Obj P ⥤ Obj R} {μ : BiAdd (Obj P) (Obj Q) (Obj R)}
variable {σ : TMap T V} {τ : TMap₂ T U V}


/-- Comparison of actions over a transaction. -/
def Lamp (u : Skylight N X) (w : Skylight L Z)
    (e : I ↪ K) (ρ : N.P.A → L.P.A) (S : Txn F σ X Z) : Prop :=
  ∀ i (n : ℕ), ∃ D : Txn F σ (QSlot X [n • N.c i]) (QSlot Z [n • L.c (e i)]),
    S.NatRel D (π _ _) (π _ _) ∧
    ∀ a, D.NatRel D (towerLevel n (u.op i a)) (towerLevel n (w.op (e i) (ρ a)))

/-- Comparison of actions over an active side of a stack. Use also on a flipped stack. -/
def Lamp₂ (u : Skylight N X) (w : Skylight L Z)
    (e : I ↪ K) (ρ : N.P.A → L.P.A) (S : Stack μ τ X Y Z) : Prop :=
  ∀ i (n : ℕ), ∃ D : Stack μ τ (QSlot X [n • N.c i]) Y (QSlot Z [n • L.c (e i)]),
    S.NatRel D (π _ _) (𝟙 _) (π _ _) ∧
    ∀ a, D.NatRel D (towerLevel n (u.op i a)) (𝟙 _) (towerLevel n (w.op (e i) (ρ a)))

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable {e : I ↪ K} {ρ : N.P.A → L.P.A}
variable (u : Skylight N X) (w : Skylight L Z)
include u w

omit w [Finite I] [LinearOrder I] in
theorem Skylight.regular (i) (n : ℕ) : Regular X [n • N.c i] :=
  regular_singleton.mpr ((u.reg i).nsmul n)

section
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (hx : IsPMat r X) (hz : IsPMat t Z) (rays : σ.Rays r t)
  (cuts : ∀ i, σ.cut (N.c i) = L.c (e i))
include hx hz rays cuts

theorem descends_level (S : Txn F σ X Z) (i : I) (n : ℕ) :
    S.Descends [n • N.c i] [n • L.c (e i)] :=
  S.descends rays hx.toIsWeak hz.toIsWeak hx.conc_high (u.regular _ _) (w.regular _ _)
    (by simp [cuts])

theorem Lamp.of_rel {S : Txn F σ X Z}
    (h : ∀ i a, S.TowerRel (u.op i a) (w.op (e i) (ρ a))) :
    Lamp u w e ρ S := by
  intro i n
  obtain ⟨D, d⟩ := descends_level u w hx hz rays cuts S i n
  exact ⟨D, d, fun a => h i a (u.regular _ _) (w.regular _ _) _ _ d⟩

end

variable (rl : ∀ x, (τ.left x).Rays s t) (rr : ∀ y, (τ.right y).Rays r t)
  (hx : IsPMat r X) (hy : IsPMat s Y) (hz : IsPMat t Z)

section

include rl rr hx hy hz
variable {ν : BiAdd P Q R} (S : Stack ν.day τ X Y Z)

theorem descends_day_left [IsIdempotentComplete P]
    (cuts : ∀ i, (τ.right 0).cut (N.c i) = L.c (e i)) (i) (n : ℕ) :
    S.Descends [n • N.c i] [] [n • L.c (e i)] :=
  S.descends_day rl rr hx hy hz (u.regular _ _) (regular_nil _) (w.regular _ _)
    (by simp [cuts]) (hx.qslot (u.regular _ _))

omit u in
theorem descends_day_right (v : Skylight M Y)
    {f : J ↪ K} (cuts : ∀ j, (τ.left 0).cut (M.c j) = L.c (f j)) (j) (n : ℕ) :
    S.flip.Descends [n • M.c j] [] [n • L.c (f j)] := by
  obtain ⟨D, d⟩ := S.descends_day rl rr hx hy hz (regular_nil _) (v.regular j n)
    (w.regular (f j) n) (by simp [cuts]) hx
  exact ⟨D.flip, fun y x => d x y⟩

end

variable [IsIdempotentComplete R]
include rl rr hy hz

omit [IsOrderedAddMonoid A] [IsOrderedAddMonoid B] [IsOrderedAddMonoid H] [IsDirectedOrder H] in
theorem Lamp₂.of_rel {S : Stack μ τ X Y Z}
    (desc : ∀ i (n : ℕ), S.Descends [n • N.c i] [] [n • L.c (e i)])
    (h : ∀ i a {y} (c : Concentrated Y y),
      (S.right c).TowerRel (u.op i a) (w.op (e i) (ρ a))) :
    Lamp₂ u w e ρ S := by
  intro i n
  obtain ⟨D, d⟩ := desc i n
  change Stack μ τ _ Y _ at D
  change S.NatRel D _ (𝟙 _) _ at d
  refine ⟨D, d, fun a => Stack.natRel_high rl rr
    (hz.qslot (w.regular _ _)).toIsWeak (Eventually.of_forall fun x => ?_)⟩
  filter_upwards [hy.conc_high] with y c
  have h₀ : (S.right c).NatRel (D.right c) (π _ _) (π _ _) := fun x => by
    simpa using! d x y
  have h₁ : (D.right c).NatRel (D.right c)
      (towerLevel n (u.op i a)) (towerLevel n (w.op (e i) (ρ a))) :=
    h i a c (u.regular _ _) (w.regular _ _) _ _ h₀
  simpa using! h₁ x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
