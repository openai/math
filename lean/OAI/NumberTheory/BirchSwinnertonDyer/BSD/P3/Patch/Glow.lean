module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Lamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Comparing windows on vector flows

A comparison of *base points* which descends through slot projection to
the ordinary levels has **canonical** descents (among flows). So respecting
window actions at the levels is a property of this comparison. It then
respects window actions on every live-slot descent.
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

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}
variable [HasVectors P] [HasVectors Q] [HasVectors R]
variable [IsIdempotentComplete P] [IsIdempotentComplete Q] [IsIdempotentComplete R]
variable {ps ps' : List (Cut T)} {qs : List (Cut U)} {us : List (Cut V)}

-- Keep the full hypotheses on the ambient geometry, even for more basic lemmas;
-- optimizing separately (possibly asymmetric subsets of three sets of typeclasses)
-- would add considerable clutter.

/-- Descent of a point function to a flow between slots. -/
structure Duct (r : RayData I A T) (s : RayData J B U) (f : Pt X → Pt Y)
    (g : Pt (QSlot X ps) → Pt (QSlot Y qs)) : Prop extends Pt.Flow r s g where
  commute (v) : g (v.ap (π X ps)) = (f v).ap (π Y qs)


variable {f : Pt X → Pt Y} {g : Pt Y → Pt Z}
variable {f' f'' : Pt (QSlot X ps) → Pt (QSlot Y qs)}
variable {g' : Pt (QSlot Y qs) → Pt (QSlot Z us)}

namespace Duct

theorem trans {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K]
    [LinearOrder K] {T U V : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U] [AddCommGroup V] [Preorder V]
    [IsOrderedAddMonoid V] {P Q R : Type*} [Category.{v} P] [Category.{v} Q] [Category.{v} R]
    [Preadditive P] [Preadditive Q] [Preadditive R] {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)}
    {Z : Sh K V (Obj R)} {A B H : Type} [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [IsDirectedOrder A] [AddCommGroup B] [PartialOrder B]
    [IsOrderedAddMonoid B] [IsDirectedOrder B] [AddCommGroup H] [PartialOrder H]
    [IsOrderedAddMonoid H] [IsDirectedOrder H] {r : RayData I A T} {s : RayData J B U}
    {t : RayData K H V} [HasVectors P] [HasVectors Q] [HasVectors R] [IsIdempotentComplete P]
    [IsIdempotentComplete Q] [IsIdempotentComplete R] {ps : List (Cut T)} {qs : List (Cut U)}
    {us : List (Cut V)} {f : Pt X → Pt Y} {g : Pt Y → Pt Z}
    {f' : Pt (QSlot X ps) → Pt (QSlot Y qs)} {g' : Pt (QSlot Y qs) → Pt (QSlot Z us)}
    (hf : Duct r s f f') (hg : Duct s t g g') :
    Duct r t (g ∘ f) (g' ∘ f') :=
  ⟨hf.toFlow.trans hg.toFlow, fun v => by simp [hf.commute,hg.commute]⟩

theorem restriction {I : Type} [Finite I] [LinearOrder I] {T : Type} [AddCommGroup T]
    [Preorder T] [IsOrderedAddMonoid T] {P : Type*} [Category.{v} P] [Preadditive P]
    {X : Sh I T (Obj P)} {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsDirectedOrder A] [HasVectors P] [IsIdempotentComplete P] {ps ps' : List (Cut T)}
    (r : RayData I A T) (e : Restr X ps ps') :
    Duct r r id (Pt.ap (res _ _ _ e)) :=
  ⟨Pt.flow_ap .., fun v => by rw [← Pt.ap_comp, π_res]; rfl⟩

theorem deg {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] {T U : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [AddCommGroup U] [Preorder U]
    [IsOrderedAddMonoid U] {P Q : Type*} [Category.{v} P] [Category.{v} Q] [Preadditive P]
    [Preadditive Q] {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {A B : Type} [AddCommGroup A]
    [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A] [AddCommGroup B]
    [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B] {r : RayData I A T}
    {s : RayData J B U} [HasVectors P] [HasVectors Q] [IsIdempotentComplete P]
    [IsIdempotentComplete Q] {ps : List (Cut T)} {qs : List (Cut U)} {f : Pt X → Pt Y}
    {f' : Pt (QSlot X ps) → Pt (QSlot Y qs)}
    (hf : Duct r s f f') (v) :
    (f' v).deg = (f ⟨v.deg,0⟩).deg :=
  (hf.toFlow.congr_deg (by rfl)).trans (congrArg Pt.deg (hf.commute _))

omit [IsIdempotentComplete P] [IsIdempotentComplete Q] in
theorem eq [IsIdempotentComplete P] [IsIdempotentComplete Q] {ps : List (Cut T)}
    {qs : List (Cut U)} {f : Pt X → Pt Y} {f' f'' : Pt (QSlot X ps) → Pt (QSlot Y qs)}
    (hf : Duct r s f f') (hf' : Duct r s f f'')
    (hx : IsPMat r X) (hy : IsPMat s Y)
    (hp : Regular X ps) (hq : Regular Y qs) : f' = f'' :=
  funext (Pt.eq_slot hx hp (hy.qslot hq).toIsWeak hf.toFlow hf'.toFlow
    fun v => (hf.commute v).trans (hf'.commute v).symm)

theorem square {qs'} {k : Pt (QSlot X ps') → Pt (QSlot Y qs')}
    (hf : Duct r s f f') (hk : Duct r s f k)
    (hx : IsPMat r X) (hy : IsPMat s Y)
    (hp : Regular X ps) (hq : Regular Y qs')
    (ep : Restr X ps ps') (eq : Restr Y qs qs') (v) :
    k (v.ap (res _ _ _ ep)) = (f' v).ap (res _ _ _ eq) :=
  congrFun (((restriction r ep).trans hk).eq (hf.trans (restriction s eq)) hx hy hp hq) v

omit [IsIdempotentComplete P] [IsIdempotentComplete Q] in
theorem intertwine [IsIdempotentComplete P] [IsIdempotentComplete Q] {ps : List (Cut T)}
    {qs : List (Cut U)} {f : Pt X → Pt Y} {f' : Pt (QSlot X ps) → Pt (QSlot Y qs)}
    (hf : Duct r s f f')
    (hx : IsPMat r X) (hy : IsPMat s Y)
    (hp : Regular X ps) (hq : Regular Y qs)
    {u : End (QSlot X ps)} {w : End (QSlot Y qs)}
    (h : ∀ v, f' ((v.ap (π _ _)).ap u) = ((f v).ap (π _ _)).ap w) (x) :
    f' (x.ap u) = (f' x).ap w :=
  Pt.eq_slot hx hp (hy.qslot hq).toIsWeak
    ((Pt.flow_ap r u).trans hf.toFlow) (hf.toFlow.trans (Pt.flow_ap s w))
    (fun v => by rw [h, hf.commute]) x

end Duct

/-- A tower on a projective diagram, regular. -/
structure Wick (r : RayData I A T) (X : Sh I T (Obj P)) where
  pm : IsPMat r X
  a : Cut T
  reg : Reg X a
  op : TowerEnd X [a]

variable (x : Wick r X) (y : Wick s Y) (z : Wick t Z)

def Skylight.wick (u : Skylight N X) (hx : IsPMat r X) (i : I) (a : N.P.A) : Wick r X :=
  ⟨hx,_, u.reg i, u.op i a⟩

namespace Wick

abbrev cuts (n : ℕ) := level [x.a] n

omit [HasVectors P] [IsIdempotentComplete P] in
theorem regular {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsDirectedOrder A] {r : RayData I A T} [HasVectors P] [IsIdempotentComplete P]
    (x : Wick r X)
    (n) : Regular X (x.cuts n) :=
  regular_singleton.mpr (x.reg.nsmul n)

omit [HasVectors P] [IsIdempotentComplete P] in
theorem live {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsDirectedOrder A] {r : RayData I A T} [HasVectors P] [IsIdempotentComplete P]
    (x : Wick r X)
    (n) : Live X [x.a] (x.cuts n) := .level _ _ _

abbrev act (hp : Live X [x.a] ps) (v) := Pt.ap (TowerEnd.slot ps hp x.op) v

abbrev run (n) := x.act (x.live n)

omit [HasVectors P] [IsIdempotentComplete P] in
theorem act_res {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsDirectedOrder A] {r : RayData I A T} [HasVectors P] [IsIdempotentComplete P]
    {ps ps' : List (Cut T)} (x : Wick r X)
    (hp : Live X [x.a] ps) (e : Restr X ps ps') (v) :
    x.act (hp.res e) (v.ap (res _ _ _ e)) = (x.act hp v).ap (res _ _ _ e) := by
  rw [act, act, ← Pt.ap_comp, ← Pt.ap_comp, TowerEnd.res_slot]

end Wick

/-- Descent available at each level. -/
def Wired (f : Pt X → Pt Y) : Prop :=
  ∀ n, ∃ f' : Pt (QSlot X (x.cuts n)) → Pt (QSlot Y (y.cuts n)), Duct r s f f'

/-- Descent intertwines window operations. -/
def Glow (f : Pt X → Pt Y) : Prop :=
  ∀ n, ∃ f', Duct r s f f' ∧ ∀ v, f' (x.run n v) = y.run n (f' v)

variable {x y z}

theorem Wired.trans (hf : Wired x y f) (hg : Wired y z g) :
    Wired x z (g ∘ f) := fun n =>
  let ⟨_,a⟩ := hf n
  let ⟨_,b⟩ := hg n
  ⟨_,a.trans b⟩

namespace Glow

theorem wired (hf : Glow x y f) : Wired x y f := fun n => (hf n).imp fun _ => And.left

theorem trans (hf : Glow x y f) (hg : Glow y z g) : Glow x z (g ∘ f) := by
  intro n
  obtain ⟨_,a,h⟩ := hf n
  obtain ⟨_,b,j⟩ := hg n
  exact ⟨_, a.trans b, fun v => by dsimp only [Function.comp_apply]; rw [h,j]⟩

theorem act (hf : Glow x y f) (d : Duct r s f f')
    (hp : Regular X ps) (hq : Regular Y qs)
    (lp : Live X [x.a] ps) (lq : Live Y [y.a] qs) (v) :
    f' (x.act lp v) = y.act lq (f' v) := by
  refine d.intertwine x.pm y.pm hp hq (fun w => ?_) v
  change f' (x.act lp _) = y.act lq _

  obtain ⟨i,hi⟩ := lp.exists_level
  obtain ⟨j,hj⟩ := lq.exists_level
  let n := max i j
  have ep : Restr X (x.cuts n) ps := (Restr.level _ _ (le_max_left i j)).trans hi
  have eq : Restr Y (y.cuts n) qs := (Restr.level _ _ (le_max_right i j)).trans hj
  obtain ⟨k,hk,h⟩ := hf n
  unfold Wick.run at h
  rw [← π_res _ _ _ ep, ← π_res _ _ _ eq, Pt.ap_comp, Pt.ap_comp,
    x.act_res (x.live n), y.act_res (y.live n),
    hk.square d x.pm y.pm (x.regular _) hq ep eq, h, hk.commute]

theorem run (hf : Glow x y f) {n} {k}
    (d : Duct r s f k) (v) :
    k (x.run n v) = y.run n (k v) :=
  hf.act d (x.regular _) (y.regular _) _ _ v

end Glow

variable {e : I ↪ K} {ρ : N.P.A → L.P.A}
variable {u : Skylight N X} {w : Skylight L Z}

section

variable [Vec.Push F] {S : Txn F σ X Z} (rays : σ.Rays r t)

omit [HasVectors P] [HasVectors R] [IsIdempotentComplete P] [IsIdempotentComplete R]
    [Vec.Push F] in
theorem duct_txn {A H : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsDirectedOrder A] [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H]
    [IsDirectedOrder H] {r : RayData I A T} {t : RayData K H V} [HasVectors P] [HasVectors R]
    [IsIdempotentComplete P] [IsIdempotentComplete R] {ps : List (Cut T)} {us : List (Cut V)}
    [Vec.Push F] {S : Txn F σ X Z} (rays : σ.Rays r t)
    {D : Txn F σ (QSlot X ps) (QSlot Z us)}
    (h : S.NatRel D (π _ _) (π _ _)) :
    Duct r t S.pt D.pt :=
  ⟨D.flow rays, fun v => (h.pt v).symm⟩

include rays

theorem wired_txn (desc : ∀ n, S.Descends (x.cuts n) (z.cuts n)) :
    Wired x z S.pt := fun n =>
  let ⟨_,h⟩ := desc n
  ⟨_, duct_txn rays h⟩

theorem Lamp.glow (h : Lamp u w e ρ S) (hx : IsPMat r X) (hz : IsPMat t Z) (i a) :
    Glow (u.wick hx i a) (w.wick hz (e i) (ρ a)) S.pt := by
  intro n
  obtain ⟨D,d,h⟩ := h i n
  exact ⟨_, duct_txn rays d, fun v => ((h a).pt v).symm⟩

theorem Glow.towerRel [VectorSpan P] [VectorSpanned P] [VectorSpan R] [Vec.SpanPush F]
    (h : Glow x z S.pt) : S.TowerRel x.op z.op := by
  intro ps us hp hu lp lu D d
  exact Txn.natRel_pt rays (z.pm.qslot hu).toIsWeak (x.pm.qslot hp).spannedHigh
    (x.pm.qslot hp).spannedHigh (fun v => (h.act (duct_txn rays d) hp hu lp lu v).symm)

end

variable [Vec.Prod μ] {S : Stack μ τ X Y Z}
variable (rr : ∀ y, (τ.right y).Rays r t)

omit [HasVectors P] [HasVectors Q] [HasVectors R] [IsIdempotentComplete P]
    [IsIdempotentComplete Q] [IsIdempotentComplete R] [Vec.Prod μ] in
theorem duct_stack {A H : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    [IsDirectedOrder A] [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H]
    [IsDirectedOrder H] {r : RayData I A T} {t : RayData K H V} [HasVectors P] [HasVectors Q]
    [HasVectors R] [IsIdempotentComplete P] [IsIdempotentComplete Q] [IsIdempotentComplete R]
    {ps : List (Cut T)} {qs : List (Cut U)} {us : List (Cut V)} [Vec.Prod μ]
    {S : Stack μ τ X Y Z} (rr : ∀ y, (τ.right y).Rays r t)
    {D : Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z us)}
    (h : S.NatRel D (π _ _) (π _ _) (π _ _)) (v) :
    Duct r t (S.pt · v) (D.pt · (v.ap (π _ _))) :=
  ⟨D.flow_right _ (rr _), fun _ => (h.pt _ _).symm⟩

include rr

theorem wired_stack (desc : ∀ n, S.Descends (x.cuts n) [] (z.cuts n)) (v) :
    Wired x z (S.pt · v) := fun n =>
  let ⟨_,h⟩ := desc n
  ⟨_, duct_stack rr h v⟩

theorem Lamp₂.glow (h : Lamp₂ u w e ρ S) (hx : IsPMat r X) (hz : IsPMat t Z) (i a v) :
    Glow (u.wick hx i a) (w.wick hz (e i) (ρ a)) (S.pt · v) := by
  intro n
  obtain ⟨D,d,h⟩ := h i n
  refine ⟨_, duct_stack rr (qs := []) d v, fun x => ?_⟩
  simpa using! ((h a).pt x (v.ap (π _ []))).symm

variable (rl : ∀ x, (τ.left x).Rays s t)
variable [VectorSpan P] [VectorSpanned P] [VectorSpan Q] [VectorSpanned Q] [VectorSpan R]
variable [Vec.SpanProd μ]
include rl

theorem natRel_stack (h : ∀ v, Glow x z (S.pt · v)) (hy : IsPMat s Y)
    (hp : Regular X ps) (hq : Regular Y qs) (hu : Regular Z us)
    {D : Stack μ τ (QSlot X ps) (QSlot Y qs) (QSlot Z us)}
    (d : S.NatRel D (π _ _) (π _ _) (π _ _)) (lp lu) :
    D.NatRel D (TowerEnd.slot ps lp x.op) (𝟙 _) (TowerEnd.slot us lu z.op) := by
  have hz := (z.pm.qslot hu).toIsWeak
  have hx := (x.pm.qslot hp).spannedHigh
  have hy' := (hy.qslot hq).spannedHigh
  refine Stack.natRel_pt rl rr hz hx hy' hx hy' (fun a b => ?_)
  rw [Pt.ap_id]
  exact Pt.eq_slot hy hq hz ((D.flow_left a (rl _)).trans (Pt.flow_ap _ _))
    (D.flow_left _ (rl _)) (fun v => ((h v).act (duct_stack rr d v) hp hu lp lu a).symm) b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch
