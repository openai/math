module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I P S : Type*} {W : Type}
variable [AddCommGroup P] [PartialOrder P]

theorem Contact.first [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {a b : Cut (Twist I P S)} (h : Contact a b) : OneCut a := by
  cases h with
  | unary => exact .unary _ _
  | seam h => exact .seam h _
  | separated h => exact .seam h _

theorem Contact.second [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    {a b : Cut (Twist I P S)} (h : Contact a b) : OneCut b := by
  cases h with
  | unary => exact .unary _ _
  | seam => exact .unary _ _
  | separated h => exact .seam h _

namespace Inertia

theorem ge [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [Mass S W] [IsOrderedAddMonoid W] {C : Type*} [Category* C] [Abelian C]
    {R : ChDiagram (Twist I P S) C} {lo hi : I → W} (h : Inertia lo hi R)
    (D : Twist I P S) : (R.obj D).IsGE 0 := by
  simpa using h.lower (D := D) Twist.bigOn_empty

theorem le [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [Mass S W] [IsOrderedAddMonoid W] {C : Type*} [Category* C] [Abelian C]
    {R : ChDiagram (Twist I P S) C} {lo hi : I → W} (h : Inertia lo hi R)
    (D : Twist I P S) : (R.obj D).IsLE (Nat.card I) := by
  simpa using h.upper (D := D) Twist.bigOn_empty

theorem weaken [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S] [PartialOrder S]
    [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [Mass S W] [IsOrderedAddMonoid W] {C : Type*} [Category* C] [Abelian C]
    {R : ChDiagram (Twist I P S) C} {lo hi : I → W} (h : Inertia lo hi R)
    {lo' hi'} (hl : lo ≤ lo') (hu : hi ≤ hi') : Inertia lo' hi' R where
  lower hw := h.lower (hw.mono (fun _ _ => hl _))
  upper hw := h.upper (hw.mono (fun _ _ => hu _))

theorem ge_one_of_width [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W]
    [PartialOrder W] [Mass P W] [Mass S W] [IsOrderedAddMonoid W] {C : Type*} [Category* C]
    [Abelian C] {R : ChDiagram (Twist I P S) C} {lo hi : I → W} (h : Inertia lo hi R)
    {D : Twist I P S} {i} (hw : D.width i ≤ -(lo i)) :
    (R.obj D).IsGE 1 := by
  simpa using h.lower (U := {i}) (D := D) (by simpa using (le_neg.mpr hw))

theorem lower_of_null [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W]
    [PartialOrder W] [Mass P W] [Mass S W] [IsOrderedAddMonoid W] {C : Type*} [Category* C]
    [Abelian C] {R : ChDiagram (Twist I P S) C} {lo hi : I → W} (h : Inertia lo hi R)
    {D : Twist I P S} (hn : D.Null) (U : Set I)
    (hw : ∀ i ∈ U, D.width i ≤ -(lo i)) : (R.obj D).IsGE U.ncard :=
  h.lower (hn.neg.bigOn_iff.mpr (fun i hi => by simpa using le_neg.mpr (hw i hi)))

theorem upper_of_null [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W]
    [PartialOrder W] [Mass P W] [Mass S W] [IsOrderedAddMonoid W] {C : Type*} [Category* C]
    [Abelian C] {R : ChDiagram (Twist I P S) C} {lo hi : I → W} (h : Inertia lo hi R)
    {D : Twist I P S} (hn : D.Null) (U : Set I)
    (hw : ∀ i ∈ U, hi i ≤ D.width i) :
    (R.obj D).IsLE (Nat.card I - (U.ncard : ℤ)) :=
  h.upper (hn.bigOn_iff.mpr hw)

theorem acyclic [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W] [IsOrderedAddMonoid W]
    {C : Type*} [Category* C] [Abelian C] {R : ChDiagram (Twist I P S) C} {lo hi : I → W}
    (h : Inertia lo hi R) {D : Twist I P S} {U V : Set I}
    (hl : (-D).BigOn U lo) (hu : D.BigOn V hi)
    (hc : Nat.card I < U.ncard + V.ncard) : (R.obj D).Acyclic := by
  intro j
  by_cases hj : j < U.ncard
  · exact (CochainComplex.isGE_iff _ _).mp (h.lower hl) _ hj
  · exact (CochainComplex.isLE_iff _ _).mp (h.upper hu) _ (by lia)

end Inertia

@[simp] theorem Atlas.rays_ray [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S]
    [SeamFlip S] [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    [IsOrderedAddMonoid W] (A : Atlas P) (i : I) (b w) :
    (A.rays I S).ray i b w = Twist.unary i (A.ray b w) := rfl

@[simp] theorem Atlas.rays_rayCut [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S]
    [PartialOrder S] [IsOrderedAddMonoid S] [Apart S] [Nulls S]
    [SeamFlip S] [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    [IsOrderedAddMonoid W] (A : Atlas P) (i : I) (b w) :
    (A.rays I S).rayCut i b w = unaryCut i (A.cut b w) := rfl

variable [IsOrderedAddMonoid P] [Apart P] [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]

@[simp] theorem Atlas.seam_bump [Apart S] [Nulls S] [SeamFlip S]
    [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]
    [IsOrderedAddMonoid W] (A : Atlas P) [Finite I]
    (c w) : ((A.rays I S).bump c w).seam = 0 := by
  let := Fintype.ofFinite I
  simp [RayData.bump_eq]

theorem Atlas.pole_bump [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W]
    [PartialOrder W] [Mass P W] [Mass S W] [IsOrderedAddMonoid W] (A : Atlas P)
    [Finite I] (c w) (i) : ((A.rays I S).bump c w).pole i =
    ∑ b ∈ (c i).toFinset, A.ray b w := by
  let := Fintype.ofFinite I
  classical
  rw [RayData.bump_eq,Twist.pole_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [h.symm]
  · simp

variable [Apart S] [Nulls S] [SeamFlip S] [AddCommGroup W] [PartialOrder W] [Mass P W] [Mass S W]

theorem IsFrame.weaken_rules [IsOrderedAddMonoid W] {C : Type*} [Category* C] [Abelian C]
    {R : ChDiagram (Twist I P S) C} {lo hi : I → W} {G : Rules (Twist I P S)}
    (h : IsFrame lo hi G R) {G' : Rules (Twist I P S)}
    (hg : ∀ ⦃a b g⦄, G' a b g → G a b g) :
    IsFrame lo hi G' R where
  toInertia := h.toInertia
  cr := h.cr
  single := h.single
  contact := h.contact
  pair hh := h.pair (hg hh)
  guard hh := h.guard (hg hh)

variable [IsOrderedAddMonoid W]

namespace Atlas

variable (A : Atlas P) [Finite I]

@[simp] theorem null_bump (c w) : ((A.rays I S).bump c w).Null := by
  simp [Twist.Null]

theorem width_bump (c w) (i) : ((A.rays I S).bump c w).width i =
    (c i).toFinset.card • w := by simp [Twist.width,pole_bump]

theorem le_width_bump (c) {w} (hw : 0 ≤ w) (i) : w ≤ ((A.rays I S).bump c w).width i := by
  obtain ⟨b,hb⟩ := (c i).2
  have hb' : b ∈ (c i).toFinset := by simpa
  rw [width_bump, ← Finset.sum_const]
  exact Finset.single_le_sum (f := fun _ => w) (fun _ _ => hw) hb'

variable [SeamSite S] [IsDirectedOrder W]

theorem wideWith_high (m : I → W) :
    ∀ᶠ D in (A.rays I S).high, D.WideWith m := by
  rw [RayData.eventually_high]
  intro D c
  obtain ⟨w,h0,h⟩ := D.exists_wideWith_gain m
  exact (eventually_ge_atTop w).mono fun _ hw => h _ (A.null_bump _ _)
    (fun _ => hw.trans (A.le_width_bump _ (h0.trans hw) _))

theorem wide_high : ∀ᶠ D in (A.rays I S).high, D.Wide :=
  A.wideWith_high 0

end Atlas

theorem Twist.WideWith.add_bump [Finite I] {D : Twist I P S} {m} (h : D.WideWith m)
    (A : Atlas P) (c) {w} (hw : 0 ≤ w) : (D + (A.rays I S).bump c w).WideWith m :=
  h.add_null (A.null_bump _ _) (width_nonneg (map_nonneg _ hw))

variable {C : Type*} [Category* C] [Abelian C]
variable {R : ChDiagram (Twist I P S) C} {lo hi : I → W} {G : Rules (Twist I P S)}

namespace Inertia

variable (h : Inertia lo hi R)
include h

theorem inZero {D : Twist I P S} (hw : D.WideWith hi) : InZero (R.obj D) :=
  ⟨h.ge _,by simpa using h.upper hw.big⟩

theorem concentratedHigh [Finite I] [SeamSite S] [IsDirectedOrder W] (A : Atlas P) :
    (A.rays I S).ConcentratedHigh R :=
  (A.wideWith_high hi).mono (fun _ hw => h.inZero hw)

end Inertia

theorem Chinese.recovers (h : Chinese R) (A : Atlas P) : (A.rays I S).Recovers R :=
  by
    intro i x y d
    rw [A.rays_rayCut,A.rays_rayCut]
    exact h i (p := A.cut false x) (q := A.cut true y) (A.apart_cut x y) d

namespace IsFrame

variable (h : IsFrame lo hi G R)
include h

theorem weaken {lo' hi'} (hl : lo ≤ lo') (hu : hi ≤ hi') :
    IsFrame lo' hi' G R where
  toInertia := h.toInertia.weaken hl hu
  cr := h.cr
  single := h.single
  contact := h.contact
  pair := h.pair
  guard := h.guard

theorem recovers (A : Atlas P) : (A.rays I S).Recovers R := h.cr.recovers A

end IsFrame

section

variable [Finite I] [LinearOrder I] {X : Sh I (Twist I P S) C}

theorem Inertia.concentrated (h : Inertia lo hi (RΓ X))
    {D : Twist I P S} (hw : D.WideWith hi) : Concentrated X D := h.inZero hw

end

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
