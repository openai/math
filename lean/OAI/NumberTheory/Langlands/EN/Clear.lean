module

public import OAI.NumberTheory.Langlands.EN.GoodWorld
public import OAI.NumberTheory.Langlands.EntropySplit
public import OAI.NumberTheory.Langlands.EN.GoodCost
public import OAI.NumberTheory.Langlands.EN.Geo.Sub
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Subgeometries and clear states

Restriction to a closed convex subgeometry. In particular to states of
height zero; under the split axioms these are closed under taking both
components of the split projection.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K} {V : Type}

namespace Geo.Sub

variable (S : Geo.Sub G)

/-- Inclusion. -/
def inclSolar : Solar S.geo G where
  app := S.incl
  norm _ := rfl
  dist_le _ _ := le_rfl
  map_push _ _ := rfl
  map_tens _ _ := rfl
  map_warm _ _ := rfl

@[simp] lemma inclSolar_apply (x : State S.geo A) : S.inclSolar x = S.incl x := rfl

lemma incl_mem (x : State S.geo A) : S.incl x ∈ S.set A := x.2

instance [Control G] : Control S.geo :=
  ⟨fun B _ f x t e => Control.bound B f (S.incl x) t e⟩

/-- Closed under split projections. -/
def SplitClosed : Prop :=
  ∀ ⦃A B : Lab K⦄, ∀ x ∈ S.set (A.prod B),
    (split x).1 ∈ S.set A ∧ (split x).2 ∈ S.set B

variable {S}

lemma SplitClosed.split_incl (h : S.SplitClosed) (x : State S.geo (A.prod B)) :
    split (S.incl x) = (S.incl (split x).1, S.incl (split x).2) := by
  obtain ⟨ha,hb⟩ := h _ x.2
  exact split_eq_of_le (S.incl x) _ _ (splitProj_min x ⟨_, ha⟩ ⟨_, hb⟩)

lemma SplitClosed.isSplitGeo [Split G] (h : S.SplitClosed) : Split S.geo := by
  refine ⟨fun x y => ?_⟩
  have he := h.split_incl (push (.shuffle ..) (x ⊗ₑ y))
  rw [S.incl_push, S.incl_tens, Split.grouped, h.split_incl, h.split_incl] at he
  exact Prod.ext (S.isometry_incl.injective (congrArg Prod.fst he.symm))
    (S.isometry_incl.injective (congrArg Prod.snd he.symm))

end Geo.Sub

variable (W : World K V) [WorldLaw W]

namespace WorldLaw

lemma goodCost (A : Lab K) :
    GoodCost (fun x : State W.gen A => W.height x) where
  zero := height_zero A
  convex := (convex A).height
  hom := height_hom
  lsc := height_lsc A
  ne_bot x := ((lt_of_le_of_ne bot_le EReal.zero_ne_bot.symm).trans_le (height_nonneg x)).ne'

lemma height_coneAdd_le (x y : State W.gen A) :
    W.height (coneAdd x y) ≤ W.height x + W.height y :=
  (goodCost W A).coneAdd_le x y

lemma height_anchor (A : Lab K) (t : ℝ) : W.height (anchor W.gen A t) = 0 := by
  rw [anchor, height_warm, height_zero]

omit [WorldLaw W] in
lemma height_splitProj [SplitCost W] (x : State W.gen (A.prod B)) :
    W.height (splitProj x) ≤ W.height x := by
  simpa [World.localCost, baseCost] using
    SplitCost.le ∅ (fun _ => 0) (fun _ => isSplit_zero ..) x

lemma height_split [SplitCost W] (x : State W.gen (A.prod B)) :
    W.height (split x).1 + W.height (split x).2 ≤ W.height x := by
  rw [← height_tens]
  exact height_splitProj W x

lemma clear_closed (A : Lab K) :
    IsClosed {x : State W.gen A | W.height x ≤ 0} :=
  (height_lsc A).isClosed_preimage (y := 0)

lemma clear_convex (A : Lab K) :
    GeoConvex {x : State W.gen A | W.height x ≤ 0} := by
  intro x hx y hy t ht ht'
  change W.height x ≤ 0 at hx
  change W.height y ≤ 0 at hy
  change W.height _ ≤ 0
  rw [← EReal.coe_zero] at hx hy
  simpa using (goodCost W A).convex hx hy ht ht'

end WorldLaw

namespace World

open WorldLaw

/-- Height zero subgeometry. -/
def clear : Geo.Sub W.gen where
  set _ := {x | W.height x ≤ 0}
  closed := clear_closed W
  convex := clear_convex W
  zero_mem A := (height_zero A).le
  push_mem e _ hx := (height_push e _).le.trans hx
  tens_mem hx hy := (height_tens _ _).le.trans (add_nonpos hx hy)
  warm_mem t hx := (height_warm _ t).le.trans hx

lemma mem_clear {x : State W.gen A} :
    x ∈ W.clear.set A ↔ W.height x = 0 :=
  ⟨fun h => le_antisymm h (height_nonneg _), fun h => h.le⟩

lemma height_clear (x : State W.clear.geo A) : W.height (W.clear.incl x) = 0 :=
  (mem_clear W).mp x.2

instance : IsCone W.clear.geo := by
  refine W.clear.cone fun A x hx r hr => (mem_clear W).mpr ?_
  rw [(goodCost W A).dilate_eq _ hr, (mem_clear W).mp hx, mul_zero]

lemma splitClosed_clear [SplitCost W] : W.clear.SplitClosed := by
  intro A B x hx
  have h := (height_split W x).trans hx
  exact ⟨(le_add_of_nonneg_right (height_nonneg _)).trans h,
    (le_add_of_nonneg_left (height_nonneg _)).trans h⟩

instance [Split W.gen] [SplitCost W] : Split W.clear.geo :=
  W.splitClosed_clear.isSplitGeo

end World

end OAI.NumberTheory.Langlands.EN
