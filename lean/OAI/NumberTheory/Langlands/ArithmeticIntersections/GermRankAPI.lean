module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermCut
public import OAI.Combinatorics.Langlands.GapConnection
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Germ rank API

Properties of the lattice `γ.UCut` from the local lengths at a germ.
`GermRankAPI` singles out the few inputs dependent on local lengths theory;
derive e.g. push/pull calculus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped Ac

/-- Interface to local lengths theory for `UCut`. -/
class GermRankAPI : Prop where
  tendsto_rk {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
    {X : PIndex P → R.C} (h : γ.Valid X) (U : ∀ i, Sb (X i)) :
    Tendsto (fun i => i.2.scaledLen (U i).obj) γ.filter (𝓝 (rk (γ.cutOf U)))
  tendsto_rk_top {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
    {X : PIndex P → R.C} (h : γ.Valid X) :
    Tendsto (fun i => i.2.scaledLen (X i)) γ.filter (𝓝 (rk (⊤ : γ.UCut X)))
  rk_bot {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
    {X : PIndex P → R.C} (h : γ.Valid X) : rk (⊥ : γ.UCut X) = 0
  gap_push_pull {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
    {X Y : PIndex P → R.C} (hx : γ.Valid X) (hy : γ.Valid Y)
    (f : ∀ i, Mor (X i) (Y i)) (U : ∀ i, Sb (X i)) (V : ∀ i, Sb (Y i)) :
    gap (γ.cutOf fun i => (f i).push (U i)) (γ.cutOf V) =
      gap (γ.cutOf U) (γ.cutOf fun i => (f i).pull (V i))

namespace ReturnGerm.Valid

open Combinatorics.Langlands

export GermRankAPI (tendsto_rk tendsto_rk_top rk_bot gap_push_pull)

variable [GermRankAPI] {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
variable {X Y Z : PIndex P → R.C}
variable (hx : γ.Valid X)
include hx

lemma tendsto_gap (U V : ∀ i, Sb (X i)) :
    Tendsto (fun i => i.2.scaledGap (U i) (V i)) γ.filter
      (𝓝 (gap (γ.cutOf U) (γ.cutOf V))) := by
  simp only [PPoint.scaledGap, Arith.Place.Eval.gap, sub_div]
  exact (hx.tendsto_rk U).sub (hx.tendsto_rk (fun i => U i ⊓ V i))

lemma tendsto_dist (U V : ∀ i, Sb (X i)) :
    Tendsto (fun i => i.2.evaluation.dx (U i) (V i) / deltaPrime i.2.1) γ.filter
      (𝓝 (dist (γ.cutOf U) (γ.cutOf V))) := by
  simp only [Arith.Place.Eval.dx, add_div]
  exact (hx.tendsto_gap U V).add (hx.tendsto_gap V U)

lemma lim_rk (U : ∀ i, Sb (X i)) :
    γ.lim (fun i => i.2.scaledLen (U i).obj) = rk (γ.cutOf U) :=
  (hx.tendsto_rk U).limUnder_eq

lemma lim_gap (U V : ∀ i, Sb (X i)) :
    γ.lim (fun i => i.2.scaledGap (U i) (V i)) = gap (γ.cutOf U) (γ.cutOf V) :=
  (hx.tendsto_gap U V).limUnder_eq

lemma cutOf_le {U V : ∀ i, Sb (X i)} (h : ∀ᶠ i in γ.filter, U i ≤ V i) :
    γ.cutOf U ≤ γ.cutOf V := by
  rw [← gap_eq_zero]
  refine tendsto_nhds_unique (hx.tendsto_gap ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with i hi
  simp only [PPoint.scaledGap, Arith.Place.Eval.gap, inf_of_le_left hi, sub_self, zero_div]

lemma cutOf_eq {U V : ∀ i, Sb (X i)} (h : ∀ᶠ i in γ.filter, U i = V i) :
    γ.cutOf U = γ.cutOf V :=
  le_antisymm (hx.cutOf_le (h.mono fun _ => Eq.le)) (hx.cutOf_le (h.mono fun _ => Eq.ge))

lemma rk_nonneg (a : γ.UCut X) : 0 ≤ rk a := hx.rk_bot ▸ rk_mono bot_le

lemma gap_bot (a : γ.UCut X) : gap a ⊥ = rk a := by rw [gap, inf_bot_eq, hx.rk_bot, sub_zero]

variable (hy : γ.Valid Y) (f : ∀ i, Mor (X i) (Y i))
include hy

lemma push_cutOf (U : ∀ i, Sb (X i)) :
    γ.push f (γ.cutOf U) = γ.cutOf (fun i => (f i).push (U i)) := by
  have h (V : ∀ i, Sb (Y i)) : gap (γ.push f (γ.cutOf U)) (γ.cutOf V) =
      gap (γ.cutOf (fun i => (f i).push (U i))) (γ.cutOf V) := by
    rw [push, mapCut, hx.gap_push_pull hy, hx.gap_push_pull hy, cutOf_out]
  exact le_antisymm (gap_eq_zero.mp ((h _).trans (gap_self _)))
    (gap_eq_zero.mp ((h _).symm.trans (gap_self _)))

lemma pull_cutOf (V : ∀ i, Sb (Y i)) :
    γ.pull f (γ.cutOf V) = γ.cutOf (fun i => (f i).pull (V i)) := by
  have h (U : ∀ i, Sb (X i)) : gap (γ.cutOf U) (γ.pull f (γ.cutOf V)) =
      gap (γ.cutOf U) (γ.cutOf (fun i => (f i).pull (V i))) := by
    rw [pull, mapCut, ← hx.gap_push_pull hy, ← hx.gap_push_pull hy, cutOf_out]
  exact le_antisymm (gap_eq_zero.mp ((h _).symm.trans (gap_self _)))
    (gap_eq_zero.mp ((h _).trans (gap_self _)))

lemma gc : GapConnection (γ.push f) (γ.pull f) := by
  intro a b
  obtain ⟨U, rfl⟩ := γ.surjective_cutOf a
  obtain ⟨V, rfl⟩ := γ.surjective_cutOf b
  rw [hx.push_cutOf hy, hx.pull_cutOf hy]
  exact hx.gap_push_pull hy ..

lemma push_top (h : ∀ᶠ i in γ.filter, (f i).Epic) : γ.push f ⊤ = ⊤ := by
  rw [← cutOf_top, hx.push_cutOf hy, ← cutOf_top]
  exact hy.cutOf_eq (h.mono fun i hi => (f i).push_top.trans hi.range)

lemma pull_bot (h : ∀ᶠ i in γ.filter, (f i).Monic) : γ.pull f ⊥ = ⊥ := by
  rw [← cutOf_bot, hx.pull_cutOf hy, ← cutOf_bot]
  exact hx.cutOf_eq (h.mono fun i hi => (f i).pull_bot.trans hi.ker)

lemma seq_push (hz : γ.Valid Z) (g : ∀ i, Mor (Y i) (Z i)) (a : γ.UCut X) :
    γ.push (fun i => f i ≫ₐ g i) a = γ.push g (γ.push f a) := by
  obtain ⟨U, rfl⟩ := γ.surjective_cutOf a
  rw [hx.push_cutOf hz, hx.push_cutOf hy, hy.push_cutOf hz]
  simp only [Mor.seq_push]

lemma seq_pull (hz : γ.Valid Z) (g : ∀ i, Mor (Y i) (Z i)) (a : γ.UCut Z) :
    γ.pull (fun i => f i ≫ₐ g i) a = γ.pull f (γ.pull g a) := by
  obtain ⟨U, rfl⟩ := γ.surjective_cutOf a
  rw [hx.pull_cutOf hz, hy.pull_cutOf hz, hx.pull_cutOf hy]
  simp only [Mor.seq_pull]

end ReturnGerm.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections
