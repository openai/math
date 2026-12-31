module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore
import OAI.Topology.Langlands.LatticeFiniteLimit

/-!
Rank-level conclusions on core translation (Paper 1, `transfer:kernel`
part (1), not including the degree or kernel statements).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped _root_.Topology ENNReal
open scoped Ac

namespace Sample

variable {R : Arith} {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Laws for the core action. -/
structure Action (s : Sample P G) : Prop where
  eq_act {A : R.Bundle} {F : TimeGroup G → A.Cut} (h : s.IsCoreFamily A F) (z : TimeGroup G) :
    F z = s.act A z (F 1)
  rk_act {A : R.Bundle} {X : A.Cut} (h : s.Core A X) (z : TimeGroup G) :
    rk (s.act A z X) = rk X
  core_inf {A : R.Bundle} {X Y : A.Cut} (h : s.Core A X) (k : s.Core A Y) : s.Core A (X ⊓ Y)
  core_sup {A : R.Bundle} {X Y : A.Cut} (h : s.Core A X) (k : s.Core A Y) : s.Core A (X ⊔ Y)
  act_inf {A : R.Bundle} {X Y : A.Cut} (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    s.act A z (X ⊓ Y) = s.act A z X ⊓ s.act A z Y
  act_sup {A : R.Bundle} {X Y : A.Cut} (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    s.act A z (X ⊔ Y) = s.act A z X ⊔ s.act A z Y
  core_clear {A : R.Bundle} (hA : A.Neutral) {X : A.Cut} (h : A.Clear X) : s.Core A X
  act_clear {A : R.Bundle} (hA : A.Neutral) {X : A.Cut} (h : A.Clear X) (z : TimeGroup G) :
    s.act A z X = X
  clear_of_fixed {A : R.Bundle} {X : A.Cut} (h : s.Core A X)
      (hf : ∀ z, s.act A z X = X) : A.Clear X
  core_top {A : R.Bundle} (hA : A.Neutral) : s.Core A ⊤
  core_bot {A : R.Bundle} (hA : A.Neutral) : s.Core A ⊥
  closed (A : R.Bundle) : IsClosed {X | s.Core A X}
  core_push {A B : R.Bundle} {X : A.Cut} (h : s.Core A X) (hB : B.Neutral)
      {f : Mor A.gen B.gen} (hf : A.Integral B f) : s.Core B (f.push X)
  act_push {A B : R.Bundle} {X : A.Cut} (h : s.Core A X) (hB : B.Neutral)
      {f : Mor A.gen B.gen} (hf : A.Integral B f) (z : TimeGroup G) :
    s.act B z (f.push X) = f.push (s.act A z X)
  core_pull {A B : R.Bundle} {Y : B.Cut} (h : s.Core B Y) (hA : A.Neutral)
      {f : Mor A.gen B.gen} (hf : A.Integral B f) : s.Core A (f.pull Y)
  act_pull {A B : R.Bundle} {Y : B.Cut} (h : s.Core B Y) (hA : A.Neutral)
      {f : Mor A.gen B.gen} (hf : A.Integral B f) (z : TimeGroup G) :
    s.act A z (f.pull Y) = f.pull (s.act B z Y)
  core_tRight {A B : R.Bundle} {X : A.Cut} (h : s.Core A X) (hB : B.Neutral) :
    s.Core (A.tensor B) ((tRight B.gen).sub X)
  act_tRight {A B : R.Bundle} {X : A.Cut} (h : s.Core A X) (hB : B.Neutral) (z : TimeGroup G) :
    s.act (A.tensor B) z ((tRight B.gen).sub X) = (tRight B.gen).sub (s.act A z X)
  core_tLeft {A B : R.Bundle} {Y : B.Cut} (h : s.Core B Y) (hA : A.Neutral) :
    s.Core (A.tensor B) ((tLeft A.gen).sub Y)
  act_tLeft {A B : R.Bundle} {Y : B.Cut} (h : s.Core B Y) (hA : A.Neutral) (z : TimeGroup G) :
    s.act (A.tensor B) z ((tLeft A.gen).sub Y) = (tLeft A.gen).sub (s.act B z Y)
  tendsto_rk_inf {A : R.Bundle} {X Y : A.Cut} (h : s.Core A X) (k : A.Visible Y) :
    Tendsto (fun z => rk (s.act A z X ⊓ Y)) (comap scale (𝓝 0))
      (𝓝 (⨅ z, rk (s.act A z X ⊓ Y)))

namespace Action

open Topology.Langlands

variable {s : Sample P G} (hs : s.Action) {A : R.Bundle} {X Y : A.Cut}

include hs

lemma act_mul [IsTopologicalGroup G] (h : s.Core A X) (z y : TimeGroup G) :
    s.act A (z * y) X = s.act A y (s.act A z X) := by
  simpa only [mul_one] using hs.eq_act (h.family.translate z) y

lemma gap_act (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    gap (s.act A z X) (s.act A z Y) = gap X Y := by
  rw [gap, ← hs.act_inf h k, hs.rk_act h, hs.rk_act (hs.core_inf h k), gap]

lemma dist_act (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    dist (s.act A z X) (s.act A z Y) = dist X Y := by
  rw [dist_eq_rdist, rdist, hs.gap_act h k, hs.gap_act k h, dist_eq_rdist, rdist]

lemma act_le_act (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    s.act A z X ≤ s.act A z Y ↔ X ≤ Y := by
  rw [← gap_eq_zero, hs.gap_act h k, gap_eq_zero]

lemma act_top (hA : A.Neutral) (z : TimeGroup G) : s.act A z ⊤ = ⊤ :=
  eq_of_le_of_rk_ge le_top (hs.rk_act (hs.core_top hA) z).ge

lemma act_bot (hA : A.Neutral) (z : TimeGroup G) : s.act A z ⊥ = ⊥ :=
  (eq_of_le_of_rk_ge bot_le (hs.rk_act (hs.core_bot hA) z).le).symm


variable [Arith.Coherent R] {ι : Sort*} {f : ι → A.Cut}
open scoped RankMetric

lemma core_iSup (hA : A.Neutral) (hf : ∀ i, s.Core A (f i)) :
    s.Core A (⨆ i, f i) :=
  closed_iSup (hs.closed _) (hs.core_bot hA) (fun hx hy => hs.core_sup hx hy) hf

lemma core_iInf (hA : A.Neutral) (hf : ∀ i, s.Core A (f i)) :
    s.Core A (⨅ i, f i) :=
  closed_iInf (hs.closed _) (hs.core_top hA) (fun hx hy => hs.core_inf hx hy) hf

variable [IsTopologicalGroup G]

omit [Arith.Coherent R] in
lemma act_inv_le (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    s.act A z⁻¹ X ≤ Y ↔ X ≤ s.act A z Y := by
  rw [← hs.act_le_act (h.act_core _) k z, ← hs.act_mul h, inv_mul_cancel, h.act_one]

omit [Arith.Coherent R] in
lemma act_le (h : s.Core A X) (k : s.Core A Y) (z : TimeGroup G) :
    s.act A z X ≤ Y ↔ X ≤ s.act A z⁻¹ Y := by
  simpa only [inv_inv] using hs.act_inv_le h k z⁻¹

lemma act_iSup (hA : A.Neutral) (hf : ∀ i, s.Core A (f i)) (z : TimeGroup G) :
    s.act A z (⨆ i, f i) = ⨆ i, s.act A z (f i) := by
  have h := hs.core_iSup hA hf
  have k := hs.core_iSup hA fun i => (hf i).act_core z
  apply le_antisymm
  · rw [hs.act_le h k]
    exact iSup_le fun i => (hs.act_le (hf i) k z).mp (le_iSup (fun j => s.act A z (f j)) i)
  · exact iSup_le fun i => (hs.act_le_act (hf i) h _).mpr (le_iSup ..)

lemma act_iInf (hA : A.Neutral) (hf : ∀ i, s.Core A (f i)) (z : TimeGroup G) :
    s.act A z (⨅ i, f i) = ⨅ i, s.act A z (f i) := by
  have h := hs.core_iInf hA hf
  have k := hs.core_iInf hA fun i => (hf i).act_core z
  apply le_antisymm
  · exact le_iInf fun i => (hs.act_le_act h (hf i) _).mpr (iInf_le ..)
  · rw [← hs.act_inv_le k h]
    exact le_iInf fun i =>
      (hs.act_inv_le k (hf i) z).mpr (iInf_le (fun j => s.act A z (f j)) i)

end Action
end Sample

end OAI.NumberTheory.Langlands.ArithmeticIntersections
