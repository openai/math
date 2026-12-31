module

import Mathlib.RingTheory.Algebraic.Cardinality
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tab
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Pattern

/-!
# Size of reading alphabets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Tab

open Cardinal Filter
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

lemma dense {X Y : Type} [MetricSpace Y] (h : Tab 0 X)
    {f : X → Y} (hf : DenseRange f) : Tab 0 Y := by
  have hw (y : Y) : ∃ s : ℕ → X, Tendsto (f ∘ s) atTop (𝓝 y) := by
    obtain ⟨t, ht, hl⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using ht
    exact ⟨s, hl.congr fun n => (hs n).symm⟩
  choose s hs using hw
  exact h.copies.pull s fun x y he => tendsto_nhds_unique (he ▸ hs x) (hs y)

lemma padic : Tab 0 ℚ_[p] :=
  dense countable (Padic.denseRange_ratCast p)

lemma qpbar : Tab 0 (QpBar p) :=
  (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
    (max_le (padic p) (bits_big _))

lemma cp : Tab 0 (Cp p) :=
  (qpbar p).dense (Cp.denseRange p)

lemma tilt : Tab 0 (Tilt p (Cp p)) :=
  (cp p).copies.pull Tilt.val fun _ _ h => Tilt.ext (congrFun h)

lemma ainf : Tab 0 (AinfC p) := by
  have h : Tab 0 (unitBall (Tilt p (Cp p))) :=
    (tilt p).pull Subtype.val Subtype.val_injective
  exact h.copies.pull WittVector.coeff fun _ _ h => WittVector.ext (congrFun h)

lemma hopper : Tab 0 (Hopper p) := by
  have : Countable (AlgClosure ℚ) := mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ _).trans (max_le mk_le_aleph0 le_rfl))
  exact (qpbar p).copies.pull _ DFunLike.coe_injective

lemma plane : Tab 0 Measurements.Plane :=
  (real.prod real).pull (fun q => (q.re,q.im)) (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

lemma radio (X : Type) [Finite X] : Tab 1 (Measurements.Reading p X) := by
  have h : Tab 1 (Submodule (AinfC p) (X → AinfC p)) :=
    (ainf p).copies.set.pull _ SetLike.coe_injective
  exact ((h.onBits real).prod real.next).pull (fun r => (r.ball,r.weight))
    (by rintro ⟨⟩ ⟨⟩ he; cases he; rfl)

end Tab
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
