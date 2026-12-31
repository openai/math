module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD

/-!
# Pixel: hyper eligibility

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] {I : ℕ → Type}

def HEligible (a b c : HD I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, Eligible (a.rep n i) (b.rep n i) (c.rep n i)

lemma heligible_iff {a b c : HD I K} {x y z : RowSeq I (Paint K)}
    (ha : Draw a x) (hb : Draw b y) (hc : Draw c z) :
    HEligible a b c ↔ ∀ᶠ n in uf.f, ∀ i, Eligible (x n i) (y n i) (z n i) := by
  unfold HEligible Twist.rep
  apply eventually_congr
  filter_upwards [draw_iff.mp ha, draw_iff.mp hb, draw_iff.mp hc] with n hx hy hz
  simp only [hx, hy, hz]

namespace Slices

@[scoped ultra_rule] lemma reel_eligible {a b c : HD I K} {x y z : RowSeq I (Paint K)}
    (ha : Draw a x) (hb : Draw b y) (hc : Draw c z) :
    HEligible (reel ha) (reel hb) (reel hc) ↔
      ∀ᶠ n in uf.f, ∀ i, Eligible (x n i) (y n i) (z n i) :=
  heligible_iff ha hb hc

end Slices

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
