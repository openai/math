module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Dot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RowGrowth
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop

/-!
# Regeneration wages

The wage paid for unary feedback in the catalyst.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Scale
open scoped Studio.Slices Studio.RowGrowth

variable {I : Batch} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

def wage : HP I G :=
  HP.tag (fun _ _ => .infinite default) (HB.natScale ^ 12 * HB.logScale ^ 22)

lemma wage_pin : (wage : HP I G).IsPin :=
  HP.tag_isPin _ (by row_growth [])

lemma wage_nonneg : 0 ≤ (wage : HP I G) :=
  HP.tag_nonneg _ (by row_growth [])

@[simp] lemma wage_width :
    (wage : HP I G).width = HB.natScale ^ 12 * HB.logScale ^ 22 := by
  simp [wage]

lemma wage_pico : (wage : HP I G).width ≪ₚ HB.wide := by
  rw [wage_width]
  exact pico_via_mul fun _ => by row_growth []

lemma wage_laid (f : I.Mix) : Laid f (wage : HP I G) := by
  unfold wage
  ultra
  simp

variable {R : Type} [Ring R] {F : Fabric R (HD I G)}

/-- X feedback epicity required by the beacon. Input and output
in singleton dot. Widths off x nonnegative and bounded;
on x nonpositive and not too negative. No flatness needed. -/
def Epic (p : Panel G) (s : F.Spin) (x : ℕ)
    (m : F.Op F ∅ (mark x wage)) : Prop :=
  ∀ {d t : HD I G} (eq : d + mark x wage = t), d.2 = 0 →
    -(HB.natScale ^ 16) ≤ (p.bed I).w d x → (p.bed I).w t x ≤ 0 →
    (∀ i, i ≠ x → 0 ≤ (p.bed I).w d i) →
    (∀ i, i ≠ x → (p.bed I).w d i ≪ₙ 1) →
    ∀ y ∈ s.dot ∅ t 1, ∃ z ∈ s.dot ∅ d 1, (m.map eq.le).H 1 z = y

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
