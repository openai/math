module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Defs
public import OAI.NumberTheory.Langlands.CellFrame.Blend
public import OAI.NumberTheory.Langlands.RankedBasic
public import OAI.Analysis.Langlands.Age.Support

/-!
# Patterns of panel motifs

Panel motif syntax using finite frames in section convention. When
realized as an active motif, a frame atom at age f corresponds to slot
marker **annihilator of the complementary atom**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable (E : Type) [CompleteLattice E]

structure Stitch where
  I : Type
  [fintype : Fintype I]
  frame : CellFrame E I
  cap : Age G
  f : I → Age G

attribute [instance] Stitch.fintype

structure Stitches where
  ι : Type
  [fintype : Fintype ι]
  pin : ι → Stitch G E

attribute [instance] Stitches.fintype

variable {G E} [Ranked E] {L : Type}

/-- Turn ages to use this axis as the horizontal (`false` means no turn). -/
def Stitch.turn (i : Bool) : Age G →ₗ[ℝ] Age G :=
  if i then Age.checkLinear else LinearMap.id

namespace Stitch

variable (l : Stitch G E)

/-- Lane with markers via slot-side embedding. -/
def lane (e : E → L) (i : Bool) : Motif.Lane G L where
  I := l.I
  cap := turn i l.cap
  f j := turn i (l.f j)
  mark j := e (l.frame.other j)
  weight j := rk (l.frame.cell j)

def mean : Age G := ∑ j, rk (l.frame.cell j) • l.f j


structure Valid : Prop where
  nonneg : 0 ≤ l.cap
  compact : l.cap.Compact
  age_nonneg (j) : 0 ≤ l.f j
  age_le (j) : l.f j ≤ l.cap

lemma lane_mean (e : E → L) (i) : (l.lane e i).mean = turn i l.mean := by
  simp only [lane, mean, Motif.Lane.mean, map_sum, map_smul]
  rfl

@[simp] lemma turn_false (f : Age G) : turn false f = f := rfl
@[simp] lemma turn_true (f : Age G) : turn true f = f.check := rfl

lemma turn_mono (i) : Monotone (turn (G := G) i) := by
  cases i
  · exact monotone_id
  · exact Age.check_mono

lemma turn_nonneg (i) {f : Age G} (hf : 0 ≤ f) : 0 ≤ turn i f := by
  simpa using turn_mono i hf

lemma turn_compact (i) {f : Age G} (hf : f.Compact) : (turn i f).Compact := by
  cases i
  · exact hf
  · exact hf.check

lemma turn_inf (i) (f g : Age G) : turn i (f ⊓ g) = turn i f ⊓ turn i g := by
  cases i <;> simp

variable {l}

omit [Ranked E] in
lemma Valid.age_compact (h : l.Valid) (j) : (l.f j).Compact :=
  h.compact.of_le (h.age_nonneg j) (h.age_le j)

lemma Valid.fits (h : l.Valid) (e : E → L) (i) : (l.lane e i).Fits :=
  ⟨turn_nonneg i h.nonneg, turn_compact i h.compact, fun j => turn_nonneg i (h.age_nonneg j),
    fun j => turn_mono i (h.age_le j)⟩

end Stitch

namespace Stitches
open Stitch
variable (l : Stitches G E)

/-- Assemble a motif. -/
def motif (e : E → L) (i : Bool) : Motif G L where
  ι := l.ι
  lane j := (l.pin j).lane e i

def mean : Age G := ∑ j, (l.pin j).mean
def cap : Age G := ∑ j, (l.pin j).cap

structure Valid : Prop where
  pins (j) : (l.pin j).Valid
  disjoint : Pairwise fun j k => (l.pin j).cap ⊓ (l.pin k).cap = 0

lemma motif_mean (e : E → L) (i) : (l.motif e i).mean = turn i l.mean := by
  rw [mean, map_sum]
  exact Finset.sum_congr rfl fun j _ => (l.pin j).lane_mean e i

lemma motif_cap (e : E → L) (i) : (l.motif e i).cap = turn i l.cap := by
  rw [cap, map_sum]; rfl

variable {l}

lemma Valid.fits (h : l.Valid) (e : E → L) (i) : (l.motif e i).Fits where
  lanes j := (h.pins j).fits ..
  disjoint {j k} hne := by
    change turn i (l.pin j).cap ⊓ turn i (l.pin k).cap = 0
    rw [← turn_inf, h.disjoint hne, map_zero]

end Stitches
end OAI.NumberTheory.Langlands.BlochKato
