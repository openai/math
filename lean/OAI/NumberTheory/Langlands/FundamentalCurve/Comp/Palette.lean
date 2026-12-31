module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Partition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate.Supplement

/-!
# Diagonal for true charge

The input palette records strict diagonal thresholds
licensed uniformly on a frequency band (allow a little
more for all tests). It can express a charge bound T
varying with frequency by requiring uniform slack.
No properties such as piecewise continuity needed in
our formulation of the Single density: we give the
Darboux integral for precisely the bandwise licenses.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric

structure Palette where
  allows : Strip → ℝ → Prop
  narrow {i t} : allows i t → ∀ {j}, j ≤ i → allows j t
  slack {i t} : allows i t → ∃ t', t < t' ∧ allows i t'

def Palette.constant (x : ℝ) : Palette where
  allows _ t := t < x
  narrow h _ _ := h
  slack := exists_between

/-- Licensed coarse threshold. -/
structure License (p : Palette) (freq : Strip) where
  i : Strip
  band : i ≤ freq
  t : ℝ
  ok : p.allows i t

namespace Mate
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

variable (p : Palette)

/-- True-charge diagonal up to an age cap. -/
def diagonal (H : ℝ) := ⨆ e : License p b.freq, m.freeze e.i H e.t

variable {i a : Strip} {t H : ℝ}

lemma diagonal_le {V} (h : ∀ i, i ≤ b.freq → ∀ t, p.allows i t → m.freeze i H t ≤ V) :
    m.diagonal p H ≤ V :=
  iSup_le fun e => h _ e.band _ e.ok

lemma le_diagonal (hi : i ≤ b.freq) (ok : p.allows i t) :
    m.freeze i H t ≤ m.diagonal p H :=
  le_iSup_of_le ⟨i,hi,t,ok⟩ le_rfl

lemma diagonal_mono : Monotone (m.diagonal p) :=
  fun _ _ h => iSup_mono fun _ => m.freeze_mono h le_rfl

lemma diagonal_age : m.diagonal p H ≤ b.age (b.L*H) :=
  m.diagonal_le p fun _ _ _ _ => m.freeze_box.trans inf_le_left

lemma diagonal_band (H x) : (b.band.pre x).Keeps (m.diagonal p H) :=
  keeps_iSup fun _ => m.band_freeze ..

lemma homogeneous (k : m.Sharp) (nn : 0 ≤ H) (P x) :
    (m.reel.weight P x).Keeps (m.diagonal p H) :=
  keeps_iSup fun e => k.keeps e.band nn ..

/-- Majorant test defining the Darboux integral in the Single
density formula by its least-majorant property.
A cell is indexed by a frequency band i and native age
interval a. Think of half-open intervals. -/
structure Majorant (F : Strip → Strip → ℝ) : Prop where
  nn {i a : Strip} : i ≤ b.freq → 0 ≤ a.lo → 0 ≤ F i a
  band {i a : Strip} : i ≤ b.freq → 0 ≤ a.lo → ∀ {j k}, SplitStrip i j k → F j a + F k a ≤ F i a
  age {i a : Strip} : i ≤ b.freq → 0 ≤ a.lo → ∀ {c d}, SplitStrip a c d → F i c + F i d ≤ F i a
  lower {i a : Strip} : i ≤ b.freq → 0 ≤ a.lo → ∀ {x}, x ∈ Set.Icc 0 (m.limit i) →
    ∀ {t}, p.allows i t → i.hi*a.hi + x < t →
    m.fraction i x * b.mass i a ≤ F i a

/-- Rank seen in a cell, by taking image in its age quotient. -/
def cell (i a : Strip) :=
  gap (b.part i (m.diagonal p a.hi)) (b.age (b.L*a.lo))

/-- Increment of rank by increasing age cap. -/
def growth (i a : Strip) :=
  gap (b.part i (m.diagonal p a.hi)) (m.diagonal p a.lo)

lemma cell_growth (i a) : m.cell p i a ≤ m.growth p i a :=
  gap_anti_right (m.diagonal_age p) _

lemma growth_eq (i a) : m.growth p i a =
    rk (b.part i (m.diagonal p a.hi)) - rk (b.part i (m.diagonal p a.lo)) := by
  rw [growth,←b.part_gap]
  exact gap_diff (inf_le_inf le_rfl (m.diagonal_mono p a.ok))

private lemma pieces {L : Type*} [Lattice L] [Ranked L] {S T U V : L}
    (st : S ≤ T) (uv : U ≤ V) (sub : S ≤ V) :
    gap S U + gap T V ≤ gap T U := by
  have le := gap_mono_left (le_inf st sub) U
  have eq : gap (T ⊓ V) U + gap T V = gap T U := by
    simp only [gap, inf_assoc,inf_of_le_right uv]
    ring
  exact (add_le_add le le_rfl).trans eq.le

variable {D : Ac} [Abel D] {Y : D} [Ranked (Sb Y)]
attribute [local instance] Ranked.completeLattice
variable [RankCC (Sb Y)] [CutOK (Sb Y)]
  {f : RankMono (Sb X) (Sb Y)} {S : Set Station}

/-- Discrete lower bound applies also in a fiber, given
a family of cuts meeting the generation test there. -/
lemma fiber_majorant (g : m.Fiber f S) (pos : 0 < f.scale) (V : ℝ → Sb Y)
    (mono : Monotone V) (age : ∀ H, V H ≤ f (b.age (b.L*H)))
    (band : ∀ H x, (g.geo.band.pre x).Keeps (V H))
    (take : ∀ i, i ≤ b.freq → ∀ t, p.allows i t → ∀ H, 0 ≤ H →
      ∀ P ∈ S, ∀ y z, i.hi*(H+y)+z < t → f (m.tile i H P.s y z) ≤ V H) :
    m.Majorant p (fun i a =>
      gap (g.geo.part i (V a.hi)) (f (b.age (b.L*a.lo))) / f.scale) where
  nn _ _ := div_nonneg (gap_nonneg ..) pos.le
  band _ _ _ _ s := by
    rw [←add_div]
    exact div_le_div_of_nonneg_right
      (g.geo.part_gap_add s (band _) (fun _ => g.geo.keeps ..)).ge pos.le
  age := by
    intro i a _ _ c d s
    rw [←s.right,←s.left,←s.joint,←add_div]
    exact div_le_div_of_nonneg_right (pieces
      (inf_le_inf le_rfl (mono (s.joint.le.trans d.ok)))
      (f.monotone (b.mono (mul_le_mul_of_nonneg_left c.ok b.pos.le)))
      (inf_le_right.trans (age _))) pos.le
  lower := by
    intro i a hi ha x hx t ok lt
    have eq : g.geo.part i (f (b.age (b.L*a.lo))) = f (b.box i a.lo) := by
      rw [←g.box]; exact inf_comm ..
    rw [le_div_iff₀' pos,←g.geo.part_gap,eq]
    refine m.lower g hi hx lt fun P hp y z low => le_inf ?_
      (take i hi t ok _ (ha.trans a.ok) P hp y z low)
    refine (f.monotone m.rect_box).trans ?_
    rw [←g.box]
    exact inf_le_right

lemma cell_majorant : m.Majorant p (m.cell p) := by
  have g := m.fiber_id Set.infinite_univ
  have h := m.fiber_majorant p g zero_lt_one (m.diagonal p)
    (m.diagonal_mono p) (fun _ => m.diagonal_age p) (m.diagonal_band p)
    (fun _ hi _ ok _ nn P _ _ _ lt =>
      (m.freeze_tile ⟨nn,le_rfl⟩ P lt).trans (m.le_diagonal p hi ok))
  simp only [RankMono.id_scale,div_one] at h
  exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
