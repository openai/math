module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Manifest

/-!
# Seat profiles and stock

Relative profiles from a taper; criterion to use a profile with
uniform kernel bound at any bin offset.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Analysis.Langlands

open _root_.MeasureTheory Filter
open scoped Classical Topology
open Test

structure Taper (Δ φ : ℝ) (ρ : ℝ → ℝ) : Prop where
  continuous : Continuous ρ
  range (x) : ρ x ∈ Set.Icc 0 1
  core {x} : x ∈ Set.Icc (φ*Δ) (Δ-φ*Δ) → ρ x = 1

/-- A relative cell with pitch offset (in magnitude) b. -/
def cell (ρ : ℝ → ℝ) (Δ : ℝ) (e : Side) (b a σ : ℝ) : Seat where
  patch := .rel
  low := bit e
  arc := {y | e.pitch y - b ∈ Set.Ico 0 Δ}
  τ y := a * ρ (e.pitch y - b)
  σ := σ

@[fun_prop] lemma continuous_pitch (e) : Continuous (Side.pitch e) := by
  cases e
  · exact continuous_neg
  · exact continuous_id

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

def Playable (C : Reel K) (r : Roll K) (tax : ℝ) (s : Seat) : Prop :=
  ∃ f, (C.baseScore r).Test f ∧
    (∀ k (z : Patch.rel.X C k), C.pull k f z = s.depth .rel z) ∧
    ∀ z, s.patch = .rel → z.1.toAdd ∈ s.arc →
      |Age.rt z * (C.baseScore r).K f z| ≤ tax * (1 + Age.u z)

def Profiled (C : Reel K) (r : Roll K) (ρ : ℝ → ℝ) (Δ tax : ℝ) : Prop :=
  ∀ e b a σ, a ∈ Set.Ioc 0 2 → Playable C r tax (cell ρ Δ e b a σ)

lemma Taper.nice {ρ : ℝ → ℝ} {Δ φ} (h : Taper Δ φ ρ) (w : Δ < 1/10)
    (e) (b) {a σ} (ha : a ∈ Set.Ioc 0 2) (pos : 0 < σ) {D : Deck}
    (bound : |b| + Δ ≤ D.span) :
    (cell ρ Δ e b a σ).Nice D where
  mem := D.rel_mem
  axis := by simp [cell]
  short := by
    cases e
    · refine ⟨-b-Δ,-b,by linarith,?_⟩
      rintro y ⟨l : 0 ≤ -y - b,u : -y-b < Δ⟩
      exact ⟨by linarith,by linarith⟩
    · refine ⟨b,b+Δ,by linarith,?_⟩
      rintro y ⟨l : 0 ≤ y - b,u : y-b < Δ⟩
      exact ⟨by linarith,by linarith⟩
  span := by
    rintro y ⟨l,u⟩
    rw [show |y| = |e.pitch y| by cases e <;> simp [Side.pitch]]
    exact abs_le.mpr ⟨by linarith [neg_abs_le b], by linarith [le_abs_self b]⟩
  measurable := measurableSet_Ico.preimage ((continuous_pitch e).sub continuous_const).measurable
  continuous := continuous_const.mul
    (h.continuous.comp ((continuous_pitch _).sub continuous_const))
  cap y := ⟨mul_nonneg ha.1.le (h.range _).1,
    (mul_le_of_le_one_right ha.1.le (h.range _).2).trans ha.2⟩
  pos := pos

def ProfileLaw : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (C : Reel K) (r : Roll K), ∀ Δ > 0, ∀ φ ∈ Set.Ioo 0 (1/4),
      ∃ tax ≥ 1, ∃ ρ, Taper Δ φ ρ ∧ Profiled C r ρ Δ tax

/-- A seat lives on this grid if, whenever relative, it is one of the
cell profiles there. -/
def GridSeat (ρ : ℝ → ℝ) (Δ : ℝ) (s : Seat) : Prop :=
  s.patch = .rel → ∃ (i : ℕ), 0 < i ∧ ∃ a ∈ Set.Ioc 0 2, ∃ e σ,
    s = cell ρ Δ e (i*Δ) a σ

end OAI.NumberTheory.Langlands.BlochKato.SW
