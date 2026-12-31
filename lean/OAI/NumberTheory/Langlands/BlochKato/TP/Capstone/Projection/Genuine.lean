module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Link
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Tags
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Grain
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Capstone Projection

`Genuine` is our projection criterion. Includes the actual
projection, lifting through the individual slots and through the
test; the length equations; isomorphism, splitting and pro-uniqueness.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

open Scale Marquetry Palace

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {E : Point} {J : Finset ℕ}

abbrev tube (T : Zoom E) (p : ℕ) (N : ℕ → Shelf E.R J) (d : ℝ≥0) : Tube T J :=
  ⟨fun n => (N (height p n)).seat d⟩

variable {T : Zoom E} {p : ℕ} {L X : Type} [AddCommGroup X] [Module T.target.R X]

/-- A tower of shelves and local projections to their slots. -/
structure LinkTower (m : Mooring T.target L X) (p : ℕ) (Δ : Type) (J : Finset ℕ) where
  shelf : ℕ → Shelf E.R J
  link (d : ℝ≥0) : Link m (tube T p shelf d) Δ

namespace LinkTower
variable {m : Mooring T.target L X} {Δ : Type} (g : LinkTower m p Δ J)

abbrev slots (d) := tube T p g.shelf d

def rel {d d'} (h : d ≤ d') (i) : (g.slots d').Low i →ₗ[T.target.R] (g.slots d).Low i :=
  T.lin fun n => (g.shelf (height p n)).rel h .base i

/-- Main local and uniqueness credentials. -/
structure Projects (mass : ℝ≥0 → ℝ≥0∞) : Prop where
  coherent {d d'} (h : d ≤ d') (i x j k) :
    g.rel h i ((g.link d').via i x j k) = (g.link d).via i x j k
  identifies : ∀ᶠ d in atTop, ∀ i, (g.link d).Prefix i d (mass d)
  detects (i j : ↥J) (h : i ≠ j) (z) :
    (∃ᶠ d in atTop, (g.link d).Ghost i z ∧ (g.link d).Ghost j z) → z = 0
  pair : ∀ᶠ d in atTop, ∀ i j, i ≠ j → ∀ z,
    (g.link d).Dark i z → (g.link d).Dark j z → z = 0
  diamond : ∀ᶠ d in atTop, ∀ n,
    let s := (g.shelf n).seat d
    ∀ i v, s.fall i v = 0 →
      let y := s.restore i (s.rise i v)
      s.peel i y = 0 → y = 0

abbrev Series (d) := ∀ n, Stamp ((g.shelf n).seat d)
abbrev sample {d} (f : g.Series d) : (g.slots d).Stamps := fun n => f (height p n)

/-- Comparison credentials for a test (stamped at all levels). -/
structure Success (label : FIN.Edge J → L) (q r : ℕ) {d} (f : g.Series d) : Prop where
  incidence : (g.slots d).IncK (g.sample f)
  measure : (g.slots d).Measure (g.sample f) q r
  respects : (g.link d).Respects label (g.sample f)
  compares : (g.link d).Compares (g.sample f)

end LinkTower

open Studio CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {Δ I : Type} [Fintype I] {m : Mooring T.target (Seam K) X}

/-- All calibration and comparison credentials at a place w. -/
def Calibrated (P : Tablet K E.R) (V : ∀ n, Veneer K I (P.M n)) (c : Trunk)
    (g : LinkTower m p Δ c.J) (q r : ℕ) (w : VPlace) : Prop :=
  ∃ tags : ∀ n, Tags (V n) c w (g.shelf n),
    (∀ n, (tags n).Valid) ∧
    (∀ d, ∀ᶠ t in atTop, ∀ n, (tags n).Full d t) ∧
    ∀ᶠ d in atTop, ∀ᶠ t in atTop, ∀ᶠ t' in atTop,
      ∃ f : g.Series d,
        (∀ n, (tags n).Verified (P.j n) d t t' (f n)) ∧
        g.Success (c.b.ribbon K) q r f

/-- Nominal length for sufficiently large depth d. -/
def mass (I : Type) [Fintype I] (S : Finset VPlace) (d : ℝ≥0) : ℝ≥0∞ :=
  Fintype.card I * ENNReal.ofReal ((S.card : ℝ) * d - 1)

/-- Genuine projection in this setup.

The coefficient is on Δ × ι and the projection compares on amplified
powers: Δ for archimedean and Δ, Bool for the finite test. The target
lengths q and r are for one peeled test and one split submodule,
respectively. -/
def Genuine {ι : Type} [Fintype Δ] [Fintype ι] [Fact p.Prime]
    (P : Tablet K E.R) (T : Zoom E) (S : Finset VPlace)
    (ρ : AbsGal ℚ → Matrix (Δ × ι) (Δ × ι) ℤ_[p])
    (J : Finset ℕ) (q r : ℕ)
    {X : Type} [AddCommGroup X] [Module T.target.R X]
    (m : Mooring T.target (Seam K) X) : Prop :=
  ∀ᶠ b in FIN.boards,
    (∀ (e : FIN.Edge J) (z : X), m.tie e.x e.y (b.ribbon K e) (m.tag e.x z) (m.tag e.y z)) ∧
    ∃ V, Seasoned P J ρ V ∧
      ∃ g : LinkTower m p Δ J, g.Projects (mass (Δ × ι) S) ∧
        ∀ w ∈ S, w ≠ FIN.arch → Calibrated P V ⟨J, S, b⟩ g q r w

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
