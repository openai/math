module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScalarExtension
public import OAI.AlgebraicGeometry.ZilberPink.Availability.FilteredSplitting
import OAI.AlgebraicGeometry.ZilberPink.Availability.FlagRetract

/-! Split filtrations with costs after scaling. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

open Function PeriodBounds
open FlagInterpolation

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
variable {K : Type} [Field K]
variable {i j k : Type} [Fintype i] [Fintype j] [Fintype k]
  [DecidableEq i] [DecidableEq j] [DecidableEq k]
open MarkedSystems.FormalFlags

variable {L : Type} [Field L] [Readout V L] {p : V → Prop}
variable {F : ModuleFlag K i} {G : ModuleFlag K j} {f : Matrix j i K}
variable (σ : K →+* L)

omit [DecidableEq j] in
lemma Split.scale {r} (h : Split F G f r) :
    Split (F.vecScale σ) (G.vecScale σ) (f.map σ) (r.map σ) :=
  ⟨by rw [← Matrix.map_mul,h.left]; exact Matrix.map_one _ (map_zero _) (map_one _),
    (maps_scale σ).mpr h.maps, (maps_scale σ).mpr h.retract⟩

omit [DecidableEq j] in
lemma splitMono_scale (hc : ∀ x, Holds p (σ x)) (h : F.Good) (g : G.Good)
    (e : G.comap f = F) :
    SplitMono p (F.vecScale σ) (G.vecScale σ) (f.map σ) := by
  obtain ⟨_,h⟩ := split_comap h g e
  exact ⟨_,h.scale σ,fun _ _ => hc _⟩

omit [DecidableEq i] in
lemma splitEpi_scale (hc : ∀ x, Holds p (σ x)) (h : F.Good) (g : G.Good)
    (e : F.map f = G) :
    SplitEpi p (F.vecScale σ) (G.vecScale σ) (f.map σ) := by
  obtain ⟨_,h⟩ := split_map h g e
  exact ⟨_,h.scale σ,fun _ _ => hc _⟩

end OAI.AlgebraicGeometry.ZilberPink.Availability
