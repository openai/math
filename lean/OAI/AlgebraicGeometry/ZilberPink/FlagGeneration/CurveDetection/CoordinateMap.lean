module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberDerivations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberMaps

/-!
# Pullback along a coordinate inclusion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Polynomial Plain

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : Plain E ι} {R : Plain E κ}

structure CoordinateMap (f : Hom R.H P.H) (i : ι → κ) : Prop where
  inj : Function.Injective i
  coord (j) : f.ψ (P.X j) = R.X (i j)

namespace CoordinateMap
variable {f : Hom R.H P.H} {i : ι → κ} (a : CoordinateMap f i)
include a

lemma forms_on (j w) :
    R.dx.coord (i j) (forms f.ψ w) = f.ψ (P.dx.coord j w) := by
  classical
  rw [P.pull_form]
  simp_rw [a.coord,coord_D,partialD_X]
  simp [a.inj.eq_iff]

lemma forms_off {k} (h : k ∉ Set.range i) (w) :
    R.dx.coord k (forms f.ψ w) = 0 := by
  classical
  rw [P.pull_form]
  simp_rw [a.coord,coord_D,partialD_X]
  simp [show ∀ j, i j ≠ k from fun j e => h ⟨j,e⟩]

lemma partial_on (j x) :
    R.partialD (i j) (f.ψ x) = f.ψ (P.partialD j x) := by
  rw [← coord_D, ← forms_D, a.forms_on, coord_D]

lemma partial_off {k} (h : k ∉ Set.range i) (x) :
    R.partialD k (f.ψ x) = 0 := by
  rw [← coord_D, ← forms_D, a.forms_off h]

lemma lineD_on (j) (p : P.A[X]) :
    R.lineD (Option.map i j) (p.map f.ψ) = (P.lineD j p).map f.ψ := by
  cases j
  · exact derivative_map _ _
  · exact polyD_map _ _ (a.partial_on _) _

lemma lineD_off {k} (h : k ∉ Set.range i) (p : P.A[X]) :
    R.lineD (some k) (p.map f.ψ) = 0 := by
  rw [lineD_some]
  ext j
  rw [coeff_polyD,coeff_map,a.partial_off h,coeff_zero]

lemma lineD_off' {k} (h : k ∉ Set.range (Option.map i)) (p : P.A[X]) :
    R.lineD k (p.map f.ψ) = 0 := by
  cases k with
  | none => exact (h ⟨none,rfl⟩).elim
  | some k => exact a.lineD_off (by rintro ⟨j,rfl⟩; exact h ⟨_,Option.map_some ..⟩) _

lemma total {s : P.Strip} {t : R.Strip} {g : Hom t.total.H s.total.H}
    (h : s.Over t f g) : CoordinateMap g (Option.map i) where
  inj := Option.map_injective a.inj
  coord
    | none => h.z
    | some j => by rw [← s.base_X,h.base_ψ,a.coord,t.base_X]; rfl
