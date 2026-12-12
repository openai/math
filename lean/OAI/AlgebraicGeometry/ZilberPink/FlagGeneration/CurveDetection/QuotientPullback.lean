module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.BoundaryMap
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitQuotients

/-!
# Pullback of limit quotients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups Coefficients Tangent KaehlerDifferential

variable {S D U D' U' : Hall}

lemma coeff_pull_comp {m : Type} [DecidableEq m] [Fintype m]
    (L : Coeff D m) (g : Pass U D) (f : Pass S U) :
    L.pull (g.comp f) = (L.pull g).pull f := by
  -- form identity adapted from PeriodBounds.MarkedSystems.Overlay, impulse_comp
  let : RingHomCompTriple g.ψ f.ψ (g.comp f).ψ := ⟨rfl⟩
  have h : (forms f.ψ).comp (forms g.ψ) = forms (g.comp f).ψ :=
    LinearMap.ext_on_range (span_range_derivation ℚ _) (fun c => by
      rw [LinearMap.comp_apply, forms_D, forms_D, forms_D]; rfl)
  simp only [Coeff.pull,ArithmeticSystem.pull_comp]
  congr 1
  ext i j
  exact DFunLike.congr_fun h.symm _

lemma Coast.Arrow.limitQuotients [Current] {C : Coast D U} {C' : Coast D' U'} (f : C.Arrow C')
    {k : Type} [DecidableEq k] [Fintype k] {V : Panel 2 S k}
    {n : ℕ → FI} {L : ∀ m, Coeff U' (n m)} {j : Hom S D}
    (h : LimitQuotients C'.edge n L (f.face.comp j) V) :
    LimitQuotients C.edge n (fun m => (L m).pull f.out) j V := by
  obtain ⟨g,c,b⟩ := h
  exact ⟨fun m => f.link j (g m),c,fun s a => b s (f.send a)⟩
