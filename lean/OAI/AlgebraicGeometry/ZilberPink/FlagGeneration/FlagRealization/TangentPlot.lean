module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ComparisonDerivative

/-!
# Velocity at a plot

The horizontal map argument adapts the proof for marked period systems.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems Matrix
open Period

open KaehlerDifferential

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] {H : Hall}

/-- The comparison matrix has the given (right multiplication) velocity. -/
def Velocity (g : Plot H) (V : Panel 2 H I) (A : Matrix I I ℂ) : Prop :=
  ∀ i j, HasDerivAt (fun z => (V.P (g.pt z)).val i j)
    (((V.P (g.pt 0)).val * A) i j) 0

def sight (g : Plot H) (r : H.A) : ℂ := g.hit (D ℚ H.A r)

open OAI.NumberTheory.Transcendence.IteratedPeriods

namespace Velocity

variable {g : Plot H} {V : Panel 2 H I} {W : Panel 2 H J}
variable {A : Matrix I I ℂ} {B : Matrix J J ℂ}

lemma action (v : Velocity g V A) (w : Velocity g W B)
    (R : Matrix J I H.A) (N : Matrix J I ℂ)
    (h : ∀ s, (W.P s).val * R.map (H.eval s) = N * (V.P s).val) :
    let R' := R.map (H.eval (g.pt 0))
    B * R' + R.map (sight g) = R' * A := by
  dsimp only
  have d : HasMatrixDerivAtZero (fun z => R.map (H.eval (g.pt z))) (R.map (sight g)) :=
    fun _ _ => g.der _
  change HasMatrixDerivAtZero (fun z => _) (_ * A) at v
  change HasMatrixDerivAtZero (fun z => _) (_ * B) at w
  have eq := (w.mul d).unique ((HasMatrixDerivAtZero.const N).mul v)
    (Filter.Eventually.of_forall fun z => h (g.pt z))
  rw [Matrix.zero_mul,zero_add] at eq
  apply mat_cancel_left (minj_gl (W.P (g.pt 0)))
  rw [Matrix.mul_add, ← Matrix.mul_assoc, eq, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc]

lemma map (v : Velocity g V A) (w : Velocity g W B) (f : V.Map W) :
    let R := f.dR.map (H.eval (g.pt 0))
    B * R + f.dR.map (sight g) = R * A :=
  v.action w _ _ f.comm

lemma tate (g : Plot H) (m) : Velocity g (Panel.tate _ _ m) 0 := by
  have v := Panel.Fits.powers (p := 2) (H := H) (n := Unit) m g
  rw [Matrix.map_zero _ (_root_.map_zero _)] at v
  exact v

lemma root {i : FI} {X : AffineSystem i} (h : X.Good) (g : Plot X.H) :
    Velocity g X.V (X.ω.atVec (X.place (g.pt 0)) (sight g ∘ X.coord)) := by
  have v := h.sound.conn g
  rw [h.gives] at v
  exact v

lemma rootEnd {i : FI} {X : AffineSystem i} (h : X.Good) (g : Plot X.H) :
    let A := X.ω.atVec (X.place (g.pt 0)) (sight g ∘ X.coord)
    Velocity g (X.V.tensor X.V.dual) (cross A (-Aᵀ)) := by
  have fit : (X.V.tensor X.V.dual).Fits (cross X.V.conn (-X.V.connᵀ)) :=
    h.sound.conn.tensor h.sound.conn.dual
  have v := fit g
  rw [cross_map,Matrix.map_neg _ (_root_.map_neg _), transpose_map,h.gives] at v
  exact v

end Velocity
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
