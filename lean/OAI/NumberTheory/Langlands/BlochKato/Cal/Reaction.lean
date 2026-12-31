module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reward

/-!
# Response on calibrated charts

See SW C2 and SR §10. The lever argument gives an envelope of
all response compression bounds; to apply on circuits even with
degenerate complex operations, phrase compression by matrix products,
not projectors. Use thermal inequalities asymptotic along any local law,
so we do not need convergence rates or changing a hierarchy to round equal
temperatures.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

open Filter _root_.Matrix Cov EN
open scoped ComplexOrder

variable {I κ m : Type} {q : Filter I} {W : I → Type}
  {E : κ → Type} {L : I → Lab finiteKit}
  [∀ i, CommRing (W i)] [Fintype m] [DecidableEq m]

/-- Circuit readings can test the response.
`f` has reward sign, word normalization; the complex chart is covariances.
The physical probes have temperatures eventually in the nonnegative range `[0,d]`
or with upper bound approaching `d`. -/
structure Reaction (C : Circuit q W E) (S : Stack E m) (p : Ports L m W)
    (t : Probes L) (d : ℝ) (f : Point m → ℝ) : Prop where
  concave (x y : Point m) : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (1-s) * f x + s * f y ≤ f (line x y s)
  gradient (F : Frame m) : HasGradientAt (fun H ↦ f (F • Cov.exp (-H))) (response (-f) F) 0
  nonneg (F) : (response (-f) F).val.PosSemidef
  bound (F) : (d • 1 - response (-f) F).val.PosSemidef
  lower {n : Type} [Fintype n] {T : Stack E n} {B M} (h : C S T B M)
      {b : ℝ}
      (hot : ∀ a < b, ∀ᶠ i in q, ∀ x y : L i,
        B i *ᵥ (p i).read x ≠ B i *ᵥ (p i).read y → a ≤ t i x y)
      (F : Frame m) :
    let A := M * (F : Matrix m m ℂ)
    (A * (response (-f) F - b • 1).val * Aᴴ).PosSemidef
  upper {n : Type} [Fintype n] {T : Stack E n} {B M} (h : C T S B M)
      {b : ℝ}
      (cold : ∀ a > b, ∀ᶠ i in q, ∀ x v, t i x ((p i).shift x (B i *ᵥ v)) ≤ a)
      (F : Frame m) :
    let A := (F : Matrix m m ℂ)⁻¹ * M
    (Aᴴ * (b • 1 - response (-f) F).val * A).PosSemidef

/-- Hypothesis on the probe `t` for a reaction with bound `d`. -/
structure Fits (q : Filter I) (G : I → Geo finiteKit) (p : Ports L m W)
    (t : Probes L) (d : ℝ) : Prop extends Moderate q G t where
  tempered : ∀ a > d, ∀ᶠ i in q, Tempered (p i) a (t i)

/-- Lever and compression theorem. -/
class Compression : Prop where
  reaction
    {I κ m : Type} {q : Filter I} {G : I → Geo finiteKit}
    {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
    [Fintype m] [DecidableEq m] [q.NeBot]
    {r : ℝ} {E : κ → Type} {L : I → Lab finiteKit}
    {C : Circuit q W E} {S : Stack E m} {p : Ports L m W}
    {j : Reward L m} {t : Probes L} {d : ℝ} :
    WordRate q G r W → Dockable G r C S j p → Fits q G p t d →
    Reaction C S p t d (j t)

end OAI.NumberTheory.Langlands.BlochKato.Cal
