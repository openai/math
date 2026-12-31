module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Theater
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthRateTheorem
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SyntheticAxisAndKernel


open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol

section
variable [Scale]

def Deck.memory (D : Deck) (P : Profile) : Memory := ⟨D.s, P, D.backdrop⟩

/-- Normalized position in the room of a visit, in
terms of the scalar-memory formula. No outer dilation or rotation. -/
def Memory.portrait (M : Memory) (v : Visit) (room : Bool)
    (p : AsymptoticVector3) : AsymptoticVector3 :=
  M.position Mask.clear (v.atZ M.s (p 2)) room (hor p)

/-- Inverse length of displacement is sparse in a single-interval twist. -/
def Memory.PairSparse (M : Memory) (sh : Shade 𝓡) : Prop :=
  ∀ {v : Visit}, M.s.fits v.depth → NearlyInternal v.angle →
    ∀ l {r}, M.s.fits r →
    ∀ i j {p q}, p ∈ strip (3 / 4) → q ∈ strip (3 / 4) →
      sh.fit (fun z =>
        let Y := M.portrait (v.turn (M.s.ripple l r z))
        let x := Y i p - Y j q
        (csqrt (x ⬝ᵥ x))⁻¹) 0

/-- Extra guarantees of the installed theater (also for Paper III). -/
structure Theater.Painted (T : Theater) : Prop where
  correction {r : 𝓡} (pos : 0 < r) (norm : ‖r‖ = 1)
      {e : EvalParams} (hl : T.L.turns ^ 3 ≤ e.L)
      (δ) {i} (hi : i < T.L.passes) :
    (T.reader r δ).Correction e (T.L.correction i)
  palette : ∃ P sh, Notch sh T.L.d.w.scheme.n ∧
    (T.D.memory P).Good ∧ (T.D.memory P).Sparse sh ∧
    (T.D.memory P).PairSparse sh

end

/-- Build a theater with prescribed number `p` of comparisons and mesh `a`
(the sharp norm of longitudinal expansion in one comparison). -/
class ColorAPI : Prop where
  install [Scale] {D : Deck} {W ε a : ℝ} {p : ℕ} (hd : D.Law W ε)
      (hp : 0 < p) (ha : 1 < a) :
    ∃ T : Theater, T.Law W ε ∧ T.D = D ∧ T.L.passes = p ∧ T.L.turns = a ∧ T.Painted
  build [Scale] {W ε w h a : ℝ} {p : ℕ} (hb : Play.Budget W ε w h)
      (hp : 0 < p) (ha : 1 < a) :
    ∃ T : Theater, T.Law W ε ∧ T.D.width = w ∧ T.L.passes = p ∧ T.L.turns = a ∧ T.Painted

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
