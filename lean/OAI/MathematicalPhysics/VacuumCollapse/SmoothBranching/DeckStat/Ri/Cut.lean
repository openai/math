module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Spatial.API

/-!
# From cylinder program to disk program

Here the input on propagation charts is phrased purely in terms
of slice readings of the wave and its insertions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped FastInstances FastInstances.Elementwise Matrix
sb_fix_matrix

local notation "N" => Freq.N

/-! ## Successful traces at a frequent offset -/

namespace Recording

structure Result (P : Hy Plan) (ℓ : Hy ℝ) (bkg : Side → Fields)
    [Freq] (X h : Hy Tensor) : Prop where
  clean (n : ℕ) : Ev (P.Clean n ℓ (Cyl.met h))
  records (i : Side) : ∃ y : Hy Report,
    Rf.Active y ∧ Ev (vflipConj y = y) ∧
    RBall subpow.Little (vsob 0.505) (y - limited P ℓ i N X) N⁻¹ ∧
    Records (bkg i) P ℓ (Cyl.met h) i y

/-- Extract traces at a common offset, working at a single anchor.
Here nothing about how the waves are constructed is needed. -/
class API : Prop where
  find [Freq] [Later] {d : Hy Core} {P : Hy Plan} {τ : Hy ℝ}
      {u c : Family (Dice → Tensor)} {δ : ℝ} :
    Context d → Std 2 P → Std 2 τ → Ev (0 < τ) →
    Huge 1 P.B → Ev (20 * P.D < P.R) → 0 < δ →
    (∀ᶠ (ω : Family Dice) in odds, ∃ X h : Hy Tensor,
      Holds d δ X (u ω) (c ω) h) →
    ∃ (ℓ : Hy ℝ) (bkg : Side → Fields), Ev (|ℓ| ≤ τ) ∧ Staging d P ℓ bkg ∧
      ∃ᶠ (ω : Family Dice) in odds, ∀ {X h : Hy Tensor},
        Holds d δ X (u ω) (c ω) h → CNice subpow N N⁻¹ X →
        Result P ℓ bkg X h

end Recording

/-! ## The temporal input -/

def briefing (L : ℝ) (p : Parts) : Seed :=
  (Parts.w L p, p.2)

/-- Accuracy needed even with insertions. We put a low Z-field
back in as a variation of the metric perturbation into the synthesis;
testing at ordinary insertion amounts suffices. -/
structure ReadsAux [Freq] (c : Hy Chart) (d : Hy Core) (δ : ℝ)
    (bs : Family (Backstage NoiseSlot)) : Prop where
  base : Temporal.ReadsAll c d bs 0
  inserted {p : Hy Parts} {ω : Family Dice} {v : Family (Pieces NoiseSlot)} :
    CanUse d δ p → ZRead v ω → ∀ t : ℝ,
      Temporal.ReadsAll c d bs (briefing N p + t • (v.lowZ N ω, 0))

abbrev Synth [Freq] : Hy Type := Seed → NoiseSlot → Tensor

structure Reads [Freq] (c : Hy Chart) (d : Hy Core) (δ : ℝ) (wave : Family Synth) : Prop where
  poly : ∃ n : ℕ, Ev (LinePoly n wave)
  reserve : Ev (∀ u (s : NoiseSlot), s.1 = true → wave u s = 0)
  slices : ∃ bs : Family (Backstage NoiseSlot),
    Ev (wave = (bs.toTroupe N c).wave) ∧ ReadsAux c d δ bs

/-- Trace preparation. -/
class Cut : Prop where
  fork [Freq] [Later] {K : Hy (Set Core)} {p : Hy ℕ} {ag δ : ℝ}
      {c : Hy Chart} {d : Hy Core} {wave : Family (Core → Synth)}
      {M : Family (Master NoiseSlot)} {h : Family (Dice → Tensor)} :
    Regime K p → GoodAg ag → GoodDelta ag δ → Ev (d ∈ K) →
    Context d → Mass.Day c d → Std 1 c.B →
    Reads c d δ (wave d) →
    Quiet K p ag δ wave M →
    Anchored d ag δ M h →
    Fork (Cyl.met d.g) (glow d) (fun ω => Cyl.met (h ω))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri
