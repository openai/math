module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Gate
public import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Entropy

/-!
# Finite survival service

Hypothesis of sufficient charge on slice tests at p, with a potential
that covers the desired mean.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

namespace Drum
variable {W : Coh} [W.Here] (D : Drum W)

/-- Potential for a tape language, on one slot. -/
structure Fuel (H : Strip W) (μ : ℝ) (B : Box) (w : ℝ)
    (f : W.G.Back.Cut → ℝ) : Prop where
  bot : f ⊥ = 0
  full : B.nuLo * W.r (D.S B w) * μ ≤ f (W.H (D.S B w)).full
  charge {a u} (ha : 0 ≤ a) (hu : 0 ≤ u) (hw : a + u ≤ w) {X Y : W.G.Back.Cut}
      (x : X ≤ (W.H (D.S B w)).full) (l : Y ≤ X) :
    ∃ d G, 0 ≤ d ∧ G ≤ D.bar D.p d B w X ∧
      (D.v.bredArr d (D.bev B u ⊚ D.bslice B w a u)).map G ≤ D.v.bar d (D.T u) (H u) ∧
      B.lowDepth D.p a * (len X - len Y) + (f X - f Y) ≤
        W.bmass.gap G (D.bar D.p d B w Y)

variable {D}
variable [BackAPI] [DrumAPI]

theorem Good.extra_ink (h : D.Good) (B) :
    D.tape.Extra (D.ink B) B.mass :=
  ⟨h.tree_ink B, B.mass_nonneg, h.ink_full le_rfl, h.len_ink⟩

end Drum

class FiniteSurvival : Prop where
  survives {W : Coh} [W.Here] {D : Drum W} (h : D.Good) {H : Drum.Strip W} {μ N : ℝ}
    (hn : 0 ≤ N) (hm : 0 ≤ μ)
    (free : ∀ w, 0 ≤ w → W.Free (D.T w) (H w))
    (stops : D.tape.Stops H N)
    (fuel : ∀ B w, 0 ≤ w → ∃ f, D.Fuel H μ B w f)
    (A : Box) :
    D.tape.Survival H (D.ink A) A.mass (N + 2) μ

end OAI.NumberTheory.BSD.RADCOM.C14
