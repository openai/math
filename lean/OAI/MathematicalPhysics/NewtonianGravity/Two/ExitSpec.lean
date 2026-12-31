module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.TerminalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Triple
open scoped Topology

namespace Setup

variable (T : Setup)

/-- Receiving passage from given terminal data to our main seam. -/
def Receives (u : ℝ) (H : Harbor) (b : ℝ) (x : Center 3) : Prop :=
  ∃ F : Cross 3,
    F.Passes H T.main T.m T.h (T.spin u) 1 (𝓝 (x, b, 0)) ∧ ‖(F (x, b, 0)).1‖ < T.r

/-- Sending passage to given terminal data. -/
def Sends (u : ℝ) (H : Harbor) (b : ℝ) (x : Center 3) : Prop :=
  ∃ y, ‖y‖ < T.r ∧ ∃ F : Cross 3,
    F.Passes T.main H T.m T.h (T.spin u) 1 (𝓝 (y, 0, b)) ∧ (F (y, 0, b)).1 = x

def Access (u : ℝ) (H : Harbor) (b ε : ℝ) : Prop :=
  ∀ x, ‖x‖ < ε → T.Receives u H b x ∧ T.Sends u H b x

/-- Access on both walls, para or wave for a prescribed speed set. -/
structure ExitAt (K : Set ℝ) (ε u : ℝ) : Prop where
  para : ∀ s : Split, s ≠ .C →
    ∃ H : Harbor, H.split = s ∧ H.IsPara ∧ T.Access u H 0 ε
  wave : ∀ s : Split, s ≠ .C → ∀ w ∈ K,
    ∃ H : Harbor, H.split = s ∧ H.IsWave ∧ T.Access u H (binaryAction s T.m T.h w) ε

/-- Terminal access at nearby spins. -/
def Exit (K : Set ℝ) : Prop :=
  ∃ ε > 0, ∀ᶠ u in 𝓝 1, T.ExitAt K ε u

end Setup

/-- Uniform access for sufficiently small spins on our sequence, with terminal
ball of scaled radius `c`. -/
def Station.UniformExit (S : Station) (K : Set ℝ) (σs : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∃ c > 0,
    ∀ᶠ z in atTop ×ˢ 𝓝 1, (S.setup (σs z.1) R).ExitAt K (c * σs z.1) z.2

theorem Station.UniformExit.eventually {S : Station} {K : Set ℝ} {σs : ℕ → ℝ}
    (h : S.UniformExit K σs) (hσ : SmallSpin σs) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, (S.setup (σs n) R).Exit K := by
  filter_upwards [h] with R hR
  obtain ⟨c,hc,hh⟩ := hR
  filter_upwards [hh.curry] with n hn
  exact ⟨_, mul_pos hc (hσ.pos n), hn⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two
