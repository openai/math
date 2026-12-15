module

public import OAI.NumberTheory.Beal.Segre.Coefficients
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open ProbeCalculus Cone Real

/-- Independent inputs in left/right sectors. -/
abbrev env (g : Angle) (n : ℕ) (R : Type) : Env (Bool × Fin n → R) :=
  Env.pi fun i => Env.atom (g.side i.1) R

lemma typed {g : Angle} {n : ℕ} {R Y : Type} (f : (Bool × Fin n → R) → Y) :
    (env g n R).Typed g.all f :=
  fun _ _ he => congrArg f <| funext fun i => he i (g.side_le i.1)

variable {ι : Type} {u : Ultrafilter ι}

/-- Read probe on each output coordinate. -/
def outputs {L : Series u} (g : Angle) (n : ℕ) {R : ι → Type}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    (P : Probe L g.all R) : Read L (fun i => env g n (R i)) :=
  Finset.univ.sup fun k : Fin (2*n-1) => P.read fun _ x => coeff x k

/-- Output taps at height h, masked to the middle sector. -/
def taps (L : Series u) (g : Angle) (n : ℕ) (F : Type) [CommRing F] [Finite F] (h : ℝ) :
    Read L (fun _ => env g n F) :=
  outputs g n (Probe.mask g.mid 0 (up h))

/-- Segre bound with square-root and angular losses. -/
def Saturated (L : Series u) : Prop :=
  ∀ (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] (h : ℝ), 0 ≤ h →
    Asymptotic.const u (h * g.ω * log (Nat.card F) *
        (2*(n:ℝ) * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps L g n F h).cost

end OAI.NumberTheory.Beal.Segre
