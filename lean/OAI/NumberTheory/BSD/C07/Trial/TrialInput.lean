module

public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.BSD.C07.Trial.Samples

/-!
# Trial input to empirical calibration

An interface packaging both the permanent trial input, and its augmentation
by one temporary trial for calibration. The latter only needs to give trial
statistics, not permanence properties.

Here we parameterize by recipes. In assembly use the probe recipes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial

open ShaFiniteness Stage Obj OrderDual
open RankCircuits.EC (Geo)
open scoped HeckeWeil.AR.DualLen

variable [RFClosed] {S : ArithSys} {E : Geo} {ι : Type} [Finite ι]

/-- Augmenting samples at one width by a temporary trial. -/
def tempCtx (T : Thermos S E ι) {d : Dial} (R : Recipe S E d)
    (i : ι) (τ : Dyad) (a : ι → ℚ) (s : Samples (T.X a)) (B : Box) (w : ℝ) :
    Ctx B (R.X T a B w).DCut :=
  (s.ctx B w).augment (· ⊗ᵈ (⊤ : R.fuel.DCut)) d
    (fun e => R.hit T i τ a B w (some e))

/-- Samples are chosen everywhere on the diagonal, but conditions only
on positive widths. Use with a valid thermos. -/
structure TrialInput (T : Thermos S E ι) (r : (d : Dial) → Recipe S E d) where
  s (a : ι → ℚ) : Samples (T.X a)
  ok {a} (ha : ∀ i, 0 < a i) : (s a).OK (S.goodEnv E)
  mark {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (i m) :
    (s a).Respects (s b) (T.mark i m a b)
  wall {a b} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
      {q} (hq : PktMode.axial.Active q) :
    (s a).Respects (s b) (T.wall q a b)
  pkt {a} (ha : ∀ i, 0 < a i) (B w) {c : Cell (T.Y a B w).Cut}
      (hc : (s a).TailCell B w c) (v g d) :
    c.Preserves (ofDual (T.pkt.Y (.diag a) B w v g d))
  temp (i : ι) (τ : Dyad) {a} (ha : ∀ j, 0 < a j)
      (d : Dial) (hi : a i = d.aq) (B w) :
    (tempCtx T (r d) i τ a (s a) B w).OK

end OAI.NumberTheory.BSD.C07.Trial
