module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.QuietProps

/-!
# Tipping a Quiet master onto an offset disk

Interface from the tilted mask argument of Ri3. The leading and insertion
columns are traced exactly (after a spatial crop). Following the Wick
convention of the master, the lower-order H coefficient is bundled with V,
so H has only its cubic block here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Stat Ultra Stat.Rf Stat.D

local notation "N" => Freq.N

structure Program [Freq] {T : Hy Type} (P : Hy Plan) (ℓ : Hy ℝ) (i : Side)
    (c : Hy Chart) (p : Family (T → Pieces NoiseSlot))
    (F : Family (T → Blocks RawIx NoiseSlot)) : Prop where
  seed : Rf.Seed F
  hs (t : Family T) : OBall sharp 1 (Function.uncurry (F t .v1)) N⁻¹
  a : Ev (∀ t, F t .a = crop P ℓ i c N ∘ (p t).A)
  h1 : Ev (∀ t, F t .h1 = 0)
  h3 : Ev (∀ t, F t .h3 = crop P ℓ i c N ∘ (p t).H3)

/-- After removing the two sets of exact columns, read through a larger cap.
The high-probability remainder estimate holds even for parameter choices that
depend on the noise. -/
def Prepared [Freq] {T : Hy Type} (P : Hy Plan) (ℓ : Hy ℝ) (i : Side) (c : Hy Chart)
    (p : Family (T → Pieces NoiseSlot)) : Prop :=
  ∃ F : Family (T → Blocks RawIx NoiseSlot), Program P ℓ i c p F ∧
    ∀ᶠ (ω : Family Dice) in odds, ∀ t : Family T, ZRead (p t) ω →
      RBall subpow.Little (vsob 0.505)
        (lpLow (N ^ 2 / 8) (traceRaw P ℓ i ((p t).X N ω - ((p t).readA ω + (p t).readH ω))) +
          crop P ℓ i c N ((p t).readA ω + (p t).readH ω) - value ω (F t))
        N⁻¹

class API : Prop where
  patch [Freq] [Later] {K : Hy (Set Core)} {period : Hy ℕ} {ag δ : ℝ}
    {wave : Family (Core → Render.Seed → NoiseSlot → Render.Tensor)}
    {M : Family (Master NoiseSlot)} {d : Hy Core} {c : Hy Chart}
    {T : Hy Type} [Testable T] [∀ [UIdx], Nonempty T] {U : Family (T → Parts)}
    {P : Hy Plan} {ℓ : Hy ℝ} (i : Side) :
    Regime K period → Ev (d ∈ K) →
      (∀ ⦃x : Hy (V 4)⦄, Ev (x ≠ 0) → Halo 1 {a | Sliced (EAlg.mat a)} (d.g x)) →
      Chart.Valid c → Room P ℓ → GoodAg ag → GoodDelta ag δ →
      Quiet K period ag δ wave M → Batch d δ U →
      SharpProfile (fun _ : T => crop P ℓ i c N ∘ wave d 0) →
      Prepared P ℓ i c (fun t => M d (U t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Tilt
