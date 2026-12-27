module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Collision
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Broadcast

/-!
# Soundness request for terminal argument

The `Sound` interface, if satisfied, allows horizontal transfers satisfying
the Band property to lead to contradiction by choosing a marker collision
and a signal broadcast.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 H Obs


namespace Terminal

variable {A : Arith} [Shifts A] {k : Knob}

/-- Soundness at the current stage: a collision, broadcast and shifts
cannot give rise to the maskable band property. -/
def Sound (K₀ : Level) (T : Tape A) (D : BitDeck A) (s : Stage k) : Prop :=
  ∀ (K : Level) (h : K₀ ≤ K) (p : Nat.Primes), K.Unram p →
    s.P ≤ Real.log p → Real.log p ≤ 2*s.P →
    ∀ (ι : Type) [Fintype ι] (e : Events A ι), e.θ = s.θ →
      ∀ (Γ : Type) [AddCommGroup Γ] [BitSpace Γ]
        (q : Pins K p → (Fin s.m → ℤ) →+ Γ) (a : Fin s.m → ℤ),
        Collide s (Region.pins A K p) (fun v => D.label (T.obj 1) (q v) a)
          (fun v => D.label (T.obj 1) (q v) 0) →
          ∀ (Y : Type) [AddCommGroup Y] [BitSpace Y] (tick : ZMod s.r →+ Y) (W),
            Broadcast D (T.obj 1) tick W →
              ∀ f : ι → Cassette s Γ → Y,
                (∀ i x b c, f i (x, b+c) = f i (x,b) + if e.side i then tick c else 0) →
                ∀ (R : A.C) [Neutral R], mass R = 1 →
                  ¬ Band s (fun v => D.label (T.obj 1) (q v) a) T h e
                    (fun i => (D.shift (T.obj 1) (ZMod s.r) (f i)).after R) (W.cylL R)

end Terminal
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
