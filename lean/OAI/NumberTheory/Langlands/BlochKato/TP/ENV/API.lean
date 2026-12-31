module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Warren
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chord

/-!
# Envelope coefficients (Cafe)

Main contract used by Crown. The stage digit warp carries ordinary scalar
operators and local clocks. Given global representations with appropriate
BKF kits (and on condition of scalar stage hypotheses), it supports the
coefficient constructions:
* a coated family seated for any sufficiently large constant, for a kit
  or for a Tate power;
* the Wing law in the kit case;
* a map from any sufficiently negative Tate power into the kit patch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Armor Filter BKF
open Shader

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

structure Cafe {R : Type} [Ring R] {p : ℕ} [Fact p.Prime]
    {X : Warp R (Paint K)}
    (g : Gleam p X (tack K)) (D : Finset (Place ℚ)) : Prop where
  kit {I : Type} [Fintype I] [DecidableEq I]
      {k : Kit p I} {W : k.Wing} (w : W.Sound.{0})
      {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
      (hr : Sound ρ D) (res : ∀ v, ρ ((base p).galMap v) = k.ρ v) :
    ∀ᶠ c : ℝ in atTop, ∃ (T : Staff X I) (O : Coat (ofKit k) T),
      O.c = c ∧ O.Seated ρ D g ∧ O.Warren ρ D g W
  plus (n : ℕ) (hr : Sound (square ℚ p n) D) :
    ∀ᶠ c : ℝ in atTop, ∃ (T : Staff X Unit) (O : Coat (Shader.plus p n) T),
      O.c = c ∧ O.Seated (square ℚ p n) D g
  minus (n : ℕ) (hr : Sound (square ℚ p (-n : ℤ)) D) :
    ∀ᶠ c : ℝ in atTop, ∃ (T : Staff X Unit) (O : Coat (Shader.minus p n) T),
      O.c = c ∧ O.Seated (square ℚ p (-n : ℤ)) D g
  rib {I : Type} [Fintype I] [DecidableEq I] {k : Kit p I} (w : k.Sound.{0})
      {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} (hr : Sound ρ D)
      {n : ℕ} (low : k.n ≤ n)
      {U : Staff X Unit} {A : Coat (Shader.minus p n) U}
      {T : Staff X I} {O : Coat (ofKit k) T}
      (a : A.Seated (square ℚ p (-n : ℤ)) D g) (o : O.Seated ρ D g) :
    ∃ F : Rib U T, F.Injected A O

def CafeAPI : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {S : Stage K} {p : ℕ} [Fact p.Prime]
    {g : Gleam p (S.spools.warp p) (tack K)} {D},
    S.Primed → (∀ U, (S.F U).Chord) → Strong S → Safe p D → g.Vicinal → Cafe g D

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
