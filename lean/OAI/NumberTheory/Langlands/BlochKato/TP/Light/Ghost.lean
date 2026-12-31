module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Echo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Match

/-!
# Light: ghost tuple API

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D]

namespace Film

variable (p : Film K E A D)

/-- Conclusions on a family of tuple kernels. -/
structure Split (v : Place ℚ) (a b : Pole K) {J : Type} (e : J → Echo K) : Prop where
  lower (d h) : p.duo v a b d ≤ p.block v a b d e h
  upper (d h) : p.block v a b d e h ≤ p.wAway v d
  detect {d x} : x ∈ p.wAway v d → (∀ h, x ∈ p.block v a b d e h) →
    x ∈ p.duo v a b d
  epic (d) (x : (∀ k, (e k).I) → A) : (∀ h, x h ∈ p.wAway v d) →
    ∃ y ∈ p.wAway v d, ∀ h, y - x h ∈ p.block v a b d e h
  pair {d} : Pole.width a ≤ p.u d → Pole.width b ≤ p.v d →
    p.w d ⊔ p.duo v a b d = p.wAway v d ∧
    p.w d ⊓ p.duo v a b d = p.w (d - p.x a) ⊔ p.w (d - p.y b)
  move {c} : Away v c → ∀ d h,
    p.block v a b (d + p.cut c) e h = p.block v a b d e h
  incident {d x} (k : J) (i) :
    p.Wide (slack (e k).toComb a b) d → x ∈ p.w d →
    (∀ h : ∀ k, (e k).I, h k = i → x ∈ p.block v a b d e h) →
    x ∈ p.joint a b ((e k).F i) d

structure Ghost (R : Rates K) : Prop where
  split {v A₁ B₁} {J : Type} [Finite J] {e : J → Echo K} :
    0 ≤ A₁ → 0 ≤ B₁ →
    (∀ k, (e k).Chamber R v) →
    (∀ k, MaxPlateau (e k).P v A₁ B₁) →
    p.Split v (coin K v A₁) (coin K v B₁) e

end Film

def GhostAPI (R : Rates K) : Prop :=
  ∀ {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
    {D : Type} [AddCommGroup D] {p : Film K E A D},
    p.Lit R → p.Ghost R

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
