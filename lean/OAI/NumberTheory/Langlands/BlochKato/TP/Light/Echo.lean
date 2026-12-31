module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Cover
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Comb
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film

/-!
# Light: refined packets and tuple observations

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

open scoped NNReal

/-- Displacement contact of positive supports at v. -/
def Contact {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] (v : Place ℚ) (F G : Profile K) : Prop :=
  ∃ x : PlacePt K, x.rational = v ∧ ∃ a b,
    0 < F a ∧ 0 < G b ∧ a⁻¹ * b ∈ x.D

/-- Each tooth has an increasing family of deeper seams. -/
structure Echo (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] extends Comb K where
  deep : I → ℕ → Profile K

section Echo
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Quality of an echo. Plateau depth, if needed, is a separate hypothesis. -/
structure Echo.Chamber (e : Echo K) (R : Rates K) (v : Place ℚ) : Prop where
  comb : e.OK R
  gentle (i n) : Gentle (e.deep i n)
  mono (i) : Monotone (e.deep i)
  start (i) : e.F i ≤ e.deep i 0
  stretch (i n) (s : ℝ≥0) : ∃ m, s • e.deep i n ≤ e.deep i m
  apart (n) : Pairwise fun i j => ¬Contact v (e.deep i n) (e.deep j n)
  dense (ε : ℝ) : 0 < ε →
    ∃ n, e.P.mass - ∑ i, (e.P ⊓ e.deep i n).mass < ε

end Echo

section Away

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def Away (v : Place ℚ) (c : Bool → Pole K) : Prop :=
  ∀ i, Pole.pin K (Pin.base v) ⊓ c i = 0

namespace Film

variable {E : Point} {A : Type} [AddCommGroup A] [Module E.R A] {D : Type} [AddCommGroup D]
variable (p : Film K E A D) (v : Place ℚ)

def wAway (d : D) := ⨆ c, ⨆ (_ : Away v c), p.w (d + p.cut c)

def zAway (F : Profile K) (d : D) := ⨆ c, ⨆ (_ : Away v c), p.z F (d + p.cut c)

def duo (a b : Pole K) (d : D) :=
  p.wAway v (d - p.x a) ⊔ p.wAway v (d - p.y b)

/-- Tuple kernel on away sections. -/
def block (a b : Pole K) (d : D) {J : Type} (e : J → Echo K) (h : ∀ k, (e k).I) :=
  ⨅ n, (p.duo v a b d ⊔ ⨆ k, p.zAway v ((e k).deep (h k) n) d)

end Film

end Away

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
