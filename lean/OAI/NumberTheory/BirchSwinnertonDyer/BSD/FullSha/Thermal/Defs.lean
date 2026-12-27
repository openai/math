module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thermal packing: setup

For the packing step of the FullSha argument.

`Setup.Ready` requires a game at every sufficiently low positive
temperature. Each board must pass an exponential moment test and admit
moves at every prescribed scale. Under this hypothesis,
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Setup.packing`
gives two distinct endpoints whose target flags have squared d₂ distance
at most `10^6 * s.error`.

The proof finds a single flag that predicts each endpoint in mean square,
with a different volume for each endpoint. A posterior estimate shows
that these volumes overlap enough to force a close pair.

This adapts the section “A sharp packing theorem for flags” of OpenAI's
*Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
universe uL

open BSD.P2 BSD.P2.SimpleScore
open Filter
open scoped Topology

/-- Ambient lattice for playing the thermal game. -/
structure Arena where
  L : Type uL
  [lat : Lattice L]
  [bdd : BoundedOrder L]
  [modular : IsModularLattice L]
  vol : L → ℝ
  full : IsFull vol
  unit : vol ⊤ = 1

attribute [instance] Arena.lat Arena.bdd Arena.modular

/-- Fixed data. Leg `none` is the root; `some i` are endpoints. -/
structure Setup where
  I : Type
  [finite : Fintype I]
  [nonempty : Nonempty I]
  θ : ℝ
  θ_pos : 0 < θ
  θ_lt : θ < 1/2
  /-- Maximum scale index. -/
  J : ℕ
  /-- Error allowance. -/
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1
  /-- Exponential budget. -/
  K : ℝ
  K_pos : 0 < K
  K_le : 4*K ≤ (Fintype.card I : ℝ) ^ θ
  /-- Probe score bound. -/
  M : ℝ
  M_one : 1 ≤ M
  /-- Common centroid for the Taylor expansion. -/
  A : ℝ
  A_nonneg : 0 ≤ A
  A_le : A ≤ M
  probe : Arena.{uL}
  /-- Probe targets (upper bounds on actual moves). -/
  G : Option I → SimpleScore probe.L
  G_lo (l) : const 1 ≤ G l
  G_hi (l) : G l ≤ const M
  dsq_lo (i) : 1-δ ≤ (G (some i)).dsq (G none) probe.vol
  dsq_hi (i) : (G (some i)).dsq (G none) probe.vol ≤ 2

attribute [instance] Setup.finite Setup.nonempty

namespace Setup

variable (s : Setup.{uL})

def r := 1-s.θ
def N : ℝ := Fintype.card s.I

/-- Signed exponent. -/
def a : Option s.I → ℝ
  | none => -1/s.r
  | some _ => 1/s.θ

/-- A permitted relative scale. -/
def Scale (c : ℝ) : Prop := ∃ j ≤ s.J, c = s.r ^ j

/-- A tuple of scores together with normalization `b` for the budget test. -/
structure Board where
  amb : Arena.{uL}
  X : Option s.I → SimpleScore amb.L
  b : ℝ

abbrev zero (U : Arena.{uL}) : s.Board := ⟨U, fun _ => 0, 1⟩

def factor (u : ℝ) := 1+(1/2+s.δ)*u^2

/-- Move at absolute scale `u` (to be `t*c`), with heat gain lower bound. -/
structure Move (u : ℝ) (H : Option s.I → SimpleScore s.probe.L) : Prop where
  lo (l) : const 1 ≤ H l
  hi (l) : H l ≤ s.G l
  gain (l) :
    1 + s.a l*u*s.A + (s.a l*u)^2*((s.G l).sq s.probe.vol/2 - s.δ) ≤
    (H l).law s.probe.vol (fun x => Real.exp (s.a l*u*x))

variable {s}

namespace Board

variable (B : s.Board)

/-- Join of endpoints. -/
def join : SimpleScore B.amb.L :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => B.X (some i))

/-- Exponential test. -/
structure Pass : Prop where
  b_pos : 0 < B.b
  test : B.join.mgf (B.X none) B.amb.vol ≤ s.K * B.b

variable (U : Arena.{uL}) (r : Rect B.amb.vol s.probe.vol U.vol)

/-- Pad the ambient without playing. -/
abbrev pad : s.Board where
  amb := U
  X l := (B.X l).pushL r.left
  b := B.b

/-- Append a move. -/
abbrev append (u : ℝ) (H : Option s.I → SimpleScore s.probe.L) : s.Board where
  amb := U
  X l := r.sum (B.X l) ((H l).scale u)
  b := B.b * s.factor u

end Board

/-- Admissible family at temperature `t`. -/
structure Game (t : ℝ) (F : s.Board → Prop) : Prop where
  pass : ∀ (B : s.Board), F B → B.Pass
  extend : ∀ (B : s.Board), F B →
    ∃ (U : Arena.{uL}) (r : Rect B.amb.vol s.probe.vol U.vol),
      F (B.pad U r) ∧
      ∀ c, s.Scale c → ∃ H, s.Move (t*c) H ∧ F (B.append U r (t*c) H)

variable (s)

/-- Packing hypothesis: legal play at every sufficiently low temperature. -/
def Ready : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ (F : s.Board → Prop) (U : Arena.{uL}), Game t F ∧ F (s.zero U)

def error := s.θ^2 + s.M*(s.J+1)*Real.sqrt s.δ + s.N*s.M^2*s.r^s.J

def Collision : Prop :=
  ∃ i j, i ≠ j ∧ (s.G (some i)).dsq (s.G (some j)) s.probe.vol ≤ 10^6*s.error

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
