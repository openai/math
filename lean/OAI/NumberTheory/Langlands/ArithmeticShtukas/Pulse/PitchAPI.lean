module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Regret

/-!
# Goal of the interpolation estimate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open EN Lab ArithmeticIntersections Meters LatticeModifications Period
open Real MeasureTheory Filter Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}


namespace Scene

open Classical in
def tune (s : Scene ι E κ) (a : κ) (x : ℝ) : Scene ι E κ :=
  s.translate (Pi.single a x)

def pitch (s : Scene ι E κ) (J : Finset κ) (a : κ) (r : Dice κ) (x : ℝ) : Scene ι E κ :=
  (s.tune a x).cube J r

end Scene

namespace Arena

variable (D : Arena E)

@[instance_reducible]
def minor (V : Finset (Post E)) : World finiteKit V where
  gen := D.gen
  loc i := D.loc i
  sun i := D.W.sun i
  wt i := D.W.wt i
  height := D.W.height

def radius (s : Scene ι E κ) := √(D.w * s.S.total)

def voice (s : Scene ι E κ) (z : Watch s.Λ A) (t : ℝ) (j : Post E) : State (D.loc j) A :=
  Classical.epsilon (D.Says s j z t)

abbrev vocals (s : Scene ι E κ) (z : Watch s.Λ A) (V : Finset (Post E)) (t : ℝ) :=
  fun i : V => D.voice s z t i

def score (s : Scene ι E κ) (z : Watch s.Λ A) (V : Finset (Post E)) (t : ℝ) :=
  regret (D.minor V) (D.vocals s z V t)

structure Octaves (s : Scene ι E κ) (J : Finset κ) (a : κ) (C : ℝ) : Prop where
  one : 1 ≤ C
  out : a ∉ J
  high : ∀ᶠ x in atTop, D.Crew (s.tune a x) J C
  low : ∀ᶠ x in atBot, D.Crew (s.tune a x) J C

def Harmony (K : ℝ) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {A : Lab finiteKit}
    {s : Scene ι E κ} {J a C}, D.Octaves s J a C → 0 < D.radius s →
    ∀ {z : Watch s.Λ A}, s.Fed z → ∀ {b d}, s.Before b → s.Size z d →
    ∀ {V : Finset (Post E)}, V.Nonempty → (∀ i ∈ V, s.Monitor z i.2) →
    ∀ t : ℝ, 0 < t →
    ∫ x : unitInterval, ∫ r, D.score (s.pitch J a r x) z V t ≤
      K * (C * d * exp b / D.radius s)

def HarmonyAPI := ∃ K ≥ 1, D.Harmony K

class MinorLaw : Prop where
  law (V) : WorldLaw (D.minor V)

attribute [scoped instance] MinorLaw.law

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
