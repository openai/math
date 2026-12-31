module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth
public import OAI.NumberTheory.Langlands.EN.GoodWorld

/-!
# Arithmetic arena of pulse experiments
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
    {A : Lab finiteKit}

/-- All finite sectors at E. -/
abbrev Post (E : GField) := Σ p : Nat.Primes, AbovePrime E p

structure Arena (E : GField) where
  P : PlaceTower
  w : ℝ
  W : World finiteKit (Post E)
  meter (j : Post E) : PhysicalModel j.1 (W.loc j)

namespace Arena

variable (D : Arena E)

abbrev gen := D.W.gen
abbrev loc := D.W.loc

class Good : Prop where
  world : GoodWorld D.W
  dense (A : Lab finiteKit) : Dense {x : State D.gen A | D.W.height x < ⊤}
  player (j) : Player (D.meter j) D.w
  weight (j) : D.W.wt j = (Fintype.card (AbovePrime E j.1) : ℝ)⁻¹
  recognize {A : Lab finiteKit} (j : Post E) (x y : State D.gen A) (d : ℝ) :
    (∀ t : ℝ, 0 < t → dist (D.W.sun j (dilate t x)) (D.W.sun j (dilate t y)) ≤ t * d) →
      dist x y ≤ d
  pos : 0 < D.w
  lower : ∃ c > (0 : ℝ), ∀ j, c ≤ D.W.wt j

attribute [scoped instance] Good.world

abbrev send (j : Post E) (t : ℝ) (x : State D.gen A) :=
  D.W.sun j (dilate t x)

abbrev Says (s : Scene ι E κ) (j : Post E) :=
  @Scene.Spoken ι κ _ _ _ E j.1 _ A s D.P j.2 (D.meter j)

/-- The prescribed observation agrees at all even posts (through
all times). -/
def Ticket (s : Scene ι E κ) (z : Watch s.Λ A) (x : State D.gen A) : Prop :=
  ∀ j : Post E, s.Good j.2 → s.Even z j.2 →
    ∀ t, 0 < t → D.Says s j z t (D.send j t x)

/-- Weak existence for a scene and all observations. -/
def Seats (s : Scene ι E κ) : Prop :=
  ∀ {A : Lab finiteKit} (z : Watch s.Λ A), s.Fed z → ∃ x, D.Ticket s z x

def sit (s : Scene ι E κ) (z : Watch s.Λ A) : State D.gen A :=
  Classical.epsilon (D.Ticket s z)

lemma seated {s : Scene ι E κ} (k : D.Seats s) {z : Watch s.Λ A} (hz : s.Fed z) :
    D.Ticket s z (D.sit s z) :=
  Classical.epsilon_spec (k z hz)

variable [D.Good]

omit [Fintype κ] in
lemma booth {s : Scene ι E κ} (j : Post E) (g : s.Good j.2) :
    Booth s D.P j.2 (D.meter j) D.w :=
  ⟨Good.player j,g⟩

lemma wt_pos (j : Post E) : 0 < D.W.wt j :=
  let ⟨_,c,h⟩ := Good.lower (D := D)
  c.trans_le (h j)

end Arena

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
