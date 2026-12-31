module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Meter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Scene.SceneDigit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Single
public import OAI.NumberTheory.Langlands.Base.Sector

/-!
# API: pulse installation on a single interval

Input from BX via scalar covector observation (Paper 5,
`pulse:install`, short pieces). Peak bound for the observation.
Cost uniform at fixed lines and rational lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN ArithmeticIntersections LatticeModifications Real

def Broadcast {B : Base} {N : Sky finiteKit B.R}
    (P : PlaceTower) (mtr : Meter B N)
    {E : GField} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {A : Lab finiteKit}
    (s : Scene ι E κ) (z : Watch s.Λ A) (x : State N.gen A) : Prop :=
  ∀ (p : Nat.Primes) (ω : (B.prime p).Eval) (v : AbovePrime E p),
    B.sector p ω E.toLField = v.val → s.Good v →
    ∀ t : ℝ, 0 < t → ∃ b, s.through P v b t ∧
      s.plays P v (mtr p ω) z b t (N.fiberSun ω (dilate t x))

structure PieceAPI (B : Base) (N : Sky finiteKit B.R) (E : GField)
    (P : PlaceTower) (mtr : Meter B N) (w : ℝ) : Prop where
  piece {ι : Type} [Fintype ι] [DecidableEq ι]
      (L : Lines ι E) (K : AddSubgroup (ι → ℚ)) :
    ∃ C : ℝ, ∀ (Λ : Period ι), Λ.rat = K →
      ∀ {A : Lab finiteKit} (z : Watch Λ A), z.Bits →
      ∀ (h : ι → ℝ), z.Peak L h →
      ∀ (i : ι) (a b : ℝ), a < b → b ≤ a + log 2 →
      ∃ x : State N.gen A,
        dist x 0 ^ 2 = w * (b - a) ∧
        N.height x ≤ ((w * (exp b - exp a) * max 0 (L.avg h i) + C * exp b : ℝ) : EReal) ∧
        Broadcast P mtr (⟨L, Λ, Sheet.single i a b⟩ : Scene ι E Unit) z x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
