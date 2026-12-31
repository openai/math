module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Arena
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cube

/-!
# Binary binding, readout of the cone sum
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Real Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Arena

variable (D : Arena E)

def Projects (s : Scene ι E κ) (j : Post E) (z : Watch s.Λ A) (x : State D.gen A) :=
  ∀ t, 0 < t → D.Says s j z t (D.send j t x)

/-- When two sub-sheets form a plain union inside a larger monitored
sheet, their sightings combine. No finance hypothesis. -/
def Binds : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Lab finiteKit} (s : Scene ι E κ) {z : Watch s.Λ A} {j : Post E},
    s.Good j.2 → s.Even z j.2 →
    ∀ {κ₁ κ₂ κ₃ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    {X : Sheet ι κ₁} {Y : Sheet ι κ₂} {Z : Sheet ι κ₃} {x y},
    Z.count = X.count + Y.count → Z.count ≤ s.S.count →
    (∀ u i, Z.count u i ≤ 1) →
    D.Projects (s.change X) j z x → D.Projects (s.change Y) j z y →
    D.Projects (s.change Z) j z (coneAdd x y)

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Single-piece cost input for installation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections Meters LatticeModifications Period Real Filter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField}
  {A : Lab finiteKit} {s : Scene ι E κ} {z : Watch s.Λ A}

namespace Arena

/-- Raw installation on each single short piece.
Input from BX, via scalar covector installation. -/
def Reels (D : Arena E) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (L : Lines ι E) (K : AddSubgroup (ι → ℚ)),
    ∃ C : ℝ, ∀ (Λ : Period ι), Λ.rat = K →
      ∀ {A : Lab finiteKit} (z : Watch Λ A), z.Bits →
      ∀ (h : ι → ℝ), z.Peak L h →
      ∀ (i : ι) (a b : ℝ), a < b → b ≤ a + log 2 →
      ∃ x : State D.gen A,
        dist x 0 ^ 2 = D.w * (b - a) ∧
        D.W.height x ≤ ((D.w * (exp b - exp a) * max 0 (L.avg h i) + C * exp b : ℝ) : EReal) ∧
        let s : Scene ι E Unit := ⟨L,Λ,Sheet.single i a b⟩
        ∀ j : Post E, s.Good j.2 → D.Projects s j z x

end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
