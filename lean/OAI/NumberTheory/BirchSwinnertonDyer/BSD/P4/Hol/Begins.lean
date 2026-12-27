module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Witness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Candidate


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 Filter
open scoped _root_.Matrix
/-- Lift the sector action on a coefficient modulo a dyadic accuracy. -/
def Emboss (V : Primary) (n : ℕ) (g : Sec (Matrix V.obj.ι V.obj.ι ℤ)) :=
  ∀ γ, (g γ).castInt (ZMod (2 ^ n)) =
    (V.obj.act ⟨2, Nat.prime_two⟩ γ.gal).map (PadicInt.toZModPow n)

variable {Y : Primary} (m : Marking Y)

/-- Testing row r along direction v. -/
def Tune (V : Primary) (r : V.obj.ι → ℂ) (v : V.obj.ι → ℤ) :=
  ∃ (P : Plan (.of V.obj.ι)) (K : ℕ) (F : Finset (Place ℚ)),
    ∀ᶠ n in atTop, ∃ g, Emboss V (XY.g n) g ∧
      ∃ c : P.Column (XY.t n), c.Frames K r F g ∧
        ∀ σ i j u, c.lam σ i j u ≡ v u [ZMOD 2]

/-- The lift adjusted by a vector. -/
def adjust (x : Y.obj.ι → ℂ) : m.E.obj.ι → ℂ :=
  (fun i => (m.lift i : ℂ)) - m.ι.hom.matrix.castInt ℂ *ᵥ x

/-- The adjusted vector lies in a candidate.
To be achieved via path geometry. -/
def Begins (x : Y.obj.ι → ℂ) :=
  ∃ F, m.E.Candidate F ∧ adjust m x ∈ F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol
