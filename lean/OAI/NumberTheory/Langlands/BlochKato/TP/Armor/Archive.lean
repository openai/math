module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level
public import OAI.NumberTheory.Langlands.BlochKato.TP.Puissance
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era

/-!
# A2 postcard relation to ordinary motions
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

open Filter Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
variable {I : ℕ → Type} {p : ℕ} [Fact p.Prime] {J : Type}

abbrev pairCell (S : Stage K) (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  S.F (digits p (height p n) Bool)

abbrev soloCell (S : Stage K) (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  S.F (digit p (height p n))

abbrev vaults (S : Stage K) (p : ℕ) [Fact p.Prime] (I : ℕ → Type) :=
  fun n (_ : I n) => pairCell S p n

abbrev charge (D : Finset (Place ℚ)) (x : ℕ) : HD I K :=
  mark x (HP.stamp D (HB.natScale ^ 4))

abbrev dime (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] (D : Finset (Place ℚ)) (x n : ℕ) : Paint K :=
  tack K x (Pixel.stamp D ((n : ℝ) ^ 4))

/-- On every fixed postcard, motion at a prescribed stamp is inked by
a sequence of ordinary operators; also there are companion scalar (as
opposed to Bool-doubled) operators. Both are eventually Tinted, so
Tinted.natural can relate them through maps of the coefficient systems. -/
def Archive (S : Stage K) (T : Zoom S.E) (D : Finset (Place ℚ))
    (ρ : AbsGal ℚ → Matrix J J ℤ_[p])
    (M : CX.Roll (T.fleet (vaults S p I)) J) : Prop :=
  ∀ {x y : ℕ}, x ≠ y → ∀ {e : Seam K}, Postcard e →
  ∃ (g : ∀ n, Matrix J J ((pairCell S p n).Op (pairCell S p n) {seam x y e} (dime K D x n)))
    (f : ∀ n, Matrix J J ((soloCell S p n).Op (soloCell S p n) {seam x y e} (dime K D x n)))
    (hc : Cart {seam x y (HS.const I e)} (fun _ _ => {seam x y e}))
    (hr : Draw (charge D x : HD I K) (fun n _ => dime K D x n)),
    (∀ i j, T.InksOp (vaults S p I) (vaults S p I) hc hr
      (M.move x y (HS.const I e) (charge D x) i j)
      (fun n _ => g n i j)) ∧
    (∀ᶠ n in uf.f, Tinted (height p n) ρ (g n) ∧ Tinted (height p n) ρ (f n))
