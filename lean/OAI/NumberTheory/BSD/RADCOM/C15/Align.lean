module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Back
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall

/-!
# Alignment and support

`M.Align p q A B U V e` is difference alignment at thickness e.
`M.Supported` is support on a family of rational labels at
thickness 2 and low cost on arbitrarily distant simultaneous centers.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet LitMult Filter OAI.NumberTheory.HeckeWeil.AR

variable {a : ℕ}

/-- Difference of the two marker rows. -/
def Post.diff (p q : Post a) : QRow ℕ := QMat.unitRow p.z - QMat.unitRow q.z

def startPost (i : Fin a) : Post a := ⟨i,(i,0)⟩

variable {T : Tower} {W : Coh} (M : Mix T W a)

/-- Coordinate-label test (shortening). -/
abbrev test (p : Post a) (A : HMat ℕ) (d : Coord) (x : Option KB) (r : ℚ) :=
  M.short p.fr A (d.width p.z r) (d.ell T.E p.z x r)

/-- Difference alignment. Use with widths positive and large
relative to e in the marker. -/
structure Align (p q : Post a) (A B : HMat ℕ) (U V : W.G.Back.Cut) (e : ℚ) : Prop where
  apart : p.Apart q
  le : U ≤ (M.H p.fr A).full
  right : V ≤ (M.H q.fr B).full
  kill : U * V ≤ (M.short (p.fr ⊔ q.fr) (A+B) (e • (p.diff q).sq)
    (wall T.E .E (p.diff q) 0 e)).ker


/-- Support on a family of rational labels at thickness 2, price ≤ Rm. -/
def SupportedAt (p : Post a) (R : ℝ) (c : ℚ) : Prop :=
  ∃ x : Coord → Option KB, (∀ d, RationalLabel (x d)) ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N ≤ m ∧ m ≤ 2*N ∧
      let A := (m : ℚ) • p.ray c
      ∃ U : W.G.Back.Cut, W.Regular (M.obj p.fr A) U ∧ U ≠ ⊥ ∧
        W.cost (M.obj p.fr A) U ≤ R * m * len U ∧
        ∀ d, U ≤ (M.test p A d (x d) 2).ker

/-- Simultaneous endpoint support, with cost parameter R
small relative to the squared centers. -/
def Supported : Prop :=
  ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ i : Fin a, ∃ c : ℚ,
    200 * (a : ℝ) * R ≤ (c : ℝ)^2 ∧ M.SupportedAt (startPost i) R c

end OAI.NumberTheory.BSD.RADCOM.Mix
