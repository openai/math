module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keys


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol

open BSD.P2
open scoped Matrix

/-- Column data fixed across trials. -/
structure Plan (V : Log.Shape) where
  M : Log.Shape
  T : Log.Shape

/-- Data that one specifies at each sector. -/
structure View (V M T : Log.Shape) {n : ℕ} {B : Bridge} {σ : Bool} (c : B.Cloud n σ) where
  /-- Long combined label. -/
  label : B.E σ → B.J → V → ℤ
  /-- First short label. -/
  init : B.E σ → M → ℤ
  /-- Second short label. -/
  final : B.J → Matrix V M ℤ
  /-- Deck adjustments converting short to long, depending only on patch tag. -/
  toLong : c.tag → Matrix M M ℤ
  toShort : c.tag → Matrix M M ℤ
  /-- Moving tests, already scaled small. First includes all indices,
  even the ineligible. -/
  fA : B.I σ → Matrix T M ℂ
  fB : B.J → Matrix T M ℂ
  /-- Row to recover r * final by multiplying fB. -/
  read : B.J → T → ℝ

/-- Large modulus (2-power). -/
def modulus (n : ℕ) : ℤ := 2 ^ (n ^ 2)

/-- Auxiliary bound. -/
def large (n K : ℕ) : ℝ := Real.exp ((n:ℝ)^K)

namespace View

variable {V M T : Log.Shape} {n : ℕ} {B : Bridge} {σ : Bool} {c : B.Cloud n σ}
  (v : View V M T c)

/-- Shortening and test rules at one sector. -/
structure Good (K : ℕ) (r : V → ℂ) (γ : ArchSector)
    (g : Matrix V V ℤ) (lam : B.E σ → B.J → V → ℤ) : Prop where
  congr (i j u) : v.label i j u ≡ (g *ᵥ lam i j) u [ZMOD modulus n]
  undo (t) : v.toShort t * v.toLong t = 1
  factor (i j) : v.label i j =
    (v.final j * v.toShort (c.tagB j γ) * v.toLong (c.tagA i.val γ)) *ᵥ v.init i
  kill (i : B.E σ) : v.fA i.val *ᵥ (fun u => (v.init i u : ℂ)) = 0
  read (j) : r ᵥ* ((v.final j).map (fun x : ℤ => (x : ℂ))) =
    (fun u => (v.read j u : ℂ)) ᵥ* v.fB j
  short_init (i u) : |(v.init i u : ℝ)| ≤ Real.exp (shortScale n)
  short_final (j u u') : |(v.final j u u' : ℝ)| ≤ Real.exp (shortScale n)
  short_read (j u) : ‖v.read j u‖ ≤ Real.exp (shortScale n)
  deck_long (t u u') : |(v.toLong t u u' : ℝ)| ≤ large n K
  deck_short (t u u') : |(v.toShort t u u' : ℝ)| ≤ large n K

end View

/-- Resistance to moving elliptic masks at the error-comparison prefix. -/
structure Glitter (n K : ℕ) (B : Bridge) (σ : Bool)
    (x : B.I σ → Sec ℂ) (y : B.J → Sec ℂ) : Prop where
  size : ∃ Z : Finset ℂ, Z.card ≤ N (XY.t n) ^ K ∧
    (∀ z ∈ Z, ‖z‖ ≤ ((D n)^4)⁻¹) ∧
    (∀ γ i, x i γ ∈ Z) ∧ (∀ γ j, y j γ ∈ Z)
  slides (γ : ArchSector) : (B.A σ).Slides B.B γ.emb.toRingHom
    (fun i => x i γ) (fun j => y j γ)
    (N n) (duration n) ((D n)^3)⁻¹

def Funded (n : ℕ) (F : Finset (Place ℚ)) (B : Bridge) : Prop :=
  B.fee ≤ (((D n)^3)⁻¹ : ℝ) • gate F

namespace Plan

variable {V : Log.Shape} (P : Plan V)

/-- Data for one column. -/
structure Column (n : ℕ) where
  B : Bridge
  lam (σ : Bool) : B.E σ → B.J → V → ℤ
  cloud (σ) : B.Cloud n σ
  views (σ) : Sec (View V P.M P.T (cloud σ))

/-- Good column, with longer path labels than needed for the moving tests. -/
structure Column.Frames {n : ℕ} {P : Plan V} (C : P.Column (XY.t n))
    (K : ℕ)
    (r : V → ℂ) (F : Finset (Place ℚ)) (g : Sec (Matrix V V ℤ)) : Prop where
  fee : Funded n F C.B
  good (σ γ) : (C.views σ γ).Good K r γ (g γ) (C.lam σ)
  moving (σ u v) : Glitter n K C.B σ
    (fun i => (C.views σ).map (fun a => a.fA i u v))
    (fun j => (C.views σ).map (fun a => a.fB j u v))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hol.Plan
