module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Service.Eval
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Energy OAI.NumberTheory.HeckeWeil.AR MeasureTheory

variable {I Λ : Type} [Fintype I] [DecidableEq I]
  {C : Sheet} [C.Linear KB] [C.Length] {V : C.Ob}
  (g : Grid V I Λ) (A : Atlas I Λ)

namespace Grid

/-- Squared integral probe in the section EI block. -/
def zSq (x : I → ℤ) : (1 : Beta).Form I := (1 : Beta).sq (fun i ↦ x i)

structure SurfaceScores (s : (I → ℤ) → ℕ → C.Cut → ℝ) : Prop where
  anti (x) {Y} (hY : Y ≤ V.full) : Antitone (fun n ↦ s x n Y)
  endpoint (x n) : s x n V.full = (g.delta A x).deg V.full
  hypograph (x) {Y} (hY : Y ≤ V.full) (b : ℝ) :
    ((g.delta A x).Reg Y ∧ b ≤ (g.delta A x).deg Y) ↔ ∀ n, b ≤ s x n Y
  bot (x n) : s x n ⊥ = 0
  lipschitz (x n) : ∃ K, LipschitzOnWith K (s x n) (Set.Iic V.full)
  presentation (x n) :
    ∃ (h : ℕ) (c : V.Col) (_ : Nonempty c.I) (X : c.total.Lat),
      g.EvalShape A x h c X ∧
      ∀ Y : V.Lat, s x n Y = len (c.rep Y ⊓ X) - h * len Y

variable [Fintype Λ]

/-- Mixed Euler expression including graph charges. -/
def payment (x y : I → ℤ) {J : Type} [Fintype J] (F : J → C.Cut)
    (a : J → ℝ) (r : J → ℤ) : ℝ :=
  g.euler A (zSq x) (zSq y) +
    (∑ j, a j * (g.delta A (y + r j • x)).deg (F j)) +
    (∑ j, ∑ k, a j * a k * ((r j : ℝ) - r k)^2 * len (F j ⊓ F k)) / 2

/-- Surface inequality, before cancellation of the occupancy terms.
B is the span; H is the vertical twist coefficient. -/
def SurfaceBound (s : (I → ℤ) → ℕ → C.Cut → ℝ) : Prop :=
  ∀ (x y : I → ℤ) (n : ℕ)
    {J : Type} [Fintype J] (F : J → C.Cut), (∀ j, (g.d A).Reg (F j)) →
  ∀ (a : J → ℝ), (∀ j, 0 ≤ a j) →
  ∀ (r : J → ℤ) (B₀ : ℝ),
    let D := (g.delta A x).addCuts F a
    ∃ (B H : ℝ), B₀ ≤ B ∧
      let f := fun Y ↦ s y n Y + (∑ j, a j * (r j : ℝ)^2 * len (Y ⊓ F j)) + H * len Y
      g.payment A x y F a r + B * f V.full + H * D.deg V.full ≤
        ∫ t in Set.Ico (-B) B, f (D.hi t)

structure Surface : Prop where
  full (x) : (g.delta A x).FullOn V.full
  scale (x) {Y} (hY : (g.d A).Reg Y) (m : ℤ) :
    (g.delta A (m • x)).deg Y = (m : ℝ)^2 * (g.delta A x).deg Y
  scores : ∃ s, g.SurfaceScores A s ∧ g.SurfaceBound A s

end Grid

class SurfaceTheorem : Prop where
  surface
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A : Atlas I Λ) :
    g.Surface A

end OAI.NumberTheory.BSD.RADCOM.C11
