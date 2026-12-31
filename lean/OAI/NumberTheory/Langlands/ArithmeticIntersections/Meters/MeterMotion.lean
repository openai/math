module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
public import OAI.NumberTheory.Langlands.Jensen.Debt
public import OAI.NumberTheory.Langlands.Digit.WideMotion

/-! # Financing digit motions -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Jensen Filter Topology

universe u

variable {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C]
local notation "Gr" => Tilt p (Cp p)

/-- The meter motion at one source fiber `j` is given by a reading.
For economy the equality is only queried when the shifted shell is positive. -/
def ByReading (T : LMS C) (S : Study Gr) (V : Set (BLine Gr)) (g : Rack.Gens T Gr)
    (D : ALab finiteKit) (U : Gr → DShell p D) (t w : ℝ) {A : Row C}
    (x : Gr → T A) : Prop :=
  T.Convolution ∧ On T V g ∧
  ∃ (M : PosModel p T) (e : (M.row D).Iso A),
    M.Valid w ∧ M.Renders S V g ∧
    ∀ z, pt z ∈ V → PosModel.Positive (delta t (U z)) →
      x z = T.act e (M.read D (delta t (U z)))

class MeterMotion : Prop where
  funded_physical {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V}
    (hV : IsOpen V) (hS : V ⊆ S.region)
    {J : Type u} {C : J → Ac.{0}} [∀ j, Tensor (C j)] [∀ j, Rows (C j)]
    {F : Filter J} {T : ∀ j, LMS (C j)} {g : ∀ j, Rack.Gens (T j) (Tilt p (Cp p))}
    {A : ∀ j, Row (C j)} {x : ∀ j, Tilt p (Cp p) → T j (A j)}
    (D : ALab finiteKit) [PPower p D] {U} (hU : MovesOn S V U)
    {t w : J → ℝ} (ht : Tendsto t F atTop) (hw : ∃ B, ∀ᶠ j in F, w j ≤ B)
    (hx : ∀ᶠ j in F, ByReading (T j) S V (g j) D U (t j) (w j) (x j)) :
    Funded F T V g x
  funded_ordinary {p : Nat.Primes} {S : Study (Tilt p (Cp p))} {V}
    (hV : IsOpen V) (hS : V ⊆ S.region)
    {J : Type u} {C : J → Ac.{0}} [∀ j, Tensor (C j)] [∀ j, Rows (C j)]
    {F : Filter J} {T : ∀ j, LMS (C j)} {g : ∀ j, Rack.Gens (T j) (Tilt p (Cp p))}
    {A : ∀ j, Row (C j)} {x : ∀ j, Tilt p (Cp p) → T j (A j)}
    (D : ℕ → ALab finiteKit) [∀ i, PPower p (D i)]
    {s} {U : _ → OShell p (fun i => D i)} (hU : WideMovesOn s S V U)
    (hwD : s.FiniteRate (fun i => D i)) {i} (hi : Tendsto i F s.l)
    {t w : J → ℝ} (ht : Tendsto (fun j => t j / (s.n (i j) : ℝ)) F atTop)
    {w'} (hw : Tendsto (fun j => w j * ((s.n (i j) : ℝ)^3 * s.M (i j))) F (𝓝 w'))
    (hx : ∀ᶠ j in F, ByReading (T j) S V (g j) (D (i j)) (fun z => U z (i j)) (t j) (w j) (x j)) :
    Funded F T V g x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
