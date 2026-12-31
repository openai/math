module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic

/-!
# Prescription data

For [V] D11: a score is meant to provide a successful right-multiplier
prescription in the solver (`Plays`). Compare `Coat`: there we just have homogeneous
symbols; here we specify also the full multiplier itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red
open Torus (br)

/-- Prescription:
* `M`: multiplier of order `-1`, taking values in metrics and commands.
* `b`: determines its leading symbol `ia` (with vanishing at launch).
* `S`: scalar symbol at each level, specifying the energy test `B`.
* `R`: regularizer (`Sep`, `Reg`). -/
structure Score where
  M : Met →ₗ[ℝ] Cell
  b : PDO.Symb 4 ℝ
  S : ℝ → PDO.Symb 4 ℝ
  R : Met → Met

instance : Nonempty Score := ⟨⟨0, 0, 0, 0⟩⟩

def Score.ia (u : Score) : PDO.Symb 4 := fun z =>
  Complex.I * ((z.1 0 / len z.1 * u.b z : ℝ) : ℂ)

def Score.B (u : Score) (s : ℝ) (f : Met) : Met :=
  DSS.op (fun z => u.S s z) f

/-- Symbol bounds (standard `(1,0)` class, order `m`) through `n` derivatives. -/
structure Slow (n : ℕ) (k : ℕ) (m C : ℝ) (a : PDO.Symb 4 ℝ) : Prop where
  per (ξ) : DSS.Per k (fun x => a (x, ξ))
  smooth (z) : z.1 ≠ 0 → CAt n a z
  bound (z) : z.1 ≠ 0 → ∀ w : List (PDO.Letter 4), w.length ≤ n →
    ‖pds w a z‖ ≤ C * (br z.2 ^ m *
      (w.map ((DSS.standard ordinary).cap z)).prod)

/-- Multiplier bounds, energy tests, symbol conditions; at levels `I`, with constant
`C` (use `C ≥ 1`). In particular `dT ∘ M` coercive (`Strong`); `b` nonvanishing in
the high characteristic region (`b_ne`). -/
structure Plays (n k : ℕ) (C : ℝ) (x : Cell) (r : Ref) (I : Set ℝ) (u : Score) : Prop where
  allowed (f) : Has k 30 f → (u.M f).Allowed false lip
  cmd (f) : Has k 30 f → Gear.Bd k n (u.M f).cmd (C * Mn k 0 f)
  metric (f s) : s ∈ I → Has k 30 f → Has k s f →
    Gear.Bd k (s + 1) (u.M f).g (C * Mn k s f)
  leads (f s) : s ∈ I → Has k 30 f → Has k s f →
    Gear.Bd k (s + 2) ((u.M f).g - DSS.op u.ia f) (C * Mn k s f)
  coercive (s) : s ∈ I →
    Strong k s (u.B s) (fun f => dT r x (u.M f)) (1 / C)
  sep (s) : s ∈ I → Sep k s (u.B s) u.R (1 / C)
  reg (s) : s ∈ I → Reg k s u.R C
  b_slow : Slow n k (-1) C u.b
  b_odd (z ξ) : z ≠ 0 → u.b (z, -ξ) = -u.b (z, ξ)
  b_ne (z ξ) : z ≠ 0 → C ≤ br ξ → |(x.g z).inv.bil ξ ξ| ≤ br ξ ^ 2 / C →
    (C * br ξ)⁻¹ ≤ |u.b (z, ξ)|
  S_slow (s) : s ∈ I → Slow n k (2 * s) C (u.S s)
  S_even (s) : s ∈ I → ∀ z ξ, z ≠ 0 → u.S s (z, -ξ) = u.S s (z, ξ)
  S_pos (s) : s ∈ I → ∀ z ξ, z ≠ 0 → br ξ ^ (2 * s) / C ≤ u.S s (z, ξ)

/-- Family of successful prescriptions on `A`, with `M` continuous in the parameter. -/
structure Performance (n k : ℕ) (C : ℝ) (x : X 4 → Cell) (r : X 4 → Ref)
    (A : Set (X 4)) (I : Set ℝ) (u : X 4 → Score) : Prop where
  plays (t) : t ∈ A → Plays n k C (x t) (r t) I (u t)
  cont_cmd (f) : Has k 30 f → Gear.ContinuousOn k n (fun t => ((u t).M f).cmd) A
  cont (f) : Has k 30 f → Gear.ContinuousOn k 30 (fun t => ((u t).M f).g) A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
