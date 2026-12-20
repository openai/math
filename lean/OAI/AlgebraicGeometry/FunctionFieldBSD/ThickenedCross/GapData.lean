module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Thin
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GraphBundle
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound

/-!
# Conditions for uniform geometric gap

Basic boundedness, numerical comparison conditions, vacuum positive-density
and stability, charged no-section. Vacuum will additionally have evaluation
conditions (not here).
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf Detection

variable {k ι₀ ι : Type} [Field k] {d q : ℕ}
  [Fintype ι] [DecidableEq ι] [Fintype ι₀] [DecidableEq ι₀]

namespace Panel

variable {n : ℕ} (P : Panel k d)

structure Bounded (C : ℤ) (E : (P.D n).TB ι) : Prop where
  neutral : E.Neutral
  bound : E.sheaf.HasBound (P.HD n) C

/-- Rank-normalized dimension for neutral bundles. -/
def nh (E : (P.D n).TB ι) (i : ℤ) : ℝ :=
  (E.sheaf.h (P.baseD n) i : ℝ) / Fintype.card ι

/-- Rank-normalized Euler characteristic for neutral bundles. -/
def neuler (E : (P.D n).TB ι) : ℝ :=
  (E.sheaf.euler (P.baseD n) : ℝ) / Fintype.card ι

/-- Restrict sections. -/
def secThin {m : ℕ} (h : m ≤ n) (E : (P.D n).TB ι) :
    E.sec (P.baseD n) → (P.thin h E).sec (P.baseD m) :=
  fun s => ⟨_, Scheme.TB.Reg.pull s.property _⟩

end Panel

namespace Board

variable (B : Board k d q)

/-- Section-stable vacuum. -/
structure VacuumBase (A : ℕ) (C : ℤ) (ρ : ℝ) (E : (B.D (q*A)).TB ι) : Prop where
  bound : B.Bounded C E
  density : ρ ≤ B.nh E 0
  thin (r) (hr : 1 ≤ r) (hrq : r ≤ q) :
    Function.Bijective (B.secThin (Nat.mul_le_mul_right A hrq) E)

/-- Charged situation. -/
structure ChargedData (A : ℕ) (C : ℤ) (E : Pos q → (B.D (q*A)).TB ι) : Prop where
  bound (i) : B.Bounded C (E i)
  bad : ∃ i, ∀ r, 1 ≤ r → ∀ (hrq : r ≤ q),
    (B.thin (Nat.mul_le_mul_right A hrq) (E i)).sheaf.h (B.baseD _) 0 = 0

/-- Numerical conditions for comparing to vacuum. -/
structure Ahead (A T : ℕ) (E₀ : (B.D (q*A)).TB ι₀) (E : Pos q → (B.D (q*A)).TB ι) : Prop where
  slot (i r) (hr : 1 ≤ r) (hrq : r ≤ q) :
    B.neuler (B.thin (Nat.mul_le_mul_right A hrq) (E i)) ≤
    B.neuler (B.thin (Nat.mul_le_mul_right A hrq) E₀)
  graph {J : Type} [Fintype J] [DecidableEq J] (G : Warp J q) (sel : J → Pos q)
      (small : G.weight ≤ 2*q)
      (balance : ∑ j, G.scale j * (if sel j = 0 then 1 else -1) = 0) :
    B.nh (B.graphBundle G (fun _ => B.more T E₀)) 1 ≤
    B.nh (B.graphBundle G (fun j => B.more T (E (sel j)))) 1

end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
