module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Charge
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Sheet PermCharge
open scoped BigOperators

/-- Flag on the total object of a stack labelled by permutations. The
definitions do not require positivity assumptions (so also work on
rank-zero grades). -/
structure PermObj (C : Sheet) [C.Length] [C.Complete] (ι : Type*) (I : Type*) [Finite ι] where
  X : C.Stack ι
  π : ι → Equiv.Perm I
  F : X.total.Flag

namespace PermObj

variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*} {I : Type*} [Finite ι]
variable (P : PermObj C ι I)

/-- Event projector. -/
def event (i j : I) : C.Arr :=
  P.X.diagInd {s | P.π s i = j}

/-- Shift bound on all event projectors. -/
def Shift (L : ℝ) : Prop :=
  ∀ i j t, (P.event i j).map (P.F.atCut t) ≤ P.F.atCut (t - L)

variable [Fintype I] [DecidableEq I]

/-- Unnormalized mean square parity displacement. -/
def dispersion : ℝ :=
  𝔼 z : Signs I, (P.X.dispSign P.F fun s => parity (P.π s) z) ^ 2

/-- Unnormalized width at pooled signs. -/
def pooledWidth (n : ℕ) : ℝ :=
  𝔼 z : Fin n → Signs I, P.X.width P.F fun s => pooled (P.π s) z

/-- Energy input conditions. -/
structure GoodWidth (K γ : ℝ) (n : ℕ) : Prop where
  pos : 0 < P.X.total.rk
  simple : OAI.NumberTheory.ShaFiniteness.Simple P.F
  bound : InCap (-(K * Real.sqrt n)) (K * Real.sqrt n) P.F
  dispersion_le : P.dispersion ≤ K ^ 2 * P.X.total.rk
  width_ge : γ * n * P.X.total.rk ≤ P.pooledWidth n

/-- Adds Shift bound, needed before recording. -/
structure GoodSep (K γ : ℝ) (n : ℕ) : Prop extends P.GoodWidth K γ n where
  shift : P.Shift (K * Real.sqrt n / Real.sqrt (Fintype.card I))

end PermObj

/-- Separation output for all sufficiently large n. -/
def HasPerm (C : Sheet) [C.Length] [C.Complete] : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
    ∃ (R : ℕ) (_ : 2 ≤ R) (ι : Type) (_ : Fintype ι) (P : PermObj C ι (Fin R)),
      P.GoodSep K γ n ∧ ∀ s, 0 < (P.X.part s).rk

end OAI.NumberTheory.BSD.RADCOM
