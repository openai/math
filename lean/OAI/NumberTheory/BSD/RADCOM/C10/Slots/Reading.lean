module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open scoped RealInnerProductSpace

structure Reading (D : Type) (L : Type*) where
  Visible : L → Prop
  h : QCol D → Deg L ℝ

namespace Reading

variable {D : Type} {L : Type*} (R : Reading D L)

/-- Regular vertical cut. -/
structure OK (A : L) : Prop where
  visible : R.Visible A
  reg (x) : (R.h x).Reg A

/-- Vertical degree form on regular cuts. -/
def q (A : L) : HMat D :=
  Classical.epsilon fun Q => ∀ x, Q.quad x = (R.h x).deg A

def vertical : Deg L (HMat D) where
  Reg := R.OK
  deg := R.q

/-- Positive-test scalarization (`Y` will be nonnegative). -/
def v (Y : HMat D) : Deg L ℝ :=
  R.vertical.map (fun Q => ⟪Q, Y⟫)

def Quadratic : Prop :=
  ∀ ⦃A⦄, R.OK A → ∀ x, (R.q A).quad x = (R.h x).deg A

variable [Lattice L] [OrderBot L] [TopologicalSpace L]

structure Input (host : L) : Prop where
  visible_le {A} : R.Visible A → A ≤ host
  visible_host : R.Visible host
  visible_bot : R.Visible ⊥
  visible_sup {A B} : R.Visible A → R.Visible B → R.Visible (A ⊔ B)
  visible_inf {A B} : R.Visible A → R.Visible B → R.Visible (A ⊓ B)
  visible_closed : IsClosed {A | R.Visible A}
  full (x) : (R.h x).FullOn host
  deg_nonpos {x A} : (R.h x).Reg A → (R.h x).deg A ≤ 0
  deg_host (x) : (R.h x).deg host = 0
  reg_smul {A} {c : ℝ} : R.Visible A → 0 < c →
    ∀ x, ((R.h (c • x)).Reg A ↔ (R.h x).Reg A)
  deg_smul {x A} {c : ℝ} : R.Visible A → (R.h x).Reg A → 0 < c →
    (R.h (c • x)).deg A = c ^ 2 * (R.h x).deg A

structure Law (host : L) : Prop extends R.Input host where
  quadratic : R.Quadratic
  dense {A} : R.Visible A → A ∈ closure {B | R.OK B}

end Reading
end OAI.NumberTheory.BSD.RADCOM.C10
