module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Measure
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TestDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass

/-!
# Pair kernels

The kernel in a rectangle box, for a profile on a single pair of axes.
Also the propagation inclusion in a test (pair, eventual form).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open SharedCat Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

variable [Abelian C] (V : Net (I → Pole) C)

def test (B : I → Pole) (i j : I) (x y : Tick) : Subobject (V.obj B) :=
  cut V B i x.nonneg ⊔ cut V B j y.nonneg

variable [SubobjectComplete C]

/-- Rectangle kernel (intersection of strict test kernels). -/
def pairKernel (B : I → Pole) (i j : I) (p : Profile) : Subobject (V.obj B) :=
  ⨅ x, ⨅ y, ⨅ (_ : p.Qual x y), test V B i j x y

variable {V} {B : I → Pole} {i j : I} {p q : Profile} {x y : Tick}

theorem le_pairKernel {U : Subobject (V.obj B)} :
    U ≤ pairKernel V B i j p ↔ ∀ x y, p.Qual x y → U ≤ test V B i j x y := by
  simp only [pairKernel, le_iInf_iff]

theorem pairKernel_le_test (h : p.Qual x y) :
    pairKernel V B i j p ≤ test V B i j x y :=
  le_pairKernel.mp le_rfl x y h

theorem pairKernel_anti (h : p ≤ q) :
    pairKernel V B i j q ≤ pairKernel V B i j p :=
  le_pairKernel.mpr fun _ _ u => pairKernel_le_test (u.mono h)

variable (V B i j)

@[simp] theorem pairKernel_zero : pairKernel V B i j 0 = ⊤ :=
  top_unique (le_pairKernel.mpr fun _ _ u => False.elim (Profile.not_qual_zero u))

theorem pairKernel_transpose :
    pairKernel V B i j p.transpose = pairKernel V B j i p := by
  apply le_antisymm <;> apply le_pairKernel.mpr <;> intro x y h <;> rw [test, sup_comm]
  · exact pairKernel_le_test h.transpose
  · exact pairKernel_le_test (p.qual_transpose.mp h)

/-- For propagating two conditions on a pair: edge, or unary on the first axis. -/
inductive Challenge where
  | edge (p : Profile)
  | unary (a : Pole) (ha : 0 ≤ a)

def challengeKernel : Challenge → Subobject (V.obj B)
  | .edge p => pairKernel V B i j p
  | .unary _ ha => cut V B i ha

/-- The propagation assertion at high widths. The guard is on the second axis. -/
def Propagates (o : I → ℝ) (V : Net (I → Pole) C) (i j : I) (p q : Challenge)
    {g : Pole} (hg : 0 ≤ g) (θ : ℝ) : Prop :=
  ∀ B, θ ≤ mass (B i) + o i → θ ≤ mass (B j) + o j →
    cut V B j hg ≤ challengeKernel V B i j p ⊔ challengeKernel V B i j q

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
