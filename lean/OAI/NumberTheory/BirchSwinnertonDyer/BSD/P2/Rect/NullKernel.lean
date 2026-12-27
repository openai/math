module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Seam kernels and the K condition for null seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open SharedCat Arc
variable {C : Type*} [Category* C]
variable {I : Type*}

attribute [local instance 2000] Preorder.smallCategory

variable [Abelian C] [SubobjectComplete C] (V : Net (I → Pole) C)

def seamKernel (B : I → Pole) (s : SeamTuple I Seam) : Subobject (V.obj B) :=
  ⨅ i, ⨅ j, pairKernel V B i j (s i j)

variable {V} {B : I → Pole} {s t : SeamTuple I Seam}

theorem le_seamKernel {U : Subobject (V.obj B)} :
    U ≤ seamKernel V B s ↔ ∀ i j, i ≠ j → U ≤ pairKernel V B i j (s i j) := by
  simp only [seamKernel, le_iInf_iff]
  refine ⟨fun h i j _ => h i j, fun h i j => ?_⟩
  by_cases e : i = j
  · simp [e]
  · exact h i j e

theorem seamKernel_le (i j : I) :
    seamKernel V B s ≤ pairKernel V B i j (s i j) :=
  by
    by_cases e : i = j
    · simp [e]
    · exact le_seamKernel.mp le_rfl i j e

theorem seamKernel_anti (h : s ≤ t) :
    seamKernel V B t ≤ seamKernel V B s :=
  le_seamKernel.mpr fun i j _ => (seamKernel_le i j).trans (pairKernel_anti (h i j))

variable (V B)

@[simp] theorem seamKernel_zero : seamKernel V B 0 = ⊤ :=
  top_unique (le_seamKernel.mpr fun _ _ _ => by simp)

@[simp] theorem seamKernel_pair {i j : I} (h : i ≠ j) (p : Seam) :
    seamKernel V B (SeamTuple.pair i j p) = pairKernel V B i j p := by
  classical
  apply le_antisymm
  · simpa [h] using seamKernel_le (V := V) (B := B) (s := SeamTuple.pair i j p) i j
  · refine le_seamKernel.mpr fun a b hab => ?_
    rw [SeamTuple.pair_apply, _root_.ite_eq_right hab]
    split
    · next e => simp [e.1,e.2]
    · split
      · next e => simp [e.1,e.2,pairKernel_transpose]
      · simp

variable {V} {V' : Net (I → Pole) C}

/-- Image of a seam increase consists exactly of the intersection of tests
through the difference tuple. -/
def ImageLaw (f : V ⟶ V') (s : SeamTuple I Seam) : Prop :=
  ∀ B, imageSubobject (f.app B) = seamKernel V' B s

/-- Increase a kernel condition on a pair, as needed in passing to guard
incidence. -/
def Raises (f : V ⟶ V') (s : SeamTuple I Seam) : Prop :=
  ∀ B {i j}, i ≠ j → ∀ {p : Profile}, 0 ≤ p →
    (pairKernel V B i j p).push (f.app B) ≤ pairKernel V' B i j (p + (s i j : Profile))


variable [Length C]

def PairK (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C) (i j : I) : Prop :=
  ∀ (B : I → Pole) (p : Seam), 0 ≤ p → p ∈ nulls Seam →
    c * vol (o - (SeamTuple.pair i j p).offset) B ≤ size (pairKernel V B i j p)

/-- The single-pair kernel lower bound on every pair. -/
def KLaw (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C) : Prop :=
  ∀ {i j}, i ≠ j → PairK o c V i j

/-- Full kernel length on effective null tuples. -/
def KernelLaw (o : I → ℝ) (c : ℝ) (V : Net (I → Pole) C) : Prop :=
  ∀ (B : I → Pole) (s : SeamTuple I Seam), 0 ≤ s → s.Null →
    size (seamKernel V B s) = c * vol (o - s.offset) B

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
