module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Square

/-!
# Guarded Mayer–Vietoris squares

For a commutative square with epic horizontal arrows, the square
is a pullback iff the induced arrow between horizontal kernels is
an isomorphism. Thus its defects are measured by the kernel and
cokernel of this induced arrow.

A morphism of squares is said to give a **guard** if it kills both
defects. Think of comparing a square (at current bandwidth, pole,
or depth cutoff) with a later square (having paid for a guard).

By convention horizontal kernels, so for BinaryCut take
parent→left, right→meet horizontally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {s t r : Square C}

namespace Guard

/-- Map on horizontal kernels. -/
def k (s : Square C) : kernel s.f₁₂ ⟶ kernel s.f₃₄ :=
  kernel.map _ _ _ _ s.fac

def top (f : s ⟶ t) : kernel s.f₁₂ ⟶ kernel t.f₁₂ :=
  kernel.map _ _ _ _ f.comm₁₂

def bot (f : s ⟶ t) : kernel s.f₃₄ ⟶ kernel t.f₃₄ :=
  kernel.map _ _ _ _ f.comm₃₄

def kFunctor : Square C ⥤ Arrow C :=
  Square.toArrowArrowFunctor' ⋙ (ker C).mapArrow

@[reassoc]
lemma comm (f : s ⟶ t) : k s ≫ bot f = top f ≫ k t :=
  (kFunctor.map f).w.symm

def defectK : Square C ⥤ C :=
  kFunctor ⋙ ker C

def defectC : Square C ⥤ C :=
  kFunctor ⋙ coker C

end Guard

open Guard

/-- Guard condition (killing the two defects). -/
structure Guard (f : s ⟶ t) : Prop where
  left : kernel.ι (k s) ≫ top f = 0
  right : bot f ≫ cokernel.π (k t) = 0

namespace Guard

lemma iff_kernel_map (f : s ⟶ t) :
    Guard f ↔ kernel.map _ _ _ _ (comm f) = 0 ∧ cokernel.map _ _ _ _ (comm f) = 0 := by
  rw [← cancel_mono (kernel.ι (k t)), ← cancel_epi (cokernel.π (k s)),
    zero_comp, comp_zero, kernel.lift_ι, cokernel.π_desc]
  exact ⟨fun h => ⟨h.left, h.right⟩, fun h => ⟨h.1, h.2⟩⟩

lemma iff_defects (f : s ⟶ t) :
    Guard f ↔ defectK.map f = 0 ∧ defectC.map f = 0 :=
  iff_kernel_map f

lemma pre {f : t ⟶ r} (h : Guard f) (g : s ⟶ t) : Guard (g ≫ f) := by
  rw [iff_defects] at *
  simp [h]

lemma post {f : s ⟶ t} (h : Guard f) (g : t ⟶ r) : Guard (f ≫ g) := by
  rw [iff_defects] at *
  simp [h]

/-- Criterion via an interleaving arrow. -/
lemma of_factor {f : s ⟶ t} (d : kernel s.f₃₄ ⟶ kernel t.f₁₂)
    (l : k s ≫ d = top f) (r : d ≫ k t = bot f) : Guard f where
  left := by rw [← l, kernel.condition_assoc, zero_comp]
  right := by rw [← r, Category.assoc, cokernel.condition, comp_zero]

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
