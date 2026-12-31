module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Spacetime slabs

Conventions for measuring classical fields, also piecewise smooth ones, on ESU.
Used e.g. in the gauges of past evolution (`xlocal`) and the bootstrap (`ysetup`).

`Slab I` is time restricted to a set `I`; `iSlab I` additionally restricts
to the *closed* physical half.
`slabVol` and `iSlabVol` are the restricted volume measures.

`dNorm k μ f` is the sum of the L² norms through order `k` (frame derivatives).
Applications mostly involve compact slabs and fields smooth separately on each side,
so this can double as a piecewise Sobolev norm:
we are using classical derivatives, **not** distributional, and the wall
has volume zero. No assertion of finiteness nor a.e. measurability is implicit;
`dFits` is for stating that separately if needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section

noncomputable section
open MeasureTheory

def Slab (I : Set ℝ) : Set ESU := {p | p.1 ∈ I}

def iSlab (I : Set ℝ) := Slab I ∩ ESU.half

/-- Same, negative side. -/
def iSlabD (I : Set ℝ) := Slab I ∩ {p | ESU.z p ≤ 0}

def slabVol (I : Set ℝ) := volESU.restrict (Slab I)

def iSlabVol (I : Set ℝ) := volESU.restrict (iSlab I)

def frameWords : ℕ → Finset (List (Fin 4))
  | 0 => {[]}
  | k+1 => insert [] (Finset.univ.biUnion fun i => (frameWords k).image (i :: ·))

@[simp] lemma mem_frameWords {k} {w : List (Fin 4)} : w ∈ frameWords k ↔ w.length ≤ k := by
  induction k generalizing w with
  | zero => simp [frameWords]
  | succ k ih => cases w <;> simp [frameWords, ih]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def dNorm (k : ℕ) (μ : Measure ESU) (f : ESU → F) :=
  ∑ w ∈ frameWords k, lpNorm (Ederivs w f) 2 μ

def dFits (k : ℕ) (μ : Measure ESU) (f : ESU → F) :=
  ∀ w : List (Fin 4), w.length ≤ k → MemLp (Ederivs w f) 2 μ

variable {k : ℕ} {μ : Measure ESU} {f : ESU → F}

@[simp] lemma dNorm_nonneg : 0 ≤ dNorm k μ f := Finset.sum_nonneg fun _ _ => lpNorm_nonneg

lemma dNorm_bound {w : List (Fin 4)} (hw : w.length ≤ k) :
    lpNorm (Ederivs w f) 2 μ ≤ dNorm k μ f :=
  Finset.single_le_sum (f := fun w => lpNorm (Ederivs w f) 2 μ)
    (fun _ _ => lpNorm_nonneg) (mem_frameWords.mpr hw)

lemma dNorm_zero : dNorm 0 μ f = lpNorm f 2 μ := by simp [dNorm, frameWords]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
