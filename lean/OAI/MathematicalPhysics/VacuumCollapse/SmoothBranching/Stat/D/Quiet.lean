module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs

/-!
# The oscillatory field: components (V.D4)

Here is the decomposition of the waves `X` into pieces, labeled stochastic
fields at certain scales. Only the degrees indicated are used in the Wick
expansion of each field. The decomposition is produced for varying macro
record and inputs (`Master`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Render

/-! ## Frequency ranges -/

/-- Dyadic indices for second-order waves. -/
def active (N : ℝ) : Finset ℕ :=
  (blocks N).filter fun i =>
    N ^ (0.46 : ℝ) ≤ dyFreq i ∧ dyFreq i ≤ N ^ (1 + gap)

def lower (N : ℝ) : Finset ℕ :=
  (active N).filter (dyFreq · ≤ knee N)

def upper (N : ℝ) : Finset ℕ :=
  (active N).filter (knee N < dyFreq ·)

/-- Effective frequency of second-order wave at this dyad (up to subpower). -/
def width (N : ℝ) (i : ℕ) : ℝ := min (dyFreq i) N

theorem mem_active {N : ℝ} {i : ℕ} : i ∈ active N ↔
    i ∈ blocks N ∧ N ^ (0.46 : ℝ) ≤ dyFreq i ∧ dyFreq i ≤ N ^ (1 + gap) :=
  Finset.mem_filter

theorem mem_lower {N : ℝ} {i : ℕ} :
    i ∈ lower N ↔ i ∈ active N ∧ dyFreq i ≤ knee N :=
  Finset.mem_filter

theorem mem_upper {N : ℝ} {i : ℕ} :
    i ∈ upper N ↔ i ∈ active N ∧ knee N < dyFreq i :=
  Finset.mem_filter

theorem lower_subset (N : ℝ) : lower N ⊆ active N := Finset.filter_subset ..

theorem upper_subset (N : ℝ) : upper N ⊆ active N := Finset.filter_subset ..

theorem sum_lower_add_sum_upper {E : Type*} [AddCommMonoid E] (N : ℝ) (f : ℕ → E) :
    (∑ i ∈ lower N, f i) + ∑ i ∈ upper N, f i = ∑ i ∈ active N, f i := by
  simpa only [lower, upper, not_le] using
    Finset.sum_filter_add_sum_filter_not (active N) (dyFreq · ≤ knee N) f

/-! ## Fields -/

/-- The labeled Wick coefficients, before inserting the Gaussian variables (`K` noise
index set). `A`: launch; `Z`: second-order centered correction; `H`: insertion response;
`V`: cubic correction; `W`: post-insertion correction. For H3 the first slot is special,
the singleton.

Z, V have a dyadic index (only accessed on `active`). -/
structure Pieces (K : Type) where
  A : K → Tensor
  Z : ℕ → K × K → Tensor
  H1 : K → Tensor
  H3 : K × K × K → Tensor
  V1 : ℕ → K → Tensor
  V3 : ℕ → K × K × K → Tensor
  W1 : K → Tensor
  W3 : K × K × K → Tensor
  W5 : K × K × K × K × K → Tensor

namespace Pieces

variable {K : Type} [Fintype K] (p : Pieces K) (N : ℝ) (g : K → ℝ)

def readA : Tensor := wick1 g p.A

def readZ (i : ℕ) : Tensor := wick2 g (p.Z i)

def lowZ : Tensor := ∑ i ∈ lower N, p.readZ g i

def readH : Tensor := wick1 g p.H1 + wick3 g p.H3

def readV (i : ℕ) : Tensor := wick1 g (p.V1 i) + wick3 g (p.V3 i)

def readW : Tensor := wick1 g p.W1 + wick3 g p.W3 + wick5 g p.W5

def singleton (s : K) : Tensor := wick2 g (fun k => p.H3 (s, k))

/-- Complete oscillatory metric, before any terminal frequency clip. -/
def X : Tensor :=
  p.readA g + (p.readH g + p.readW g) +
    ∑ i ∈ active N, (p.readZ g i + p.readV g i)

end Pieces

abbrev Master (K : Type) := Core → Parts → Pieces K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D
