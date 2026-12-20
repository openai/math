module

public import OAI.NumberTheory.BSD.C04.RLim.Basic
public import OAI.NumberTheory.BSD.C05.Flags.More

/-!
# Flag limit predicates

Core definitions only. `FLim` is convergence tested at finite levels.
It imposes no moment condition (other than that the limit itself, a flag,
has finite second moment). `FLim2` adds convergence of scaled second moments.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]

/-- At each threshold, the cut-limit lies between strict and weak cuts.
(Either inequality for all thresholds would not suffice.) -/
structure FLim (r : RLim U k L K) (x : ∀ i, F (L i)) (y : F K) : Prop where
  scut_le (t : ℝ) : scut y t ≤ r.lim (fun i => cut (x i) t)
  le_cut (t : ℝ) : r.lim (fun i => cut (x i) t) ≤ cut y t

/-- Strong convergence: additionally the second moment converges. -/
structure FLim2 (r : RLim U k L K) (x : ∀ i, F (L i)) (y : F K) : Prop extends
    FLim r x y where
  tendsto_size_sq : Tendsto (fun i => k i * size (x i) ^ 2) U (𝓝 (size y ^ 2))

/-- Flag limit if it exists, zero otherwise. -/
def flim (r : RLim U k L K) (x : ∀ i, F (L i)) : F K := by
  classical
  exact if h : ∃ y, r.FLim x y then h.choose else 0

/-- Uniformly bounded flags along the ultrafilter. -/
def FCapped (U : Ultrafilter ι) (x : ∀ i, F (L i)) : Prop :=
  ∃ a b, ∀ᶠ i in (U : Filter ι), InCap a b (x i)

/-- Bounded scaled second moment. -/
def FBdd2 (U : Ultrafilter ι) (k : ι → ℝ) (x : ∀ i, F (L i)) : Prop :=
  IsBoundedUnder (· ≤ ·) U (fun i => k i * size (x i) ^ 2)

end OAI.NumberTheory.BSD.RLim
