module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Observed lengths

Raw modules may be too large; we observe them at every depth and measure
only what the readings detect. Here we keep only the kernels of readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Filter
open scoped ENNReal NNReal Topology

structure Gaze (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] where
  ker : ℝ≥0 → Submodule E.R X
  anti : Antitone ker

namespace Gaze

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  (g : Gaze E X)

/-- Observed length at one depth. -/
def cost (d : ℝ≥0) : ℝ≥0∞ := E.h Set.univ (g.ker d : Set X)

theorem cost_mono : Monotone g.cost := by
  intro d e h
  exact E.h_mono Set.Subset.rfl (g.anti h)

/-- Total observed length. -/
def mass : ℝ≥0∞ := ⨆ d, g.cost d

theorem cost_le (d) : g.cost d ≤ g.mass :=
  le_iSup _ d

theorem tendsto : Tendsto g.cost atTop (𝓝 g.mass) :=
  tendsto_atTop_iSup g.cost_mono

theorem mass_le : g.mass ≤ E.length X :=
  iSup_le fun d ↦ E.h_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr (g.ker d).zero_mem)

variable {L : Type} [AddCommGroup L] [Module E.R L]
  {Y : Type} [AddCommGroup Y] [Module E.R Y]

theorem cost_eq_length_range {d} {f : X →ₗ[E.R] Y} (h : g.ker d = f.ker) :
    g.cost d = E.length f.range := by
  rw [cost, h]
  exact (E.length_range f).symm

def pull (f : L →ₗ[E.R] X) : Gaze E L where
  ker d := (g.ker d).comap f
  anti _ _ h := Submodule.comap_mono (g.anti h)

theorem pull_mem (f : L →ₗ[E.R] X) {d} {x : L} :
    x ∈ (g.pull f).ker d ↔ f x ∈ g.ker d := Iff.rfl

theorem pull_cost_eq_length_range {d} {r : X →ₗ[E.R] Y} (h : g.ker d = r.ker)
    (f : L →ₗ[E.R] X) :
    (g.pull f).cost d = E.length (r ∘ₗ f).range :=
  cost_eq_length_range _ (by rw [LinearMap.ker_comp, ← h]; rfl)

theorem pull_cost_le (f : L →ₗ[E.R] X) (d) :
    (g.pull f).cost d ≤ g.cost d := by
  rw [g.pull_cost_eq_length_range (Submodule.ker_mkQ (g.ker d)).symm f,
    g.cost_eq_length_range (Submodule.ker_mkQ (g.ker d)).symm]
  exact E.length_mono (LinearMap.range_comp_le_range ..)

theorem pull_mass_le (f : L →ₗ[E.R] X) : (g.pull f).mass ≤ g.mass :=
  iSup_mono (g.pull_cost_le f)

/-- A marker source fully seen, despite possibly invisible raw tails. -/
def Wire (f : L →ₗ[E.R] X) : Prop :=
  E.length L ≤ (g.pull f).mass

theorem Wire.le {g : Gaze E X} {f : L →ₗ[E.R] X} (h : g.Wire f) :
    E.length L ≤ g.mass :=
  le_trans h (g.pull_mass_le f)

theorem wire_of (f : L →ₗ[E.R] X)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ d, E.length L ≤ (g.pull f).cost d + ε) :
    g.Wire f := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨d, hd⟩ := h ε hε
  exact hd.trans (add_le_add (cost_le _ _) le_rfl)

/-! ### Finite products -/

variable {ι : Type} [Fintype ι] {Z : ι → Type}
  [∀ i, AddCommGroup (Z i)] [∀ i, Module E.R (Z i)] (p : ∀ i, Gaze E (Z i))

theorem cost_eq_sum {d} (f : (∀ i, Z i) →ₗ[E.R] X)
    (block : ∀ z, f z ∈ g.ker d ↔ ∀ i, z i ∈ (p i).ker d) :
    (g.pull f).cost d = ∑ i, (p i).cost d := by
  let K := fun i ↦ (p i).ker d
  let q : (∀ i, Z i) →ₗ[E.R] ∀ i, Z i ⧸ K i :=
    LinearMap.piMap fun i ↦ (K i).mkQ
  have ker : (g.pull f).ker d = q.ker := by
    ext z
    rw [pull_mem, block, LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i ↦ (Submodule.Quotient.mk_eq_zero _).symm
  have surj : Function.Surjective q := by
    intro y
    choose z hz using fun i ↦ (K i).mkQ_surjective (y i)
    exact ⟨z, funext hz⟩
  rw [cost_eq_length_range _ ker, LinearMap.range_eq_top.mpr surj,
    E.length_top, E.length_pi]
  exact Finset.sum_congr rfl fun _ _ ↦ E.length_quotient _

theorem mass_eq_sum (f : (∀ i, Z i) →ₗ[E.R] X)
    (block : ∀ d z, f z ∈ g.ker d ↔ ∀ i, z i ∈ (p i).ker d) :
    (g.pull f).mass = ∑ i, (p i).mass := by
  refine tendsto_nhds_unique (g.pull f).tendsto ?_
  simp_rw [show (g.pull f).cost = fun d ↦ ∑ i, (p i).cost d from
    funext fun d ↦ g.cost_eq_sum p f (block d)]
  exact tendsto_finsetSum _ fun i _ ↦ (p i).tendsto

end Gaze

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
