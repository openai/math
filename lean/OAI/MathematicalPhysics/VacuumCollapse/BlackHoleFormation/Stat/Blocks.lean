module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Machine.Tile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# From block counts to the interval spectrum: interface

Two-sided pressure tests for cylinder sizes in cost-average bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology

namespace Machine
open scoped StableAttractors.Price

variable (M : Machine)

/-- Cluster set of readout averages. -/
def cluster (a : M.state) (x : ℝ) :=
  Law.acc (fun n => M.read a n x / n)

lemma bounded_avg (a : M.state) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ C, ∀ᶠ n in atTop, |M.read a n x / n| ≤ C := by
  refine ⟨|M.read a 0 x| + M.C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := M.read_steps a 0 n hx
  rw [zero_add] at this
  price only [this, hn]

def goodTiles (a : M.state) (n : ℕ) (c ε : ℝ) :=
  (M.tiles a n).filter (fun w => |M.gain a w / n - c| < ε)

structure Blocks (P : Law.Profile) : Prop where
  within (a x) : x ∈ Icc 0 1 → P.allowed (M.cluster a x)
  upper : ∀ c ∈ P.band, ∀ s : ℝ, P.curve c < s → ∃ ε > 0, ∃ δ > 0,
    ∀ᶠ n in atTop, ∀ a,
      ∑ w ∈ M.goodTiles a n c ε, w.width ^ s ≤ Real.exp (-δ * n)
  lower : ∀ c ∈ P.band, ∀ s : ℝ, s < P.curve c → ∀ ε > 0, ∀ A : ℝ,
    ∀ᶠ n in atTop, ∀ a,
      A ≤ ∑ w ∈ M.goodTiles a n c ε, w.width ^ s

end Machine

/-! ### Coordinate patches -/
variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

structure Patch (U : Set X) (f : X → Y) : Prop where
  op : IsOpen U
  lip : ∃ K, LipschitzOnWith K f U
  anti : ∃ K : NNReal, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ (K : ℝ) * dist (f x) (f y)
  here : ∀ x ∈ U, map f (𝓝 x) = 𝓝 (f x)

namespace Patch

variable {U : Set X} {V : Set Y} {f : X → Y} {g : Y → Z}

lemma inj (p : Patch U f) : InjOn f U := by
  obtain ⟨_, h⟩ := p.anti
  intro x hx y hy e
  have d := h _ hx _ hy
  rw [e, dist_self, mul_zero] at d
  exact dist_eq_zero.mp (le_antisymm d dist_nonneg)

lemma comp (q : Patch V g) (p : Patch U f) : Patch (U ∩ f ⁻¹' V) (g ∘ f) := by
  obtain ⟨_, lf⟩ := p.lip
  obtain ⟨_, lg⟩ := q.lip
  obtain ⟨A, af⟩ := p.anti
  obtain ⟨B, ag⟩ := q.anti
  refine ⟨lf.continuousOn.isOpen_inter_preimage p.op q.op,
    ⟨_, lg.comp (lf.mono inter_subset_left) (fun _ h => h.2)⟩, ⟨A * B, ?_⟩, ?_⟩
  · intro x hx y hy
    rw [NNReal.coe_mul, mul_assoc]
    exact (af x hx.1 y hy.1).trans
      (mul_le_mul_of_nonneg_left (ag _ hx.2 _ hy.2) A.2)
  intro x hx
  rw [← map_map, p.here x hx.1, q.here _ hx.2]
  rfl

/-- Shrink so the neighborhood mapping condition holds throughout. -/
lemma shrink {x : X} {C : ℝ} (hU : U ∈ 𝓝 x) (hC : 0 < C)
    (bi : ∀ y ∈ U, ∀ z ∈ U,
      dist (f y) (f z) ≤ C * dist y z ∧ dist y z ≤ C * dist (f y) (f z))
    (here : map f (𝓝 x) = 𝓝 (f x)) :
    ∃ W ⊆ U, x ∈ W ∧ Patch W f := by
  let K : NNReal := ⟨C, hC.le⟩
  have lip : LipschitzOnWith K f U :=
    .of_dist_le_mul fun y hy z hz => (bi y hy z hz).1
  have im : f '' U ∈ 𝓝 (f x) := by rw [← here]; exact image_mem_map hU
  let W := interior U ∩ f ⁻¹' interior (f '' U)
  have sub : W ⊆ U := fun _ hy => interior_subset hy.1
  have op : IsOpen W := (lip.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior isOpen_interior
  refine ⟨W, sub, ⟨mem_interior_iff_mem_nhds.mpr hU, mem_interior_iff_mem_nhds.mpr im⟩,
    op, ⟨_, lip.mono sub⟩, ⟨K, fun y hy z hz => (bi _ (sub hy) _ (sub hz)).2⟩, ?_⟩
  intro y hy
  apply le_antisymm ((lip.mono sub).continuousOn.continuousAt (op.mem_nhds hy))
  intro s hs
  obtain ⟨ε, hε, incl⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hs)
  apply mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp hy.2)
    (Metric.ball_mem_nhds (f y) (div_pos hε hC)))
  rintro _ ⟨⟨z, hz, rfl⟩, h⟩
  exact incl ((bi z hz y (sub hy)).2.trans_lt ((lt_div_iff₀' hC).mp h))

end Patch

local notation "Base" => Fin 2 → ℝ

/-- Block tests imply the spectrum. We allow reading cluster sets
in a plane of parameters via coordinate patches. -/
def BlockFormula : Prop :=
  ∀ (M : Machine) (P : Law.Profile) (center : ℝ), P.Good center → M.Blocks P →
    ∀ (D : Set Base) (K : Base → Set ℝ), IsOpen D →
      (∀ x ∈ D, ∃ (a : M.state) (U : Set Base) (ξ : Base → ℝ × ℝ),
        x ∈ U ∧ Patch U ξ ∧
        ContDiffAt ℝ 1 (fun z => (ξ z).2) x ∧
        ∀ y ∈ U, (ξ y).1 ∈ Ioo 0 1 ∧ K y = M.cluster a (ξ y).1) →
      P.Spectrum D K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat
