module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pilot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Tile

/-!
# Sample decomposition on a finite footprint

Given a finite list of pole budgets, choose a slightly stricter trial
allowance. Every sample under those budgets with that allowance admits a
decomposition literally supported on its budget's regular tiles (round
each endpoint of the covering box down; include both endpoints).
Slice sums are computed by scalar-linear one-dimensional projections.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

namespace Ruler
variable {α P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  (d : Ruler)

variable [Fintype α]

/-- Mesh footprint of a budget. -/
def foot (p : α → P) : Finset (α → ℤ) := by
  classical
  exact Fintype.piFinset (fun i => Finset.Icc (d.slot (-(cover (p i)).2))
    (d.slot (cover (p i)).1))

theorem mem_foot {p : α → P} {z : α → ℤ} :
    z ∈ d.foot p ↔ ∀ i, d.slot (-(cover (p i)).2) ≤ z i ∧ z i ≤ d.slot (cover (p i)).1 := by
  simp [foot]

end Ruler

/-- Trial padding at or below the advertised allowance. -/
structure Rate where
  step : Trial → ℝ
  pos (ε) : 0 < step ε
  le (ε) : step ε ≤ ε

namespace Ruler
variable {α P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  (d : Ruler)

/-- Rate does not pad the upper endpoint past the next tick. -/
def Good (ρ : Rate) (p : α → P) : Prop :=
  ∀ ε i, (cover (p i)).1 + ρ.step ε ≤ d.tick (d.slot (cover (p i)).1 + 1)

theorem exists_good [Finite α] {J : Type*} [Finite J] (p : J → α → P) :
    ∃ ρ, ∀ j, d.Good ρ (p j) := by
  have := Fintype.ofFinite (Option (J × α))
  let a (j : J) i := (cover (p j i)).1
  let cap (ε : Trial) : Option (J × α) → ℝ :=
    fun o => Option.elim o ε (fun z => d.tick (d.slot (a z.1 z.2) + 1) - a z.1 z.2)
  refine ⟨⟨fun ε => Finset.univ.inf' Finset.univ_nonempty (cap ε), ?_,
    fun ε => Finset.inf'_le (cap ε) (Finset.mem_univ none)⟩, ?_⟩
  · intro ε
    rw [Finset.lt_inf'_iff]
    rintro (_ | x) -
    · exact ε.property
    · exact sub_pos.mpr (d.lt_tick _)
  · intro j ε i
    exact le_sub_iff_add_le'.mp (Finset.inf'_le (cap ε) (Finset.mem_univ (some (j, i))))

end Ruler

namespace Rate
variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  (b : Board C α P V)
variable {b} [Module ℝ P] [Poles P] (ρ : Rate)

/-- Sample on adjusted rate. -/
def Within (p : α → P) (x : b.Sample) : Prop :=
  ∀ ε, x ε ∈ b.grid.wire (p + fun _ => strip (ρ.step ε))

theorem Within.trial [IsOrderedAddMonoid P] {ρ : Rate} {p} {x : b.Sample}
    (hx : ρ.Within p x) : Board.Within p x :=
  fun ε => b.grid.wire_mono (add_le_add le_rfl fun _ => strip_mono (ρ.le ε)) (hx ε)

end Rate

namespace Grid.Rect

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  (b : Board C α P V)
variable {b} [Module ℝ P] [Poles P] [Measured C] [Fintype α]
  (R : b.grid.Rect) (d : Ruler)

section
variable [Scalar C]

/-- Compute one slice linearly on samples. -/
def scan (i : α) (k : ℤ) : b.Sample →ₗ[K0] b.Sample where
  toFun x ε := R.bar d i k (x ε)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c x := by
    funext ε
    change _ = c • R.bar d i k (x ε)
    rw [Pi.smul_apply, ← Actor.algebraMap_apply, ← Actor.algebraMap_apply]
    exact R.cell_actor (b.grid.algebraMap_shifts c) rfl _ _ _

theorem scan_apply (i k x ε) : R.scan d i k x ε = R.bar d i k (x ε) := rfl
end

variable [IsOrderedAddMonoid P]

private theorem tile_foot {ρ : Rate} {p} (hg : d.Good ρ p)
    {x : b.Sample} (hx : ρ.Within p x)
    {ε z} (hn : R.tile d z (x ε) ≠ 0) :
    z ∈ d.foot p := by
  rw [Ruler.mem_foot]
  intro i
  obtain ⟨h, k⟩ := R.tile_support d (hx ε) hn i
  rw [Pi.add_apply, strip_eq, cover_add_box] at h k
  simp only [Prod.snd_add, add_zero] at k
  constructor
  · have := d.slot_lt.mpr k
    omega
  · have := d.tick_mono.reflect_lt (h.trans_le (hg ε i))
    omega

theorem decompose [Scalar C] {ρ : Rate} {p} (hg : d.Good ρ p)
    {x : b.Sample} (hx : ρ.Within p x) :
    ∃ y : d.foot p → b.Sample,
      (∀ z ε, y z ε ∈ b.grid.wire (d.cube z.val)) ∧
      (∑ z, y z) = x ∧
      ∀ i k, (∑ z, if z.val i = k then y z else 0) = R.scan d i k x := by
  let y (z : d.foot p) : b.Sample := fun ε => R.tile d z (x ε)
  have hy z ε : y z ε ∈ b.grid.wire (d.cube z.val) := R.tile_wire _ _ _
  have he : (∑ z, y z) = x := by
    funext ε
    rw [Finset.sum_apply]
    exact (Finset.sum_attach (d.foot p) (fun z => R.tile d z (x ε))).trans
      (R.sum_tile d fun z => R.tile_foot d hg hx)
  refine ⟨y, hy, he, fun i k => ?_⟩
  rw [← he, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  funext ε
  rw [scan_apply, R.bar_cube d (hy z ε)]
  split <;> rfl

end Grid.Rect
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
