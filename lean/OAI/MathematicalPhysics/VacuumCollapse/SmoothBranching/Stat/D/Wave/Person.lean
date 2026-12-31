module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart.Canonical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Rows

/-!
# Uniformity interfaces for waves

* Ordinary finite dependence in each chart row.
* Comparing to the massless recipes.
* Varying chart parameters and large frequency by negligible amounts.
* A uniform choice of linear solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option maxHeartbeats 20000

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Matrix EAlg Render Micro Ultra Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "X" => V 3
local notation "M" => Mat 10 10

@[expose] public section

class HingeAPI [Data] : Prop where
  local_frame {c : Chart} (hc : c.Works) (p : ℝ) {j : ℤ} {d d' : Core} {m m' : MassSym}
      (hd : ∀ x, j ∈ c.rowsAt x → d.row x = d'.row x)
      (hm : ∀ y ∈ c.zone 1, m y = m' y) :
    make c p d j m = make c p d' j m'
  mass [Freq] [Later] {c : Hy Chart} {p : Hy ℝ} {d : Hy Core} {m : Hy MassSym} :
    Ready c p d m → ∀ j : Hy ℤ,
      Generated c p p⁻¹ ((make c p d j m).F - (make c p d j 0).F) ∧
      Generated c p ((p ^ 2)⁻¹) ((make c p d j m).J - (make c p d j 0).J)
  fuzz {g : Freq} [f : Freq] [@Later f] [@Later g]
      {c c' : Hy Chart} {d : Hy Core} {q q' R R' : Hy ℝ} {w w' : Hy Tensor} :
    Ready c f.N d 0 → @Ready g c' g.N d 0 →
    Fine f.N q R w → @Fine g g.N q' R' w' →
    Tiny (g.N - f.N) → Tiny (c'.B - c.B) → Tiny (c'.D - c.D) → Tiny (c'.m - c.m) →
    w ≋ w' →
    ∀ (j : Hy ℤ) (t : Hy ℝ),
      (make c f.N d j 0).F w t ≋ (make c' g.N d j 0).F w' t ∧
      (make c f.N d j 0).J w t ≋ (make c' g.N d j 0).J w' t

open Cyl

abbrev Fixer := Core → Tensor →ₗ[ℝ] Tensor

structure Private (c : Chart) (S : Fixer) : Prop where
  nearby {d d' : Core} {f f' : Tensor} {x : T}
      (hf : ∀ j ∈ c.rowsAt x, ∀ y, j ∈ c.rowsAt y → dy (-j) y ∈ spotBand → f y = f' y)
      (hd : ∀ j ∈ c.rowsAt x, ∀ z, j ∈ c.rowsAt z → dy (-j) z ∈ spotBand → f z ≠ 0 →
        ∀ y, j ∈ c.rowsAt y → d.row y = d'.row y) :
    S d f x = S d' f' x
  scroll (d : Core) (k : ℤ) (f : Tensor) :
    S (scroll k d) (scroll k f) = scroll k (S d f)

class SolverExplicit : Prop where
  solve : ∃ R : ℝ → Chart → Fixer,
    (∀ [Freq] [Later] {c : Hy Chart} {K : Hy (Set Core)}, Chart.Valid c →
      (∀ d : Hy Core, Ev (d ∈ K) → Background d ∧ Chart.Pilot c d.g) →
        Solves K (R Freq.N c)) ∧
    ∀ (n : ℝ) (c : Chart), c.Works → Private c (R n c)

theorem Private.inward {c : Chart} {S : Fixer} (p : Private c S) (d : Core) {f : Tensor} {x : T}
    (h : ∀ j ∈ c.rowsAt x, ∀ y, j ∈ c.rowsAt y → dy (-j) y ∈ spotBand → f y = 0) :
    S d f x = 0 := by
  rw [p.nearby (f' := 0) h (fun _ _ _ _ _ _ _ _ => rfl), map_zero]
  rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
