module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Ash
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Past decay for beat data

Assemble the mixed coefficient, then pass from halo tests to ordinary
tests. This proves the solution-side quantity `Fades` required for a
receive dark field.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar Branching.Frame SmoothBranching.Ultra.Frame SmoothBranching.Frame Branching.Stab.Port.Bell SmoothBranching.Stab.Port.Bell Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat SmoothBranching.Generic SmoothBranching.Distr MeasureTheory
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open scoped ContDiff

variable {θ : Turf} {e : Env} {n : ℕ} {b : Scope e n}

open SmoothBranching.Stab.Port.Grid (axes)

attribute [local instance] sky_haar

lemma ash_weak {w : Hy (Sky → ℂ)} {z}
    (h : ∀ a : Hy (Sky → ℂ), HaloTest a z → Ashes (fun y => a y * w y)) :
    ∃ s ∈ 𝓝 z, ∀ a, Test a s → ‖∫ y, a y * w y‖ ≺ 1 := by
  obtain ⟨s,m,k,C,c,g⟩ := testBound_of_near (l := 𝓝 z)
    (L := fun a => ∫ y, a y * w y) .base univ_mem
    (.of_forall (fun _ c => by simp only [Pi.smul_apply,smul_mul_assoc,integral_smul]))
    (fun a i j => (h a ⟨i,j⟩).rapid.bound_inv 1)
  simp only [pow_one] at c
  exact ⟨s,m,fun _ t => ((t.btest.bound_of_testBound g).trans
    (Budget.bound_base.mp c)).trans_strict huge_inv⟩

namespace Ashes

variable {u v : Hy (Sky → ℂ)}

lemma add (h : Ashes u) (g : Ashes v) : Ashes (fun y => u y + v y) where
  integrable := (h.integrable.and g.integrable).mono fun e => e.1.add e.2
  rapid := Rapid.of_eq ((h.integrable.and g.integrable).mono fun e => integral_add e.1 e.2)
    (h.rapid.add g.rapid)

lemma mul (c : ℂ) (h : Ashes u) : Ashes (fun y => c • u y) where
  integrable := h.integrable.mono fun e => e.smul c
  rapid := Rapid.of_eq (.of_forall (integral_smul ..))
    (h.rapid.clm (ContinuousLinearMap.mul ℝ ℂ c))

lemma sub (h : Ashes u) (g : Ashes v) : Ashes (fun y => u y - v y) := by
  simpa [sub_eq_add_neg] using h.add (g.mul (-1))

lemma beat {w : Hy (Sky → Grid ℂ)} (h : ∀ i j, Ashes (fun y => Grid.coef axes i j (w y))) :
    Ashes (fun y => Grid.beat (w y)) :=
  ((h _ _).sub (h _ _)).add (((h _ _).add (h _ _)).mul _)

end Ashes

lemma beat_mul [UIdx] (w : Grid ℝ) (q : ℂ) :
    q * Grid.beat (fun i j => (w i j : ℂ)) = Grid.beat (fun i j => w i j • q) := by
  have c (i j) : Grid.coef axes i j (fun k l => w k l • q) =
      q * Grid.coef axes i j (fun k l => (w k l : ℂ)) := by
    simp_rw [Complex.real_smul, mul_comm _ q]
    exact coef_map _ (ContinuousLinearMap.mul ℝ ℂ q) (Grid.cube i j (fun k l => (w k l : ℂ)))
  simp only [Grid.beat,c,smul_eq_mul]
  ring

structure Filament (v : V n) (w : Hy (Grid (V n))) : Prop where
  base : Ev (Grid.base w = v)
  reg (i j) : SmoothBranching.Generic.Regular axes (Grid.cube i j w)

def shades [Tracks] (side : Side) (σ : Grid (Scope e n)) (w : Grid (V n)) : Grid Shade :=
  fun i j => (σ i j).shade side (w i j)

variable [SiteCore] [Tracks] [Cusp.Engine] [Stage]
variable [LawAPI] [StateAPI] [Green.Cold] [Green.Dichotomy] [TransportAPI]
    [InstantAPI] [Cusp.LocatorAPI] [Sky.ReadAPI] [Frame.ZoomAPI]

namespace Weave

variable {σ : Hy (Grid (Scope e n))} (h : Weave b σ)
include h
variable {v : V n} {w : Hy (Grid (V n))} (f : Filament v w)
include f

lemma regular_y {z} (hz : z ∈ b.recv) (i j) {y : Hy Sky} (ny : Near (𝓝 z) y) :
    SmoothBranching.Generic.Regular axes ((Grid.cube i j σ).yRecv (Grid.cube i j w) y) := by
  obtain ⟨_,_,s⟩ := h.strip i j (f.reg i j) f.base (z.t+1)
  exact s.reg hz (by simp) y ny

theorem fades {z} (hz : z ∈ b.recv) {r} (neg : r < 0)
    (quiet : b.Seal (siteGrid (shows σ)) z r) {ψ} (sweep : b.Sweeps ψ z r) :
    Fades b.g (shades .receive σ w) z r ψ := by
  let Y : Hy (Sky → Grid ℝ) := fun y i j => (σ i j).yRecv (w i j) (flow b.g r y)
  let W : Hy (Sky → ℂ) := fun y => osc (K * ψ y.1) * Grid.beat (fun i j => (Y y i j : ℂ))
  have weak : ∀ a : Hy (Sky → ℂ), HaloTest a z → Ashes (fun y => a y * W y) := by
    intro a t
    simp_rw [W,← mul_assoc,beat_mul]
    refine .beat (fun i j => ?_)
    obtain ⟨_,_,s⟩ := h.strip i j (f.reg i j) f.base (z.t+1)
    exact (s.ash hz (by simp) neg quiet sweep t :)
  obtain ⟨s,m,test⟩ := ash_weak weak
  refine ⟨s,m,fun a t => ?_⟩
  change ‖pair W (fun y => ContinuousLinearMap.mul ℝ ℂ (a y))‖ ≺ 1
  simp only [pair_const]
  exact test _ t

end Weave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
