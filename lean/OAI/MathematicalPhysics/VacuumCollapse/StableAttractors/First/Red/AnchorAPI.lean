module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.Anchorage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolvePace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port

/-!
# Anchored divergence inverse

Basic properties of `Anchor.B` at docked anchors, and Sobolev gain
uniformly at moored anchors.
More specialized estimates (including pseudodifferential symbol)
in `BankAPI`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

open Bridge -- internal

/-- Exact dilation covariance. -/
theorem Anchor.B_scale (a : Anchor) (f : Vec) {t : ℝ} (ht : 0 < t) :
    Anchor.B {a with g := Gear.scale t a.g} (Gear.scale t f) =
      Gear.scale t (a.B f) := /-impl-/ by
  simp only [B_op]
  exact funext (fun y => spread_zoom a east f y ht)

namespace Dock

variable {n k : ℕ} {a : Anchor} {K : ℝ}

theorem B_spec (ha : Dock n k a K) {s : ℝ} (hs : 6 ≤ s) (hs' : s ≤ n+20)
    {f : Vec} (hf : Gear.Has k s f) :
    Gear.Has k (s+1) (a.B f) ∧ (a.B f).Symm ∧ D a.g (a.B f) = f := /-impl-/ by
  rw [B_op]
  obtain ⟨_, h⟩ := spread_lift ha east_ok (abs_le.mpr ⟨by linarith, hs'⟩)
  have hg := (bridge_has hf).cOn (n := 2) (by push_cast; linarith)
  have he := spread_solves (exposed ha) east_ok hg hf.1
  exact ⟨h.has (hf.lower hs) hf, he.2, he.1⟩

theorem B_supported (ha : Dock n k a K) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ a.e)
    {f : Vec} (hf : Function.support f ⊆ cone e) :
    Function.support (a.B f) ⊆ cone e := /-impl-/ by
  rw [B_op]
  intro y hy
  obtain ⟨x, hx, hr⟩ := spread_reach (exposed ha) east_ok hy
  exact hr.cone he he' (hf hx)

theorem B_lin (ha : Dock n k a K) {f f' : Vec}
    (hf : Gear.Has k 6 f) (hf' : Gear.Has k 6 f') (s t : ℝ) :
    a.B (s • f + t • f') = s • a.B f + t • a.B f' := /-impl-/ by
  rw [B_op]
  exact (canvas ha east_ok).lin (soft_of_has (bridge_has hf))
    (soft_of_has (bridge_has hf')) s t

end Dock

/-- Operator estimate. Both Gear settings (total and uniformly local)
and both big and little rates. -/
theorem Moored.B_pace {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} (ha : Moored n k a)
    {s : ℝ} (hs : |s| ≤ n+20)
    {f : ℋ Vec} (hf : Ev (Gear.Has k 6 f))
    {d : ℋ ℝ} {T B} (hd : Gear.Pace T B k s f d) :
    Gear.Pace T B k (s+1) (a.B f) d := /-impl-/
  ((B_hoist ha hs).pace (Ev.all zero_le_one) hf hd).rcongr (Ev.all (one_mul _))

theorem Moored.B {n : ℕ} {k : ℋ ℕ} {a : ℋ Anchor} (ha : Moored n k a)
    {s : ℝ} (hs : |s| ≤ n+20)
    {f : ℋ Vec} (hf : Ev (Gear.Has k 6 f))
    {d : ℋ ℝ} (hd : Gear.O k s f d) :
    Gear.O k (s+1) (a.B f) d := /-impl-/
  ha.B_pace hs hf hd

/-- Operator-Lipschitz estimate at fixed cone parameters. -/
theorem Moored.B_sub {n : ℕ} {k : ℋ ℕ} {a b : ℋ Anchor}
    (ha : Moored n k a) (hb : Moored n k b)
    (he : Ev (a.e = b.e)) (hd : Ev (a.d = b.d))
    {r : ℋ ℝ} (hr : Gear.UO k (fuel n) (a.g - b.g) r)
    {s : ℝ} (hs : |s| ≤ n+20)
    {f : ℋ Vec} (hf : Ev (Gear.Has k 6 f))
    {d : ℋ ℝ} {T B} (hf' : Gear.Pace T B k s f d) :
    Gear.Pace T B k (s+1) (a.B f - b.B f) (r*d) := /-impl-/
  (B_hoist_sub ha hb he hd hr hs).pace hr.nn hf hf'

/-- Pointwise continuity in a family, with a little spare regularity. -/
theorem continuous_B {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {k : ℕ} {e d K : ℝ} {g : Y → Met}
    (ha : ∀ y, Dock 1 k ⟨e, d, g y⟩ K)
    {f : Y → Vec} (hf : ∀ y, Gear.Bd k 10 (f y) K)
    (hg : ∀ x, Continuous (fun y => g y x))
    (hc : ∀ x, Continuous (fun y => f y x)) (x) :
    Continuous (fun y => Anchor.B ⟨e, d, g y⟩ (f y) x) := /-impl-/ by
  simp only [B_op]
  apply continuous_iff_continuousAt.mpr
  intro z
  apply tendsto_of_follows
  intro y hy
  change Cv y z at hy
  have hr : Gear.O k 10 (f y) 1 :=
    ⟨K, one_pos.trans_le (ha z).one_le, Ev.all (by intro; rw [mul_one]; exact hf y)⟩
  have hc' := crystal_known (n := 0) (hr.uloc (Ev.all (ha z).pos)) (by norm_num)
    (g := f z) (fun x => hy.post (hc x).continuousAt)
  have h := (family_freeze ha hg hy).cv_spread (Ev.all (exposed (ha y))) east_ok hc' x
  exact h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
