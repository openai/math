module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Tracking a slow cycle in weak geometry

This interface for Xe is for **chamber** coordinates, in which window
comparisons are translations. A long-period vacuum station follows a
periodic macro cycle in the sense of `Swim`. The cycle consists of stationary
metrics. We can increase the period to make it unlimited, even for tracking
just one station.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
noncomputable section

open Ultra Bichar Filter Set
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- Tracking a stationary cycle, in chamber coordinates. Typically
`seed` is continuous into C^n, periodic of period one, each metric
stationary. The last parameter `Q` is the cycle time; it defaults to
the period itself (set it explicitly to track repeated cycles). -/
structure Swim (n : ℕ) (P : Hy ℝ) (g : Hy Met) (c : Hy Corr)
    (seed : ℝ → Met) (U : Set (V 4)) (Q : Hy ℝ := @P) : Prop extends Looping P Q where
  periodic : Ev (shift P g = g)
  periodic_corr : Ev (c.shift P = c)
  regular : Ev (∀ z ∈ U, ContDiffAt ℝ n g z ∧ c.Regular n z)
  stable (a : ℝ) : MapsTo (· + tx a 0) U U
  plus {a : Hy ℝ} {u : ℝ} : Tick Q a u →
    Plus uf (fun _ => shift a g) (fun _ => c.shift a) (seed u) U

namespace Swim

variable {n : ℕ} {P Q : Hy ℝ} {g : Hy Met} {c : Hy Corr}
  {seed : ℝ → Met} {U : Set (V 4)}
  (H : Swim n P g c seed U Q)
include H

theorem pos : Ev (0 < P) := H.long.ev (eventually_gt_atTop _)

theorem of_le {m : ℕ} (hm : m ≤ n) : Swim m P g c seed U Q := by
  refine { H with regular := ?_ }
  filter_upwards [H.regular] with i h
  intro z hz
  have hnm : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
  refine ⟨(h z hz).1.of_le hnm, ?_⟩
  filter_upwards [(h z hz).2] with w hw
  exact ⟨hw.1, fun p hp => ⟨(hw.2 p hp).1.of_le hnm, (hw.2 p hp).2.of_le hnm⟩⟩

theorem shift_regular (a : Hy ℝ) :
    Ev (∀ z ∈ U, ContDiffAt ℝ n (shift a g) z ∧ (c.shift a).Regular n z) := by
  filter_upwards [H.regular] with i h
  intro z hz
  have hu := H.stable a hz
  constructor
  · exact (h _ hu).1.comp z (f := fun x => x + tx a 0) (by fun_prop)
  · have he := (h _ hu).2
    have ht : ContinuousAt (fun w => w + tx a 0) z := by fun_prop
    filter_upwards [ht.eventually he] with w hw
    refine ⟨⟨hw.1.left, hw.1.right, @hw.1.smul⟩, fun p hp => ?_⟩
    have hcd : ContDiffAt ℝ n (fun q : V 4 × V 3 => (q.1 + tx a 0, q.2)) (w, p) := by
      fun_prop
    exact ⟨(hw.2 p hp).1.comp (w, p) (g := fun x : V 4 × V 3 => c.fwd x.1 x.2) hcd,
      (hw.2 p hp).2.comp (w, p) (g := fun x : V 4 × V 3 => c.bwd x.1 x.2) hcd⟩

theorem isOpen : IsOpen U := by
  obtain ⟨_, hu⟩ := exists_tick Q 0
  exact (H.plus hu).op

theorem eventually_regular {m l : ℕ} (hm : m ≤ n) (hl : l ≤ n)
    (a : Hy ℝ) (z) (hz : z ∈ U) :
    ∀ᶠ v in uf ×ˢ 𝓝 z, letI : UIdx := v.1
      ContDiffAt ℝ m (shift a g) v.2 ∧ (c.shift a).Regular l v.2 := by
  filter_upwards [tendsto_fst.eventually ((H.of_le hm).shift_regular a),
    tendsto_fst.eventually ((H.of_le hl).shift_regular a),
    tendsto_snd.eventually (H.isOpen.mem_nhds hz)] with v hg hc hu
  exact ⟨(hg _ hu).1, (hc _ hu).2⟩

end Swim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
