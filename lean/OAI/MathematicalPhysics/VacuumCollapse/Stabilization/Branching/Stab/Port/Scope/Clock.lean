module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope.Intercept
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.HJ.Walk
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope

/-!
# Covectors for ports: Hamilton clock

A sky ray can be re-clocked as a trajectory (for the principal wave
polynomial with sign indicated). We also record a uniqueness property;
this lets us recognize the trajectory in a short red passage.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open Set Filter Topology SmoothBranching.Ultra SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg SmoothBranching.Bichar
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {n : ℕ} (b : Scope e n)

def quad : HJ.Principal := fun x => (b.lc x).a
def weightA (x : V 4) : ℝ := (-(b.g x)⁻¹ 0 0)⁻¹

variable [Cal.SiteCore] {b} {x : V 4}
namespace Hut
open SmoothBranching.Extensions

variable (p : b.Hut)
include p

lemma weight_pos (hx : x ∈ room) : 0 < b.weightA x :=
  inv_pos.mpr (neg_pos.mpr (p.regular hx).sliced.inv_neg)

lemma inv_cd (hx : x ∈ room) : ContDiffAt ℝ 2 (fun y => (b.g y)⁻¹) x :=
  (p.regular hx).cd.matrix_inv (p.regular hx).sliced.det_ne

lemma weight_cd (hx : x ∈ room) : ContDiffAt ℝ 2 b.weightA x :=
  (contDiffAt_matrix.mp (p.inv_cd hx) _ _).neg.inv
    (neg_ne_zero.mpr (p.regular hx).sliced.inv_neg.ne)

lemma quad_eq (hx : x ∈ room) : b.quad x = b.weightA x • (b.g x)⁻¹ := by
  have hk : sp x ∈ Ha.ki :=
    (show rad _ < _ from hx).le.trans (by norm_num)
  rw [weightA, p.west hk]
  exact Reduced.psym_decode (b.τ.u.uncurry x)

lemma quad_cd (hx : x ∈ room) : ContDiffAt ℝ 2 b.quad x :=
  ((p.weight_cd hx).smul (p.inv_cd hx)).congr_of_eventuallyEq
    ((room_open.eventually_mem hx).mono fun _ => p.quad_eq)

lemma quad_symm (hx : x ∈ room) : (b.quad x).IsSymm := by
  rw [p.quad_eq hx]
  exact (p.regular hx).sliced.isSymm.inv.smul _

end Hut

section
omit [Cal.SiteCore]

def vertex (b : Scope e n) (z : Sky) (t : ℝ) := (z.atTime b.g t).1
def momentum (b : Scope e n) (z : Sky) (t : ℝ) := (z.atTime b.g t).cov b.g

variable {z : Sky} {t : ℝ}

@[simp] lemma vertex_self : b.vertex z z.t = z.1 := by simp [vertex]
@[simp] lemma momentum_self : b.momentum z z.t = z.cov b.g := by simp [momentum]

lemma vertex_deriv (l : z.LivesTo b.g t) :
    HasDerivAt (b.vertex z) (tang (b.g (b.vertex z t)) (z.atTime b.g t).2) t :=
  l.raw.base_deriv

lemma momentum_deriv (l : z.LivesTo b.g t) :
    HasDerivAt (b.momentum z) (pushCov b.g (b.vertex z t) (z.atTime b.g t).2) t :=
  l.raw.deriv_cov

structure Dial (b : Scope e n) (z : Sky) (t : ℝ) (f k : ℝ → ℝ) : Prop where
  cont : Continuous f
  mono : StrictMono f
  left : Function.LeftInverse k f
  traj : HJ.Trajectory b.quad (-1) (b.vertex z ∘ k) (b.momentum z ∘ k)
    (Icc (f z.t) (f t))

end

variable {z : Sky} {t : ℝ}

omit [Cal.SiteCore] in
private lemma walkP (b : Scope e n) (z : Sky) :
    HJ.Walk.P b.g z.t z.phase 1 = b.momentum z := by
  funext s
  rw [HJ.Walk.P, one_smul]
  rfl

private lemma Hut.same_quad (p : b.Hut) (hx : x ∈ room) : HJ.Same b.quad b.g x :=
  ⟨p.quad_cd hx, (room_open.eventually_mem hx).mono fun _ hy =>
    ⟨_, p.weight_pos hy, p.quad_eq hy⟩⟩

lemma Hut.dial (p : b.Hut) (le : z.t ≤ t) (h : z.ThroughTo b.g room t) :
    ∃ f k, b.Dial z t f k := by
  have hr : (1:ℝ) * -1 < 0 := by norm_num
  obtain ⟨f, k, c⟩ := HJ.Walk.clock (fun _ hu => (h.sub hu).livesTo.raw)
    (fun _ hu => p.same_quad (h.sub hu).finish) hr.ne
  refine ⟨_, _, c.cont, c.mono hr, c.left, ?_⟩
  have tr := c.traj
  rw [walkP, uIcc_of_le ((c.mono hr).monotone le)] at tr
  exact tr

namespace Hut

variable (p : b.Hut)
include p

/-- A short trajectory ending at our exit contact starts on the ray. -/
lemma intercepts (lt : z.t < t) (th : z.ThroughTo b.g room t) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ X P : ℝ → V 4,
      HJ.Trajectory b.quad (-1) X P (Icc 0 h) → (∀ s ∈ Icc 0 h, X s ∈ room) →
      X h = b.vertex z t → P h = b.momentum z t →
      ∃ r ∈ Ico z.t t, X 0 = b.vertex z r ∧ P 0 = b.momentum z r := by
  have hr : (t - z.t) * 1 * -1 < 0 := by simpa using sub_pos.mpr lt
  filter_upwards [HJ.Walk.enter th.livesTo.raw (p.same_quad th.finish) hr] with h hh
  intro X P tr _ hx hp
  obtain ⟨time, he, he'⟩ := hh X P tr hx (by rwa [walkP])
  rw [uIoo_of_lt lt] at time
  rw [one_smul] at he'
  exact ⟨_, ⟨time.1.le, time.2⟩, he, he'⟩

end Hut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Scope
