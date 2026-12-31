module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.InstantAPI

/-!
# Locking the aligning frame (API)

Local projector used in approximate exterior solutions (compare
[V] H6 and K5). It allows making the frame exactly aligned even on
provisional trials. Given

* a frame-slot path `s` and metric `g`,
* small defect `s' - field(g,r,s)`, and
* small auxiliary scalar function `v`, satisfying a forced **linear**
  first-order ODE with constant coefficient,

it updates the metric near the ray, and the spin component of the
slot but not the chart. The changed pair has defect exactly zero.
Everything is local and smooth in finite data, except the scalar
ODE (whose forcing is also given by a smooth local function).

The projector is also transparent for leading terms: at defect and
auxiliary zero, the scalar forcing is zero and the edit is the
identity, separately for each tuple of finite data. Thus taking tangents
at trajectories with zero defect and auxiliary:
if the defect variation vanishes, the forcing variation vanishes;
if also the auxiliary variation vanishes, the variation of the edit
itself vanishes (zero angle and tilt variations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.Lock

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter SmoothBranching.Frame
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev Stamp (a : ℕ) :=
  Tape a × (V 4 →L[ℝ] Mat 4 4) × Slot a × Rates

/-- Stamp, defect, auxiliary scalar. -/
abbrev Signal (a : ℕ) :=
  Stamp a × Slot a × ℝ

variable {a : ℕ}

def Stamp.OK (p : Stamp a) : Prop :=
  tapeOK p.1 ∧ p.2.2.1.OK

def gap (r : Rates) : ℝ :=
  r.b 1 - r.b 0

section

variable (g : Bichar.Met) (r : Rates) (s : ℝ → Slot a)

def stamp (t : ℝ) : Stamp a :=
  (tape a g ((s t).pt t), fderiv ℝ g ((s t).pt t), s t, r)

def defect (t : ℝ) : Slot a :=
  deriv s t - field g r t (s t)

def signal (v : ℝ → ℝ) (t : ℝ) : Signal a :=
  (stamp g r s t, defect g r s t, v t)

end

lemma stamp_ok [InstantAPI] {g : Bichar.Met} {t : ℝ} {s : ℝ → Slot a}
    (hg : Good g t (s t)) (r : Rates) :
    (stamp g r s t).OK := by
  refine ⟨?_, hg.ok⟩
  simpa only [tapeOK, stamp, fake_tape] using hg.reg.sliced_near.self_of_nhds

/-- The local projector. -/
structure Reader (a : ℕ) where
  drive : Stamp a × Slot a → ℝ
  angle : Signal a → ℝ
  tilt : Signal a × V 3 → Mat 4 4
  safe : Set (Signal a)
  weight : Stamp a → ℝ
  deriving Inhabited

structure Reader.Good (R : Reader a) : Prop where
  drive_zero (p : Stamp a) : R.drive (p, 0) = 0
  angle_zero (p : Stamp a) : R.angle (p, 0, 0) = 0
  tilt_zero (p : Stamp a) (x : V 3) : R.tilt ((p, 0, 0), x) = 1
  safe_mem {p : Stamp a} (hp : p.OK) : R.safe ∈ 𝓝 (p, 0, 0)
  drive_cd {p : Stamp a} (hp : p.OK) (d : Slot a) :
    ContDiffAt ℝ ∞ R.drive (p, d)
  angle_cd {σ : Signal a} (hp : σ.1.OK) (hsafe : σ ∈ R.safe) :
    ContDiffAt ℝ ∞ R.angle σ
  tilt_cd {σ : Signal a} (hp : σ.1.OK) (hsafe : σ ∈ R.safe) (x : V 3) :
    ContDiffAt ℝ ∞ R.tilt (σ, x)
  weight_cd {p : Stamp a} (hp : p.OK) : ContDiffAt ℝ ∞ R.weight p
  sliced_tilt {σ : Signal a} (hp : σ.1.OK) (hsafe : σ ∈ R.safe) {G : Mat 4 4}
      (hG : Sliced G) (x : V 3) :
    Sliced (pull G (R.tilt (σ, x)))
  /-- Exact defect formula even without imposing the scalar ODE.
  In particular, whenever `deriv v + gap * v = drive`, we get the
  aligning equation at t. This stronger form allows e.g. obtaining
  linearized alignment by differentiation with respect to another
  parameter, without having to enforce the scalar ODE exactly along
  the parameter family. -/
  locks {g g' : Bichar.Met} {r : Rates} {s s' : ℝ → Slot a} {v : ℝ → ℝ} {t : ℝ}
      (hg : ∀ᶠ u in 𝓝 t, Frame.Good g u (s u))
      (hg' : Frame.Good g' t (s' t))
      (hs : DifferentiableAt ℝ s t)
      (hs' : DifferentiableAt ℝ s' t)
      (hv : DifferentiableAt ℝ v t)
      (hsafe : ∀ᶠ u in 𝓝 t, signal g r s v u ∈ R.safe)
      (he : ∀ᶠ u in 𝓝 t, s' u = (s u).addSpin (R.angle (signal g r s v u)))
      (hm : ∀ᶠ z in 𝓝 ((s t).pt t),
        g' z = pull (g z) (R.tilt (signal g r s v (z 0), sp z))) :
    deriv s' t = (field g' r t (s' t)).addSpin (R.weight (stamp g r s t) *
      (deriv v t + gap r * v t - R.drive (stamp g r s t, defect g r s t)))

noncomputable def reader (a : ℕ) : Reader a :=
  Classical.epsilon Reader.Good

class API : Prop where
  good {a : ℕ} (ha : 2 ≤ a) : (reader a).Good

export API (good)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Play.Lock
