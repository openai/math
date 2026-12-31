module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# Frequency gain by light signals

See “The measurements”, observables chapter.

Let `h` be the **conformal** metric, also for light through the physical
region `M`. A ray from an emitter event `x` to a receiver event `y` (possibly
on the boundary) is a nonconstant future null geodesic for `h`, with conformal
affine parameter normalized to [0,1], in `M` until time one. We ask for geodesic
evolution on [0,1) and velocity continuous through arrival. Endpoint results
justify this convention at the rough boundary (no restriction on which light
signals).

Frequencies pair the photon covector `h(k,·)`, for ray velocity `k`, with
the future parameter tangents at the two endpoints. This uses the *same* covector
at both ends, transported along the ray. Indeed under positive conformal change
the photon covector is unchanged up to a constant normalization: null ray paths
stay the same and new velocity is a constant times the old velocity scaled by the
inverse metric rescaling.

`freqs` is the set of frequencies (received-to-emitted ratios) for **all** such rays
with the given endpoints (e.g., first-light arrivals).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology

variable {N : Mfd 4}

variable (h : Lor N)

/-- A light ray from x to y, in M on [0,1). -/
structure Ray (M : Set N) (x y : N) (r : ℝ → Tangent N) : Prop where
  start : (r 0).base = x
  finish : (r 1).base = y
  mem : ∀ t ∈ Ico 0 1, (r t).base ∈ M
  geo : h.GeoOn r (Ico 0 1)
  cont : ContinuousOn r (Icc 0 1)
  causal : ∀ t ∈ Icc 0 1, h.IsCausal (r t)
  null : ∀ t ∈ Icc 0 1, h.normSq (r t) = 0
  nz : ∀ t ∈ Icc 0 1, (r t).vec ≠ 0

def obsFreq (v : V 4) (k : Tangent N) : ℝ :=
  -bil (h.mat k.base) k.vec v

def gain (p q : Tangent N) (r : ℝ → Tangent N) : ℝ :=
  obsFreq h q.vec (r 1) / obsFreq h p.vec (r 0)

def freqs (M : Set N) (p q : Tangent N) : Set ℝ :=
  {f | ∃ r, Ray h M p.base q.base r ∧ gain h p q r = f}

/-- Readouts are defined: some ray exists and both frequencies are always positive. -/
structure Reads (M : Set N) (p q : Tangent N) : Prop where
  exists_ray : ∃ r, Ray h M p.base q.base r
  pos : ∀ r, Ray h M p.base q.base r →
    0 < obsFreq h p.vec (r 0) ∧ 0 < obsFreq h q.vec (r 1)

namespace Reads
variable {h} {M : Set N} {p q : Tangent N}

lemma nonempty (hr : Reads h M p q) : (freqs h M p q).Nonempty := by
  obtain ⟨r, h⟩ := hr.exists_ray
  exact ⟨_, r, h, rfl⟩

lemma freq_pos (hr : Reads h M p q) {f} (hf : f ∈ freqs h M p q) : 0 < f := by
  obtain ⟨r, h, rfl⟩ := hf
  exact div_pos (hr.pos r h).2 (hr.pos r h).1

end Reads

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
