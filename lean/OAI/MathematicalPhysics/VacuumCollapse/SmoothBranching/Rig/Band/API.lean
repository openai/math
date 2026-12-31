module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNVSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.DAGBasic

/-!
# The regular band theorem

At a weak hinge with good Hessian inequalities on a band, we construct
peeling tails. These are half-rays, parameterized smoothly by endpoint
position on an open cone in the *virtual* seam. They all the way represent
actual peeled rays in the given metric. This also gives a phase by reading
the corresponding slot.

The construction is uniform for bands of specified bounds; there is
continuity in a weak sense of convergence which does not require uniform
twist bounds on the ray propagation. It is important that we get even
convergence of the phases (and their gradients), despite possible rapid
variations in the slot description of the bridge.

We also give a boosted convergence result for related weak perturbations,
and a criterion of persistence needed for the bridge graph.

See Nj, Nk–Nm1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Bichar Filter Set Ultra
open Hb hiding Phase
open scoped ContDiff Topology

/-- Construction of the peeled profiles on cones. The sets needn't
be specified precisely; in fact they are cones in cut coordinates.
`kk` is the gradient of the phase `pp`. -/
structure Port where
  cone : Roll → End → Set (V 3)
  pp : Roll → End → V 3 → ℝ
  kk : Roll → End → V 3 → V 3

instance : Inhabited Port := ⟨⟨default, 0, 0⟩⟩

variable (P : Port) (c : VSeam)

/-- Actual ray at the zero seam, including frequency. -/
def Port.aim (r : Roll) (s : End) (y : V 3) : Phase :=
  c.bwd r.g (y, P.kk r s y)

/-- For any pinned cell for the bridge, this is a reading of slot
addresses up to a common additive constant. -/
structure Realizes (r : Roll) (s : End) (t : Cell) (offset : ℝ) : Prop where
  exists_address {y} : y ∈ P.cone r s → ∃ a : Address,
    a.Valid t c.p r.G s ∧ a.x.1 = 0 ∧ a.direction t c.p r.G s = normed (P.aim c r s y)
  agrees {y} {a : Address} : y ∈ P.cone r s →
    a.Valid t c.p r.G s → a.x.1 = 0 → a.direction t c.p r.G s = normed (P.aim c r s y) →
    a.loaded t c.p r.G s 0 = P.aim c r s y ∧
    a.value t c.p s 0 = P.pp r s y + offset

structure Sound (r : Roll) (s : End) : Prop where
  op : IsOpen (P.cone r s)
  backward {y} : y ∈ P.cone r s → Through r.g c.U c.τ (y, P.kk r s y) 0
  tail {y} : y ∈ P.cone r s → ∀ t, 0 ≤ signed s t →
    Through r.G c.U 0 (P.aim c r s y) t
  cd {y} : y ∈ P.cone r s → ContDiffAt ℝ 1 (P.kk r s) y
  diff {y} : y ∈ P.cone r s → DifferentiableAt ℝ (P.pp r s) y
  grad {y} : y ∈ P.cone r s → ∀ v, fderiv ℝ (P.pp r s) y v = P.kk r s y ⬝ᵥ v
  realizes {t} : r.pinned c t → ∃ offset, Realizes P c r s t offset
  bundle {y} : y ∈ P.cone r s →
    Bundle c.p s (𝓝 y) (fun _ => r.G) (fun _ => 0) (P.aim c r s) r.e
  /-- Far out, a peeled ray is in the cone. -/
  late {t e} : Peeled r.G s r.e t e → ∀ᶠ (j : ℤ) in s.towards,
    let v := pRay r.G t e (j * c.p)
    Through r.g c.U 0 v c.τ ∧ (c.fwd r.g v).1 ∈ P.cone r s

/-- Close to the bridge we can recognize when an actual ray has to be
our constructed ray. -/
def Captures (σ : ℝ) (r : Roll) : Prop :=
  ∀ (s : End) (e : Phase), (∀ j, s.later 0 j →
    Lives r.G 0 e (j * c.p) ∧ dist (pRay r.G 0 e (j * c.p)) r.e < σ) →
    Through r.g c.U 0 e c.τ ∧
    ((c.fwd r.g e).1 ∈ P.cone r s →
      normed (P.aim c r s (c.fwd r.g e).1) = normed e)

structure Converges {ι : Type} (l : Filter ι) (R : ι → Roll) (r : Roll)
    (s : End) (Y : ι → V 3) (y : V 3) : Prop where
  cone : ∀ᶠ i in l, Y i ∈ P.cone (R i) s
  pp : Tendsto (fun i => P.pp (R i) s (Y i)) l (𝓝 (P.pp r s y))
  kk : Tendsto (fun i => P.kk (R i) s (Y i)) l (𝓝 (P.kk r s y))
  aim : Tendsto (fun i => P.aim c (R i) s (Y i)) l (𝓝 (P.aim c r s y))
  bundle : Bundle c.p s l (fun i => (R i).G) (fun _ => 0)
    (fun i => P.aim c (R i) s (Y i)) r.e

structure Works (K δ ρ : ℝ) : Prop where
  sound {r} : OK K δ ρ c r → ∀ s, Sound P c r s
  capture {ι : Type} {l : Filter ι} {R : ι → Roll} {r}
      (h : OK K δ ρ c r) (hi : ∀ᶠ i in l, OK K δ ρ c (R i))
      (t : Tends l ρ c R r) :
    ∃ σ > (0 : ℝ), Captures P c σ r ∧ ∀ᶠ i in l, Captures P c σ (R i)
  converges {ι : Type} {l : Filter ι} {R : ι → Roll} {r}
      (h : OK K δ ρ c r) (hi : ∀ᶠ i in l, OK K δ ρ c (R i))
      (t : Tends l ρ c R r)
      {s Y y} (hy : y ∈ P.cone r s) (ty : Tendsto Y l (𝓝 y)) :
    Converges P c l R r s Y y
  /-- The far boost estimate. -/
  boost {R : Hy Roll} {r}
      (h : OK K δ ρ c r) (hi : Ev (OK K δ ρ c R))
      (t : Tends uf ρ c (@R) r)
      {J} {ε : Hy ℝ} (hj : 2 ≤ J) (b : Boost J uf (@ε) ρ (@R) r)
      {s} {Y : Hy (V 3)} {y} (hy : y ∈ P.cone r s) (ty : Near (𝓝 y) Y) :
    TendsCAt (J - 1 : ℕ) uf
      (fun i v => (@ε i)⁻¹ •
        (P.kk (@R i) s (@Y i + @ε i • v) - P.kk (@R i) s (@Y i)))
      (fun v => fderiv ℝ (P.kk r s) y v) 0
  /-- Uniform bridge test for repetitions in a sufficiently small
  neighborhood of the bridge, for stays of any length. -/
  localBridge {R : Hy Roll} {r}
      (h : OK K δ ρ c r) (hi : Ev (OK K δ ρ c R))
      (t : Tends uf ρ c (@R) r)
      (S : ℝ) {G : Hy Met} {b : Hy Phase} (hG : Ev (R.G = G)) (hb : Ev (R.e = b)) :
    LocalBridge c.p S r.G r.e G b

class API : Prop where
  port {K : ℝ} (hK : 1 < K) :
    ∃ δ > (0 : ℝ), ∀ ρ ∈ Ioc 0 δ, ∀ c : VSeam, c.Good → ∃ P, Works P c K δ ρ

export API (port)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band
