module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.TreeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealAPI

/-!
# The quartic vertex and its Ward identities

ADS qecho, qres, qquartic. This is the part in metric space (periodic
fields on AdS), before passing the vertex through the corner readout
and casting everything in terms of chiral modes.

We work over ℂ. Use `VertexTheory`; the canonical representatives it uses
are built using `Echo.RealOps`.

## The vertices

* `flux` is a bilinear pairing on free fields: integrate over the time
  period against a linearized source which incurs one unit of secular
  drift in the second field direction. We can equivalently compute the
  pairing using a sourced solution other than the specific one in
  `Ward.flux`. See `flux_affine` and, for a boundary source,
  `flux_drive`.
* `vertex` is the quartic echo obstruction tested against a fourth
  field. We can use any suitable second-order corrections for the
  internal legs, by `vertex_tally`. Solving for the secular term at
  third order, the pairing can be read off by `flux`
  (see `flux_third`).

Use on `OpenLeg` (or more generally `Homogeneous` for `flux` if not
requiring projective oddness). `flux` is antisymmetric; `vertex` is
symmetric, by Green reciprocity (see also `GreenTheory` for related
identities). Both are invariant under time shifts and infinitesimal
isometries (`Motion`).

Crucially, these forms will be able to descend to corner data. For this
we have an existence result: for the purpose of pairing in `flux`, any
homogeneous field is equivalent to some canonical metric with the same
corner (see `flux_projects`). This is useful with injectivity of the
corner readout on canonical metrics.

## Canonical higher-order fields

Here `second` combines two open legs to make an internal leg: a
periodic projectively even field satisfying the vacuum equation at the
second-order level. It uses the echo solver, and the absence of secular
drift at this order follows easily by parity if we assume `Quench`
(a condition on the **linear** theory).

`third` combines three open legs, using `second` for the quadratic part.
It produces a pair (periodic part, secular slope). This time
the slope need not vanish; it comes from a free field.
Both maps have full derivative normalization (no factorial division).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open RSec hiding Free
open MeasureTheory Ext
open scoped Real ContDiff Topology Matrix Matrix.Norms.Elementwise

def Homogeneous (h : TDisk) : Prop :=
  Normal h ∧ Free h

theorem OpenLeg.homogeneous {h} (H : OpenLeg h) : Homogeneous h :=
  ⟨H.toNormal, H.free⟩

/-- Infinitesimal projective symmetry of AdS. -/
structure Motion (X : V 4 → V 4) (r : V 4 → ℝ) : Prop where
  smooth_X : ContDiff ℝ ∞ X
  smooth_r : ContDiff ℝ ∞ r
  wind_X (x) : X (Dia.wind x) = Dia.windJac *ᵥ X x
  wind_r (x) : r (Dia.wind x) = r x
  rate (x) : fderiv ℝ defZ x (X x) = r x * defZ x
  conformal (x) :
    fderiv ℝ bg x (X x) + (jacmat X x)ᵀ * bg x + bg x * jacmat X x = (2 * r x) • bg x

def vary (X : V 4 → V 4) (r : V 4 → ℝ) (h : TDisk) : TDisk :=
  WAction.wLie .ric (fun x => Complex.ofReal ∘ X x) (Complex.ofReal ∘ r) h

/-- Lie derivative with weight shifted by 3, appearing in the
transformation of the corner. -/
def varyEdge (X : V 4 → V 4) (r : V 4 → ℝ) (g : TDisk) : TDisk :=
  fun x =>
    EE.Spot.lieCov (fun y => Complex.ofReal ∘ X y) g x + (r x : ℂ) • g x

/-- `A` represents corner matrix `B` in the ambient disk coordinates,
with radial slot vanishing. -/
def Shows (p : cyl) (A : CM 4) (B : CM 3) : Prop :=
  let J := (Collar.frame 0 p.2.1).map Complex.ofReal
  Jᵀ * A * J = Collar.block 0 0 0 B

variable [Echo.RealOps]

/-- Vanishing of even slopes. -/
def Quench : Prop :=
  ∀ k : TDisk, Slope k → PEven k → Set.EqOn k 0 tube

def second (h k : TDisk) : TDisk :=
  (Echo.realSec (-FG.stripM 4 (M h k))).1

def third (h k g : TDisk) : TDisk × TDisk :=
  Echo.realSec (-FG.stripM 4
    (obstruction h k g (second h k) (second h g) (second k g)))

def vertex (h k g f : TDisk) : ℂ :=
  tally h k g f (second h k) (second h g) (second k g)

structure VertexLaws : Prop where
  /- Canonical fields -/

  exact_second {h k} : OpenLeg h → OpenLeg k →
    Exact (second h k)

  pair_second {h k} : OpenLeg h → OpenLeg k →
    PairLeg h k (second h k)

  exact_third {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    Exact (third h k g).1

  odd_third {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    POdd (third h k g).1

  slope_third {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    Slope (third h k g).2

  vac_third {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    let u := affine (third h k g).1 (third h k g).2
    ∀ x ∈ tube,
      WAction.dN defZ baseB u x +
      WAction.d3N defZ baseB h k g x +
      WAction.d2N defZ baseB (second h k) g x +
      WAction.d2N defZ baseB (second h g) k x +
      WAction.d2N defZ baseB (second k g) h x = 0

  second_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {h k}, OpenLeg h → OpenLeg k → ∀ x,
      jnorm n (second h k) x ≤ C * TNorm (4*n+2000) h * TNorm (4*n+2000) k

  third_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {h k g}, OpenLeg h → OpenLeg k → OpenLeg g →
      ∃ w, RSec.Free w ∧ Echo.realFree w = (third h k g).2 ∧
        ∀ x, jnorm n (third h k g).1 x + eSup n w ESU.half ≤
          let m := 16*n+10000
          C * TNorm m h * TNorm m k * TNorm m g

  second_swap {h k} : OpenLeg h → OpenLeg k →
    second h k = second k h

  second_add {h h' k} : OpenLeg h → OpenLeg h' → OpenLeg k →
    second (h+h') k = second h k + second h' k

  second_smul (c : ℂ) {h k} : OpenLeg h → OpenLeg k →
    second (c • h) k = c • second h k

  second_dag {h k} : OpenLeg h → OpenLeg k →
    second (dag h) (dag k) = dag (second h k)

  second_shift (s : ℝ) {h k} : OpenLeg h → OpenLeg k →
    second (shiftT s h) (shiftT s k) = shiftT s (second h k)

  second_invert {h k} : OpenLeg h → OpenLeg k →
    second (invert h) (invert k) = invert (second h k)

  third_swap {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    third h k g = third k h g

  third_cycle {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    third h k g = third k g h

  third_add {h h' k g} : OpenLeg h → OpenLeg h' → OpenLeg k → OpenLeg g →
    third (h+h') k g = third h k g + third h' k g

  third_smul (c : ℂ) {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    third (c • h) k g = c • third h k g

  third_dag {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    third (dag h) (dag k) (dag g) =
      (dag (third h k g).1, dag (third h k g).2)

  third_shift (s : ℝ) {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    third (shiftT s h) (shiftT s k) (shiftT s g) =
      (shiftT s (third h k g).1, shiftT s (third h k g).2)

  third_invert {h k g} : OpenLeg h → OpenLeg k → OpenLeg g →
    third (invert h) (invert k) (invert g) =
      (invert (third h k g).1, invert (third h k g).2)

  /- Flux -/

  flux_drive {h} : Homogeneous h →
    ∀ {a}, Drive a →
      flux h (Echo.realDrive a).2 =
        3 * ∫ p, charge (corner h) a p ∂Dia.wallVol

  flux_projects {h} : Homogeneous h →
    ∃ k, Slope k ∧ corner h = corner k ∧
      ∀ {f}, Homogeneous f → flux f h = flux f k

  flux_affine {h k} : Homogeneous h → Homogeneous k →
    ∀ {u : TDisk},
      (∀ x ∈ tube, Cal.niceM u x) →
      (∀ x ∈ tube, ∀ᶠ y in 𝓝 x, (u y).IsSymm) →
      (∀ x, defZ x = 0 → u x = 0) →
      Set.EqOn (shiftT (2*π) u) (u + k) tube →
      IntegrableOn (vote h (L u)) Dia.slab ∧
        (∫ x in Dia.slab, vote h (L u) x) = flux h k

  flux_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {h k}, Homogeneous h → Homogeneous k →
      ‖flux h k‖ ≤ C * TNorm 8 h * TNorm 8 k

  flux_swap {h k} : Homogeneous h → Homogeneous k →
    flux h k = -flux k h

  flux_add {h h' k} : Homogeneous h → Homogeneous h' → Homogeneous k →
    flux (h+h') k = flux h k + flux h' k

  flux_smul (c : ℂ) {h k} : Homogeneous h → Homogeneous k →
    flux (c • h) k = c • flux h k

  flux_dag {h k} : Homogeneous h → Homogeneous k →
    flux (dag h) (dag k) = star (flux h k)

  flux_shift (s : ℝ) {h k} : Homogeneous h → Homogeneous k →
    flux (shiftT s h) (shiftT s k) = flux h k

  flux_vary {X r} (hX : Motion X r) {h k} : Homogeneous h → Homogeneous k →
    flux (vary X r h) k + flux h (vary X r k) = 0

  /- Vertex -/

  vertex_tally {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    ∀ {a b c}, PairLeg h k a → PairLeg h g b → PairLeg k g c →
      IntegrableOn (vote f (obstruction h k g a b c)) Dia.slab ∧
        vertex h k g f = tally h k g f a b c

  flux_third {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    flux f (third h k g).2 = -vertex h k g f

  vertex_swap {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex h k g f = vertex k h g f

  vertex_cycle {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex h k g f = vertex k g f h

  vertex_add {h h' k g f} : OpenLeg h → OpenLeg h' → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex (h+h') k g f = vertex h k g f + vertex h' k g f

  vertex_smul (c : ℂ) {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex (c • h) k g f = c • vertex h k g f

  vertex_dag {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex (dag h) (dag k) (dag g) (dag f) = star (vertex h k g f)

  vertex_shift (s : ℝ) {h k g f} : OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex (shiftT s h) (shiftT s k) (shiftT s g) (shiftT s f) = vertex h k g f

  vertex_vary {X r} (hX : Motion X r) {h k g f} :
    OpenLeg h → OpenLeg k → OpenLeg g → OpenLeg f →
    vertex (vary X r h) k g f + vertex h (vary X r k) g f +
      vertex h k (vary X r g) f + vertex h k g (vary X r f) = 0

/-! ## Interface -/

class VertexTheory : Prop where
  laws : Quench → VertexLaws

  /- Leg utilities -/

  exact_normal {h} : Exact h → Normal h

  open_add {h k} : OpenLeg h → OpenLeg k → OpenLeg (h+k)
  open_smul (c : ℂ) {h} : OpenLeg h → OpenLeg (c • h)
  open_dag {h} : OpenLeg h → OpenLeg (dag h)
  open_vary {X r} : Motion X r → ∀ {h}, OpenLeg h → OpenLeg (vary X r h)
  open_shift (s : ℝ) {h} : OpenLeg h → OpenLeg (shiftT s h)
  open_invert {h} : OpenLeg h → OpenLeg (invert h)
  open_dt {h} : OpenLeg h → OpenLeg (fun x => EE.Spot.dm h x 0)

  hom_add {h k} : Homogeneous h → Homogeneous k → Homogeneous (h+k)
  hom_smul (c : ℂ) {h} : Homogeneous h → Homogeneous (c • h)
  hom_dag {h} : Homogeneous h → Homogeneous (dag h)
  hom_vary {X r} : Motion X r → ∀ {h}, Homogeneous h → Homogeneous (vary X r h)

  L_eq_zero {h : TDisk} {x} (hh : (h x).IsSymm) :
    L h x = 0 ↔ WAction.dN defZ baseB h x = 0

  vac1 {h} : Homogeneous h → Set.EqOn (WAction.dN defZ baseB h) 0 tube
  vac2 {h k p} : OpenLeg h → OpenLeg k → PairLeg h k p →
    ∀ x ∈ tube, WAction.dN defZ baseB p x + WAction.d2N defZ baseB h k x = 0

  /- Corners. Use also linearity in `GreenTheory`. -/

  corner_smul (c : ℂ) {h} : Normal h → corner (c • h) = c • corner h
  corner_dag {h} : Normal h → ∀ p, corner (dag h) p = (corner h p).map star
  corner_congr {h k} : Normal h → Normal k → Set.EqOn h k tube → corner h = corner k
  corner_shift (s : ℝ) (h) : corner (shiftT s h) = wallShift s (corner h)
  corner_invert {h} : Normal h → ∀ t w, corner (invert h) (t,w) = corner h (t,-w)
  corner_dt {h} : Normal h → ∀ p : cyl,
    HasDerivAt (fun t => corner h (t, p.2))
      (corner (fun x => EE.Spot.dm h x 0) p) p.1

  corner_vary {X r} : Motion X r →
    ∀ {h}, Normal h → ∀ {p : cyl} {g : TDisk},
      DifferentiableAt ℝ g (cylMap p) →
      (∀ᶠ q in 𝓝 p, Shows q (g (cylMap q)) (corner h q)) →
      Shows p (varyEdge X r g (cylMap p)) (corner (vary X r h) p)
  corner_vary_dag {X r} : Motion X r →
    ∀ {h}, Normal h → ∀ p,
      corner (vary X r (dag h)) p = (corner (vary X r h) p).map star

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
