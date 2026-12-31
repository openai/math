module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Angular model: closed-wedge regularity and polarization

For Iq1.1 and the Model AF criterion CLK W5, use the CLK NM
model: describe leading data by a mass term plus
a homogeneous plane-wave integral of spherical polarizations `B`. At
spacelike points the latter is a circle mean divided by radius.

Here is `CircleAPI`:
* `sail B` extends the angular term **through** both faces, including
  quantified regularity in the `TT 5000` case.
* Its radial slots have corresponding powers of the defining function,
  so one can study singular coordinate changes right up to the edge.
* For the linearized curvature `arc m B`, give homogeneous Maxwell and
  radial and Hodge formulas. They will let us check matching in a single
  wedge by inversion: no Cauchy propagation needed for this model calculation.

All radial derivatives and curvatures here are physical-coordinate ones.
See `Means` (especially `L_mean` for CLK NMa), `Geometry`, `Assembly`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

section
namespace Plane

/-- Open spacelike region. -/
def wedge : Set (V 4) := {z | |z 0| < rad (sp z)}

/-- Including both edges, excluding the origin. -/
def closedWedge : Set (V 4) := {z | |z 0| ≤ rad (sp z) ∧ 0 < rad (sp z)}

/-- Conformal defining function, twice `Alt.Q`. -/
def sheet (z : V 4) : ℝ := rad (sp z) ^ 2 - z 0 ^ 2

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Circle mean at height `p.2` along spatial vector `p.1`, divided by
its radius. Initially on `|p.2| ≤ 1`. -/
def rim (B : V 3 → F) (p : V 3 × ℝ) : F :=
  if |p.2| < 1 then L B (tx (rad p.1 * p.2) p.1)
  else (rad p.1)⁻¹ • B (p.2 • ((rad p.1)⁻¹ • p.1))

/-- Extend in the height beyond the poles. -/
def unfoldHeight (f : V 3 × ℝ → F) (p : V 3 × ℝ) : F :=
  let s : ℝ := if p.2 < 0 then -1 else 1
  Seeley.extend (fun q : V 3 × ℝ => f (q.1, s * (1 - q.2))) (p.1, 1 - s * p.2)

/-- A continuation of `L`. -/
def aloft (B : V 3 → F) (z : V 4) : F :=
  unfoldHeight (rim B) (sp z, z 0 / rad (sp z))

end

/-- Spacetime TT metric perturbation. -/
def sail (B : V 3 → Mat 3 3) (z : V 4) : Mat 4 4 :=
  pad ((2⁻¹ : ℝ) • (aloft B z + (aloft B z)ᵀ))

def hem (B : V 3 → Mat 3 3) : V 4 → V 4 :=
  Division.quot sheet (fun z => sail B z *ᵥ z)

/-- Double radial, with two powers removed. -/
def trim (B : V 3 → Mat 3 3) : V 4 → ℝ :=
  Division.quot sheet (fun z => z ⬝ᵥ hem B z)

open NP.Alt

/-- Continuation of `field`. -/
def atlas (m : ℝ) (B : V 3 → Mat 3 3) (z : V 4) : Mat 4 4 :=
  (2 * m / rad (sp z)) • 1 + sail B z

/-- Model curvature. -/
def arc (m : ℝ) (B : V 3 → Mat 3 3) : V 4 → T4 4 :=
  linR (atlas m B)

/-- Radial two-tensor, contracted with constant vectors. -/
def radialE (A : V 4 → T4 4) (a b z : V 4) : ℝ :=
  eval4 (A z) z a z b

def orient (a b c d : V 4) : ℝ := (Matrix.of ![a, b, c, d]).det

def vol4 (i j k l : Fin 4) : ℝ :=
  orient (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)

/-- Minkowski Hodge dual on second pair. -/
def dual2 (A : T4 4) : T4 4 := fun i j k l =>
  (∑ p, ∑ q, vol4 k l p q * eta 4 p p * eta 4 q q * A i j p q) / 2

/-- Rotate polarization for second-pair duality. -/
def roll (B : V 3 → Mat 3 3) (n : V 3) : Mat 3 3 :=
  Matrix.of fun i => -(n ⨯₃ B n i)

end Plane
end

section
namespace NP.Alt

open Plane

class CircleAPI : Prop where
  roll_tt {B k} (h : TT k B) : TT k (roll B)
  sail_wedge {B} (h : TT 5000 B) {z} (hz : z ∈ wedge) : sail B z = pad (L B z)
  edge {B} (h : TT 5000 B) {σ n} (hσ : |σ| = (1 : ℝ)) (hn : rad n = 1) :
    sail B (tx σ n) = pad (B (σ • n))
  sail_homog {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) {d : ℝ} (hd : 0 < d) :
    d • sail B (d • z) = sail B z
  sail_cd {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) : ContDiffAt ℝ 2000 (sail B) z
  sail_trace {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) : (sail B z).trace = 0
  sail_div {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) (j : Fin 4) :
    ∑ i : Fin 3, pd i.succ (sail B) z i.succ j = 0
  ricci {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) :
    HasDerivAt (fun s : ℝ => Coord.ricci (fun w => eta 4 + s • sail B w) z) 0 0
  wave {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) :
    pd 0 (pd 0 (sail B)) z =
      ∑ i : Fin 3, pd i.succ (pd i.succ (sail B)) z
  hem_cd {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) : ContDiffAt ℝ 2000 (hem B) z
  hem_eq {B} (h : TT 5000 B) {z} (hz : 0 < rad (sp z)) : sail B z *ᵥ z = sheet z • hem B z
  trim_cd {B} (h : TT 5000 B) {z} (hz : z ∈ closedWedge) : ContDiffAt ℝ 2000 (trim B) z
  trim_eq {B} (h : TT 5000 B) {z} (hz : 0 < rad (sp z)) :
    bil (sail B z) z z = sheet z ^ 2 * trim B z
  L_cd {B} (h : TT 5000 B) {z} (hz : z ∈ wedge) : ContDiffAt ℝ 2000 (L B) z
  sail_pd {B} (h : TT 5000 B) {z} (hz : z ∈ wedge) (i : Fin 4) :
    pd i (sail B) z = pad (pd i (L B) z)
  sail_smooth {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) : ContDiffAt ℝ ∞ (sail B) z
  hem_smooth {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) : ContDiffAt ℝ ∞ (hem B) z
  trim_smooth {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) : ContDiffAt ℝ ∞ (trim B) z
  rest {B} (h : TT ∞ B) (m : ℝ) : RestModel (field m B)
  arc_wedge {B} (h : TT ∞ B) {z} (hz : z ∈ wedge) (m : ℝ) :
    arc m B z = linR (field m B) z
  arc_maxwell {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) (m : ℝ) :
    MaxwellAt (fun _ => eta 4) (arc m B) z
  arc_homog {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) (m : ℝ) {d : ℝ} (hd : 0 < d) :
    d ^ 3 • arc m B (d • z) = arc m B z
  arc_add {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) {T} (ht : TT ∞ T) (m m' : ℝ) :
    arc (m + m') (B + T) z = arc m B z + arc m' T z
  arc_sub {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) {T} (ht : TT ∞ T) (m m' : ℝ) :
    arc (m - m') (B - T) z = arc m B z - arc m' T z
  arc_dual {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) :
    dual2 (arc 0 B z) = arc 0 (roll B) z
  radial_curl {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge) (m : ℝ) (a b c : V 4) :
    fderiv ℝ (radialE (arc m B) a b) z c =
      fderiv ℝ (radialE (arc m B) a c) z b
  radial_dual {B} (h : TT ∞ B) {z} (hz : z ∈ closedWedge)
      (he : ∀ n, rad n = 1 → dd (roll B) n = 0) (m : ℝ) (a b : V 4) :
    eval4 (dual2 (arc m B z)) z a z b = 0
  radial_edge {B} (h : TT ∞ B) {z : V 4} (hz : 0 < rad (sp z)) (ht : z 0 = -rad (sp z))
      (m : ℝ) (a b : V 4) :
    radialE (arc m B) a b z =
      -(2 * m + dd B (-((rad (sp z))⁻¹ • sp z)) / 2) / rad (sp z) ^ 3 *
        bil (eta 4) z a * bil (eta 4) z b

end NP.Alt
end

section
namespace Plane.TT

export NP.Alt.CircleAPI
  (roll_tt
    sail_wedge edge sail_homog sail_cd sail_trace sail_div
    ricci wave hem_cd hem_eq trim_cd trim_eq
    L_cd sail_pd sail_smooth hem_smooth trim_smooth rest
    arc_wedge arc_maxwell arc_homog arc_add arc_sub arc_dual
    radial_curl radial_dual radial_edge)

end Plane.TT
end

namespace Plane

open Set Filter
open scoped FastInstances FastInstances.Normed

lemma isOpen_wedge : IsOpen wedge :=
  isOpen_lt (continuous_apply 0).abs (continuous_rad.comp (spCLM 3).continuous)

lemma wedge_closed : wedge ⊆ closedWedge :=
  fun _ hz => ⟨le_of_lt hz, lt_of_le_of_lt (abs_nonneg _) hz⟩

lemma closedWedge_closure : closedWedge ⊆ closure wedge := by
  intro z hz
  let f := fun t => tx (t * z 0) (sp z)
  have hc : Continuous f :=
    (txCLE 3).continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)
  have h : MapsTo f (Ioo (0 : ℝ) 1) wedge := by
    intro t ht
    change |tx _ _ 0| < rad (sp (tx _ _))
    rw [tx_zero, sp_tx, abs_mul, abs_of_pos ht.1]
    exact (mul_le_mul_of_nonneg_left hz.1 ht.1.le).trans_lt (mul_lt_of_lt_one_left hz.2 ht.2)
  have hm : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one
  simpa [f] using h.closure hc hm

lemma wedge_smul {z} (hz : z ∈ wedge) {d : ℝ} (hd : 0 < d) : d • z ∈ wedge := by
  change |d * z 0| < rad (d • sp z)
  rw [rad_smul, abs_mul, abs_of_pos hd]
  exact mul_lt_mul_of_pos_left hz hd

lemma closedWedge_smul {z} (hz : z ∈ closedWedge) {d : ℝ} (hd : 0 < d) :
    d • z ∈ closedWedge := by
  change |d * z 0| ≤ rad (d • sp z) ∧ 0 < rad (d • sp z)
  rw [rad_smul, abs_mul, abs_of_pos hd]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 hd.le, mul_pos hd hz.2⟩

lemma pad_zero_left (A : Mat 3 3) (j : Fin 4) : pad A 0 j = 0 := rfl

lemma pad_zero_right (A : Mat 3 3) (i : Fin 4) : pad A i 0 = 0 := by
  cases i using Fin.cases <;> rfl

lemma pad_succ (A : Mat 3 3) (i j : Fin 3) : pad A i.succ j.succ = A i j := by
  simp [pad]

lemma pad_symm {A : Mat 3 3} (h : A.IsSymm) : (pad A).IsSymm := by
  ext i j
  change pad A j i = pad A i j
  cases i using Fin.cases
  · rw [pad_zero_left, pad_zero_right]
  cases j using Fin.cases
  · rw [pad_zero_left, pad_zero_right]
  rw [pad_succ, pad_succ]
  exact h.apply _ _

/-- Embed in spatial slots, as a continuous linear map. -/
def padCLM : (Mat 3 3) →L[ℝ] (Mat 4 4) :=
  LinearMap.toContinuousLinearMap {
    toFun := pad
    map_add' := by
      intros
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Matrix.add_apply, pad_zero_left, pad_zero_right, add_zero, pad_succ]
    map_smul' := by
      intros
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [RingHom.id_apply, Matrix.smul_apply, pad_zero_left,
          pad_zero_right, smul_zero, pad_succ]
  }

lemma padCLM_apply (A : Mat 3 3) : padCLM A = pad A := rfl

lemma sail_symm (B : V 3 → Mat 3 3) (z : V 4) : (sail B z).IsSymm := by
  apply pad_symm
  apply Matrix.IsSymm.smul
  simp [Matrix.IsSymm, add_comm]

lemma sail_zero_left (B : V 3 → Mat 3 3) (z : V 4) (j : Fin 4) : sail B z 0 j = 0 :=
  pad_zero_left _ _

lemma sail_zero_right (B : V 3 → Mat 3 3) (z : V 4) (i : Fin 4) : sail B z i 0 = 0 :=
  pad_zero_right _ _

lemma tt_zero (k) : TT k 0 where
  cd _ _ := contDiffAt_const
  symm _ _ := Matrix.isSymm_zero
  trace _ _ := Matrix.trace_zero _ _
  tangent _ _ := Matrix.zero_mulVec _

namespace TT

variable {B T : V 3 → Mat 3 3} {k : ℕ∞ω}

lemma of_le (h : TT k B) {j} (hj : j ≤ k) : TT j B :=
  { h with cd := fun n hn => (h.cd n hn).of_le hj }

lemma lower (h : TT ∞ B) : TT 5000 B :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

lemma add (h : TT k B) (ht : TT k T) : TT k (B + T) where
  cd n hn := (h.cd n hn).add (ht.cd n hn)
  symm n hn := (h.symm n hn).add (ht.symm n hn)
  trace n hn := by rw [Pi.add_apply, Matrix.trace_add, h.trace n hn, ht.trace n hn, add_zero]
  tangent n hn := by rw [Pi.add_apply, Matrix.add_mulVec, h.tangent n hn, ht.tangent n hn, add_zero]

lemma neg (h : TT k B) : TT k (-B) where
  cd n hn := (h.cd n hn).neg
  symm n hn := (h.symm n hn).neg
  trace n hn := by rw [Pi.neg_apply, Matrix.trace_neg, h.trace n hn, neg_zero]
  tangent n hn := by rw [Pi.neg_apply, Matrix.neg_mulVec, h.tangent n hn, neg_zero]

lemma sub (h : TT k B) (ht : TT k T) : TT k (B - T) := by
  rw [sub_eq_add_neg]
  exact h.add ht.neg

end TT

end Plane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
