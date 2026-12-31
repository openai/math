module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Bending
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Physical units and ray geometry

Fixed-field formulas re-used across both sides of the listening
argument (high-frequency and fixed). We need the velocity using
the physical metric (`tangent`) alongside the coordinate-time ray
field `ray`. Among other things, express the phase variation
equation in physical units (`Dark.Reads.scan`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER
open scoped Accelerate FastAdditive

abbrev ST := X 4

def size (x : ST) := Real.exp (2 * logScale x)

abbrev phys (w : TenF) := tensor (physical logScale w)

lemma log_reg {x : ST} {k : ℕ∞} : CAt k logScale x :=
  (contDiffAt_apply _ _ _ _).neg

lemma size_reg {x : ST} : CAt ⊤ size x :=
  (contDiffAt_const.mul log_reg).exp

lemma size_ne {x : ST} : size x ≠ 0 := Real.exp_ne_zero _

lemma phys_eq (w : TenF) (x) : phys w x = size x • tensor w x := rfl

lemma phys_inv (g : TenF) (x) : (phys g x).inv = (size x)⁻¹ • (tensor g x).inv := Mat.inv_smul ..

variable {u : Dark} {z : Z} {x : ST}

lemma phys_metric {g : TenF} (ht : TemporalAt ⊤ (tensor g) x) :
    MetricAt ⊤ (phys g) x :=
  physical_metricAt (cAt_tensor_iff.mp ht.smooth) ht.temporal.lorentz.det log_reg

lemma Dark.Reads.near (h : u.Reads z) : ∀ᶠ p in 𝓝 z, u.Reads p := by
  filter_upwards [continuousAt_fst.eventually h.temporal.eventually_nhds,
    continuousAt_snd.eventually_ne h.nonzero, continuousAt_fst.eventually h.field.near,
    h.transform.near, h.eqn.near] with _ a b c d e using ⟨a, b, c, d, e⟩

abbrev leaf (a b : Fin 4) : Ten ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.proj s(a, b)

/-! ## Velocity and phase equation -/

def hamilton (G : ST → Mat 4) (z : Z) := Ray.ham (G z.1) 0 z.2

abbrev hx (i : Fin 4) : Fin 4 ⊕ Fin 3 := .inl i

lemma ham_reg {G : ST → Mat 4} (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) :
    CAt ⊤ (hamilton G) z := by
  simpa [timeQ] using! (timeQ_reg hg hn).neg

theorem ray_coords {G : ST → Mat 4} (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) (j : Fin 3) :
    (z.ray G).1 j.succ = pd (vp j) (hamilton G) z ∧
      (z.ray G).2 j = -pd (hx j.succ) (hamilton G) z := by
  have h (i : Fin 3 ⊕ Fin 3) := pd_spacePhase i ((ham_reg hg hn).diff le_top)
  exact ⟨h (.inr j), congrArg Neg.neg (h (.inl j))⟩

theorem ray_apply {G : ST → Mat 4} (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Z → F) :
    fderiv ℝ f z (z.ray G) = pd (hx 0) f z + ∑ j : Fin 3,
      (pd (vp j) (hamilton G) z • pd (hx j.succ) f z -
       pd (hx j.succ) (hamilton G) z • pd (vp j) f z) := by
  rw [fderiv_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_succ]
  have hz : (z.ray G).1 0 = 1 := rfl
  simp [ray_coords hg hn, hz, sub_eq_add_neg, Finset.sum_add_distrib, add_assoc]

/-- Velocity with physical normalization. -/
def tangent (g : TenF) (z : Z) := (phys g z.1).inv.mv (z.q (tensor g))

lemma tangent_eq (g : TenF) (z : Z) :
    tangent g z = (size z.1)⁻¹ • z.l (tensor g) := by
  rw [tangent, phys_inv, Mat.smul_mv]; rfl

lemma l_pos {G : ST → Mat 4} (hg : Temporal (G z.1)) (hn : z.2 ≠ 0) : 0 < z.l G 0 :=
  Ray.vel_pos hg ((Ray.radicand_zero_pos hg).mpr hn)

lemma tangent_pos {g : TenF} (hg : Temporal (tensor g z.1)) (hn : z.2 ≠ 0) :
    0 < tangent g z 0 := by
  rw [tangent_eq]
  exact mul_pos (inv_pos.mpr (Real.exp_pos _)) (l_pos hg hn)

lemma tangent_reg {g : TenF} (hg : TemporalAt ⊤ (tensor g) z.1) (hn : z.2 ≠ 0) :
    CAt ⊤ (tangent g) z := by
  rw [show tangent g = _ from funext (tangent_eq g)]
  refine ((size_reg.inv size_ne).comp z contDiffAt_fst).smul ?_
  have h : CAt ⊤ (fun z : Z => (tensor g z.1, (0 : ℝ), z.2)) z :=
    (hg.smooth.comp z contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  exact (Ray.vel_reg hg.temporal ((Ray.radicand_zero_pos hg.temporal).mpr hn)).comp z h

lemma q_phys_null {g : TenF} (hg : Temporal (tensor g z.1)) (hn : z.2 ≠ 0) :
    (phys g z.1).inv.bil (z.q (tensor g)) (z.q (tensor g)) = 0 := by
  rw [phys_inv, Mat.smul_bil, Z.q, Ray.inv_bil_cov hg ((Ray.radicand_zero_pos hg).mpr hn).le,
    neg_zero, smul_zero]

lemma tangent_ray {g : TenF} (hg : TemporalAt ⊤ (tensor g) z.1) (hn : z.2 ≠ 0) :
    tangent g z 0 • (z.ray (tensor g)).1 = tangent g z := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  induction i using Fin.cases with
  | zero => exact mul_one _
  | succ j =>
    have e := timeQ_vp hg hn j
    rw [show timeQ (tensor g) = fun w => -hamilton (tensor g) w from rfl, pd_neg,
      neg_inj, Ray.speed, Ray.clock_eq hg.temporal] at e
    rw [(ray_coords hg hn j).1, e, tangent_eq]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Z.l,
      mul_inv_cancel_left₀ (Ray.vel_pos hg.temporal ((Ray.radicand_zero_pos hg.temporal).mpr hn)).ne']
    rfl

/-! ## Vertical momentum geometry -/

lemma Z.tail_q {G : ST → Mat 4} : X.tail (z.q G) = z.2 := rfl

structure Venue (u : Dark) (z : Z) : Prop where
  temporal : TemporalAt ⊤ u.G z.1
  nz : z.2 ≠ 0

lemma Dark.Reads.venue (h : u.Reads z) : Venue u z := ⟨h.temporal.self_of_nhds, h.nonzero⟩

lemma Dark.Reads.near_venue (h : u.Reads z) : ∀ᶠ y in 𝓝 z, Venue u y :=
  h.near.mono fun _ g => g.venue

namespace Venue
variable (h : Venue u z)
include h

lemma sym : (phys u.g z.1).inv.Symm := (phys_metric h.temporal).symm.self_of_nhds.inv

lemma q_reg : CAt ⊤ (Z.q u.G) z := headQ_reg (timeQ_reg h.temporal h.nz)

lemma q_null : z.q u.G ⬝ᵥ tangent u.g z = 0 := by
  simpa only [Mat.bil_eq_dot] using! q_phys_null h.temporal.temporal h.nz

lemma t_reg : CAt ⊤ (tangent u.g) z := tangent_reg h.temporal h.nz

lemma t_pos : 0 < tangent u.g z 0 := tangent_pos h.temporal.temporal h.nz

variable {r : ST}

/-- The shell graph carries `X.tail r` to r itself for a tangent vector r,
using the Hamiltonian velocity formula `ray_coords`. -/
lemma cov_diff (a : r ⬝ᵥ tangent u.g z = 0) :
    fderiv ℝ (Ray.cov (u.G z.1) 0) z.2 (X.tail r) = r := by
  have hz : (z.ray u.G).1 0 = 1 := rfl
  rw [← tangent_ray h.temporal h.nz, dotProduct_smul, smul_eq_mul, mul_eq_zero] at a
  have e := a.resolve_left h.t_pos.ne'
  rw [X.dot_tail, hz, mul_one] at e
  refine (fderiv_right (h.q_reg.diff le_top) _).trans ?_
  change fderiv ℝ (fun p => X.cons ((-hamilton u.G) p) p.2) z _ = _
  rw [X.fderiv_cons ((ham_reg h.temporal h.nz).diff le_top).neg differentiableAt_snd,
    fderiv_snd, fderiv_neg, neg_apply, fderiv_eq_sum]
  have b : X.cons (-(X.tail r ⬝ᵥ (z.ray u.G).1.tail)) (X.tail r) = r :=
    (congrArg (X.cons · (X.tail r)) (eq_neg_of_add_eq_zero_left e).symm).trans (X.cons_tail r)
  simpa [Fintype.sum_sum_type, ← (ray_coords h.temporal h.nz _).1, dotProduct] using! b

lemma fiber_dot (a : r ⬝ᵥ tangent u.g z = 0) (v : ST) :
    fderiv ℝ (fun p => Ray.cov (u.G z.1) 0 p ⬝ᵥ v) z.2 (X.tail r) = r ⬝ᵥ v := by
  have d : DifferentiableAt ℝ (Ray.cov (u.G z.1) 0) z.2 :=
    (h.q_reg.diff le_top).comp z.2 (f := fun p => (z.1, p))
      ((differentiableAt_const _).prodMk differentiableAt_id)
  rw [fderiv_dot d (differentiableAt_const _), h.cov_diff a]
  simp

lemma qX_euler {v : VecF} (d : DifferentiableAt ℝ (qX u.g v) z) :
    euler (qX u.g v) z = qX u.g v z := by
  rw [euler, ← fderiv_right d]
  exact h.fiber_dot h.q_null (v z.1)

end Venue

lemma Dark.Reads.scan (h : u.Reads z) :
    WEq (fun p => 2 * tangent u.g p 0 * D u.g u.y p)
      (fun p => (phys u.w p.1).bil (tangent u.g p) (tangent u.g p)) z := by
  have k := h.eqn.smul (a := fun p => 2 * tangent u.g p 0) (h.near_venue.mono fun _ t =>
    contDiffAt_const.mul (contDiffAt_pi.mp t.t_reg 0))
  refine k.trans (k.right.eq (h.near_venue.mono fun p t _ => ?_))
  rw [phys_eq, tangent_eq, Mat.smul_bil, Mat.bil_smul_left, Mat.bil_smul_right]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, varH]
  field_simp [size_ne, (l_pos t.temporal.temporal t.nz).ne']

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
