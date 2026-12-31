module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariation
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Cv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcJetOp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SpaceMemo

/-!
# Variation and comparison of marks

Instead of choosing Poincaré eigenspaces separately in each variation,
we differentiate the full periodic squad system. The rates are adjoined to
the state with zero derivative. The boundary operator comprises four
normalizing tests and the squad endpoint discrepancy. Its linearization
after shooting is invertible:

* the period spectrum is simple (`MarkAPI`), so variation in κ
  (driving the radial eigenmode) or a slow exponent (driving its
  eigenmode) is detected by a failure to close up;
* indeed for *unnormalized* closed homogeneous solutions we first kill
  δκ by this argument; then scale away δphase, an exact symmetry;
  then kill variations in spin and slow exponents;
* the remaining freedom is removed by normalization.

This gives both a prescribed linear response by shooting, and nearby
marks by ordinary finite-dimensional IFT in jet-convergent version. The
response identifies secant limits of rate changes even between two
perturbations. We prove a short stability principle for the forced
linearized system: if bounded rescalings pass to the correct equation,
then one has convergence unconditionally. Subtract a limiting linear
response, normalize by the largest norm (in case of failure), then get
a homogeneous closed solution in the limit, hence zero.

**Organization**
1. Linear two-point problem, stability (`Regular.stable`).
2. Nondegeneracy of the marked problem (`kernel`, `regular`).
3. Linear response and its properties (`response_spec`, `response_v_unique`,
   `forcing_path`, `linRates_add`, `linRates_smul`).
4. Nonlinear shooting, existence and uniqueness (`exists_mark_near`,
   `MarkNear.unique`).
5. Stability for responses and secants (`MarkNear.linRates_cv`,
   `MarkNear.secant`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open scoped Accelerate FastAdditive SpaceMemo

-- Instance search shortcuts for the squad and shooting spaces.

namespace SquadMemo
@[expose] public section
memo_space Squad
memo_space (Rates × Squad)
end
end SquadMemo
open scoped SquadMemo

open Ray Set _root_.Filter Topology

-- begin internal

namespace Shoot

/-! ## 1. Regular linear two-point problems

Interval `[0,L]`, linear field R, linear boundary operator B sending a pair to a
single state. Regular exactly when (coefficients are good and) the shooting problem
is invertible. Thus boundary constraints and forcing give the solution, with continuous
dependence; we give direct compactness arguments for the latter as needed below. -/

section LinearBVP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : ℝ} {R : ℝ → E →L[ℝ] E} {B : E × E →L[ℝ] E}

/-- Path, its derivative, homogeneous boundary condition; without specifying the ODE. -/
def Trial (L : ℝ) (B : E × E →L[ℝ] E) (v d : ℝ → E) :=
  (∀ t ∈ Icc 0 L, HasDerivWithinAt v (d t) (Icc 0 L) t) ∧
    B (v 0, v L) = 0

theorem Trial.smul {v d} (h : Trial L B v d) (c : ℝ) :
    Trial L B (c • v) (c • d) := by
  refine ⟨fun _ ht => (h.1 _ ht).const_smul _, ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, ← Prod.smul_mk, map_smul, h.2, smul_zero]

theorem Trial.sub {v d w e} (h : Trial L B v d) (k : Trial L B w e) :
    Trial L B (v-w) (d-e) := by
  refine ⟨fun _ ht => (h.1 _ ht).sub (k.1 _ ht), ?_⟩
  change B ((v 0, v L) - (w 0, w L)) = _
  rw [map_sub, h.2, k.2, sub_self]

def test (L : ℝ) (R : ℝ → E →L[ℝ] E) (B : E × E →L[ℝ] E) : E →L[ℝ] E :=
  B.comp ((ContinuousLinearMap.id _ _).prod (Ode.prop R 0 L))

structure Regular (L : ℝ) (R : ℝ → E →L[ℝ] E) (B : E × E →L[ℝ] E) : Prop where
  pos : 0 < L
  coeff : ∀ s t, Ode.Coeff R s t
  bijective : Function.Bijective (test L R B)

namespace Regular

variable (reg : Regular L R B)
include reg

theorem solve [CompleteSpace E] {q : ℝ → E} (hq : Continuous q) :
    ∃ w, Trial L B w (fun t => R t (w t) + q t) := by
  let j t := ∫ u in (0 : ℝ)..t, Ode.prop R u t (q u)
  obtain ⟨x, hx⟩ := reg.bijective.surjective (-B (0, j L))
  refine ⟨fun t => Ode.prop R 0 t x + j t, ?_, ?_⟩
  · rw [← uIcc_of_le reg.pos.le]
    exact (reg.coeff 0 L).duhamel_hasDerivWithinAt hq.continuousOn x
  · have e : j 0 = 0 := intervalIntegral.integral_same
    dsimp only
    rw [e, Ode.prop_self, ContinuousLinearMap.id_apply, ← Prod.mk_add_mk, map_add]
    exact add_eq_zero_iff_eq_neg.mpr hx

end Regular

theorem cv_diff_zero
    (pos : 0 < L) (v d : ℋ (ℝ → E))
    (hd : Ev (∀ t ∈ Icc 0 L, HasDerivWithinAt v (d t) (Icc 0 L) t))
    (small : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Cv (d t) 0)
    (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 L)) :
    Cv (v t - v 0) 0 := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b, hp, hb⟩ := exists_between (div_pos hε pos)
  have h : Ev (∀ s ∈ Icc 0 L, ‖d s‖ ≤ b) :=
    Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs =>
      (show Ev (‖d s‖ < b) from
        (small s hs).norm.eventually_lt tendsto_const_nhds (by rwa [norm_zero])).mono le_of_lt
  change Ev (dist (v t - v 0) 0 < ε)
  evt [hd, h, ht]
  rw [dist_zero_right]
  have le := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd h (left_mem_Icc.mpr pos.le) ht
  rw [sub_zero, Real.norm_of_nonneg ht.1] at le
  exact le.trans_lt ((mul_le_mul_of_nonneg_left ht.2 hp.le).trans_lt ((lt_div_iff₀ pos).mp hb))

/-- Convergence with infinitesimal equation defect and converging initial datum.
Proof: transport v(s) to the desired observation time t; there it is almost
constant as s varies. -/
theorem propagate [CompleteSpace E] (coeff : ∀ s t, Ode.Coeff R s t)
    (pos : 0 < L) {v d : ℋ (ℝ → E)}
    (hd : Ev (∀ t ∈ Icc 0 L, HasDerivWithinAt v (d t) (Icc 0 L) t))
    (small : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Cv (d t - R t (v t)) 0)
    {x} (hx : Cv (v 0) x)
    (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 L)) (u) (ct : Cv t u) :
    Cv (v t) (Ode.prop R 0 u x) := by
  let P := Ode.prop R
  have b {s : ℋ ℝ} {r : ℝ} (cs : Cv s r) : Cv (P s t) (P r u) :=
    Cv.post (cs.prodMk_nhds ct) (coeff r u).continuousAt
  let w : ℋ (ℝ → E) := fun s => P s t (v s)
  have n : Cv (w t - w 0) 0 := by
    refine cv_diff_zero pos w (fun s => P s t (d s - R s (v s))) ?_ ?_ t ht
    · evt [hd]
      intro s hs
      have h := (coeff s t).hasDerivAt_left.hasDerivWithinAt.clm_apply
        (hd s hs)
      rw [map_sub, sub_eq_add_neg, add_comm]
      exact h
    · intro s hs
      obtain ⟨r, _, cr⟩ := exists_cv_mem isCompact_Icc hs
      simpa only [map_zero] using! (b cr).clm_apply (small s hs)
  have cw : Cv (w t) (P 0 u x) := by
    have c0 : Cv (w 0) (P 0 u x) := (b cv_const).clm_apply hx
    simpa only [sub_add_cancel, zero_add] using! n.add c0
  simpa only [w, P, Ode.prop_self, ContinuousLinearMap.id_apply] using cw

namespace Regular

variable (reg : Regular L R B)
include reg

theorem coeff_cv {t : ℋ ℝ} {s} (ct : Cv t s) : Cv (R t) (R s) :=
  ct.post (reg.coeff s s s left_mem_uIcc).continuousAt

/-- For infinitesimal equation defect and limited initial value, a trial has a
limiting homogeneous solution (by propagation), hence vanishes in the limit. -/
theorem vanish [CompleteSpace E] {v d : ℋ (ℝ → E)} (hd : Ev (Trial L B v d))
    (small : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Cv (d t - R t (v t)) 0)
    (bd : ∃ x, Cv (v 0) x) :
    ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → Cv (v t) 0 := by
  obtain ⟨x, hx⟩ := bd
  have prop := propagate reg.coeff reg.pos (hd.mono fun h => h.1) small hx
  have hL := prop L (Ev.const_iff.mpr (right_mem_Icc.mpr reg.pos.le)) L cv_const
  have test0 : test L R B x = 0 := by
    have c : Cv (B (v 0, v L)) (test L R B x) :=
      Cv.post (hx.prodMk_nhds hL) B.continuous.continuousAt
    have z := c.congr_ev (y := 0) (hd.mono fun h => h.2)
    exact tendsto_nhds_unique z cv_const
  have z : x = 0 := reg.bijective.injective (by rw [map_zero]; exact test0)
  intro t ht
  obtain ⟨u, _, cu⟩ := exists_cv_mem isCompact_Icc ht
  simpa only [z, map_zero] using prop t ht u cu

variable [ProperSpace E]

/-- Blow-up alternative. No initial bound, but assume that all limited rescalings
which take limited values have derivatives consistent with the linear system.
Then we must again have vanishing (requested just at time 0). -/
theorem normalized {v d : ℋ (ℝ → E)} (hd : Ev (Trial L B v d))
    (small : ∀ (t : ℋ ℝ), Ev (t ∈ Icc 0 L) → ∀ s, Cv t s →
      ∀ (c : ℋ ℝ) a, Cv c a → ∀ x, Cv (c • v t) x →
      Cv (c • d t) (R s x)) :
    Cv (v 0) 0 := by
  have hex : Ev (∃ r ∈ Icc 0 L, IsMaxOn (fun t => ‖v t‖) (Icc 0 L) r) := by
    evt [hd]
    exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr reg.pos.le)
      (fun _ ht => (hd.1 _ ht).continuousWithinAt.norm)
  obtain ⟨r, hr⟩ := Ev.exists_iff.mp hex
  have mem : Ev ((0 : ℝ) ∈ Icc 0 L) := Ev.const_iff.mpr (left_mem_Icc.mpr reg.pos.le)
  have max (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 L)) : ordinary.Dom (v t) ‖v r‖ := .of_le (by
    evt [hr, ht]
    exact (hr.2 ht).trans (le_abs_self _))
  apply (max _ mem).cv_zero
  rw [cv_zero_iff]
  intro big
  simp only [norm_norm] at big
  let c : ℋ ℝ := ‖v r‖⁻¹
  have one : Ev ((1 : ℝ) ≠ 0) := Ev.const_iff.mpr one_ne_zero
  have unit : Ev (c * ‖v r‖ = 1) := (big.ne_of_ne one).mono fun h => inv_mul_cancel₀ h
  have hc : ordinary.Dom c 1 := by simpa only [inv_one] using big.inv_real one
  obtain ⟨a, ca⟩ := hc.exists_cv
  have bd (t : ℋ ℝ) (ht : Ev (t ∈ Icc 0 L)) : ∃ x, Cv (c • v t) x :=
    ((Gauge.Dom.refl.smul (max _ ht)).congr_right unit).exists_cv
  have van := reg.vanish (v := c • v) (d := c • d) (hd.mono fun h => h.smul _)
    (fun t ht => by
      obtain ⟨s, _, hs⟩ := exists_cv_mem isCompact_Icc ht
      obtain ⟨x, hx⟩ := bd t ht
      have cv := (small t ht s hs c a ca x hx).sub ((reg.coeff_cv hs).clm_apply hx)
      rw [sub_self] at cv
      exact cv)
    (bd _ mem)
  apply (cv_zero_iff.mp (van r (hr.mono And.left)))
  apply Gauge.Dom.of_le
  evt [unit]
  have hp : 0 ≤ c := inv_nonneg.mpr (norm_nonneg _)
  rw [abs_norm, norm_one, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hp, unit]

/-- Stability principle. Target forced linear solution w and trials v (with derivatives d).
Require only consistency with the equation: `c * v` has a derivative behaving like
`R(c*v) + c*q` at every scale at which c and that value are limited. Then we have
convergence to w at the initial time. -/
theorem stable (q : ℝ → E) (hq : Continuous q)
    {w : ℝ → E} (k : Trial L B w (fun t => R t (w t) + q t))
    (v d : ℋ (ℝ → E)) (hd : Ev (Trial L B v d))
    (cv : ∀ t : ℋ ℝ, Ev (t ∈ Icc 0 L) → ∀ s, Cv t s → ∀ (c : ℋ ℝ) a, Cv c a →
      ∀ x, Cv (c • v t) x → Cv (c • d t) (R s x + a • q s)) :
    Cv (v 0) (w 0) := by
  let d₀ t := R t (w t) + q t
  suffices Cv (v 0 - w 0) 0 by
    simpa only [sub_add_cancel, zero_add] using! this.add_const (w 0)
  refine reg.normalized (v := v - w) (d := d - d₀) (hd.mono fun h => h.sub k) ?_
  intro t ht s cs c a ca x cx
  have ks := (k.1 s (cs.mem_closed isClosed_Icc ht)).continuousWithinAt
  have kw : Cv (w t) (w s) := ks.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cs, ht⟩)
  have y : Cv (c • v t) (x + a • w s) := by
    simpa only [Pi.sub_apply, smul_sub, sub_add_cancel] using! cx.add (ca.smul kw)
  have cd : Cv (d₀ t) (R s (w s) + q s) :=
    ((reg.coeff_cv cs).clm_apply kw).add (cs.post hq.continuousAt)
  have cd' := (cv t ht s cs c a ca _ y).sub (ca.smul cd)
  rw [map_add, map_smul, smul_add, add_sub_add_right_eq_sub, add_sub_cancel_right] at cd'
  simp only [Pi.sub_apply, smul_sub]
  exact cd'

end Regular
end LinearBVP

/-! ## 2. Regularity at a mark -/

abbrev State := Rates × Squad

def pair (m : Mark) (t : ℝ) : State := (m.v, m.a t)

def sq (g : GField) (t : ℝ) (x : State) : Squad :=
  Squad.field g x.1 t x.2

/-- Rates are frozen parameters, carried as part of the state. -/
def rhs (g : GField) (t : ℝ) (x : State) : State :=
  (0, sq g t x)

/-- Homogeneous linearized field. -/
def A (g : GField) (m : Mark) (t : ℝ) : State →L[ℝ] State :=
  (0 : State →L[ℝ] Rates).prod (Squad.lin g m t)

theorem apply_A (g : GField) (m : Mark) (t : ℝ) (x) :
    A g m t x = (0, Squad.lin g m t x) := rfl

variable {g : GField} {m d : Mark} {L : ℝ} (mark : IsMark g L m)
    (dom : MarkDomain g L)

section Boundary

def readout (a : Squad) : Rates :=
  ![a.1.2 0, (a.2.1 0).1 1, (a.2.1 1).1 2, a.2.2]

theorem readout_eq {a : Squad} {v : Rates} :
    readout a = v ↔ a.1.2 0 = v.κ ∧ (∀ i, (a.2.1 i).1 i.succ = v.b i) ∧ a.2.2 = v.ω := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun i => by fin_cases i <;> rfl, rfl⟩
  · rintro ⟨x, y, z⟩
    refine Rates.ext x ?_ z
    funext i
    fin_cases i
    · exact y 0
    · exact y 1

/-- Boundary tests: read the four normalizations at the start and compare
final vs initial squad. -/
def boundary : (State × State) →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (readout p.1.2, p.2.2 - p.1.2)
      map_add' := fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (add_sub_add_comm ..)
      map_smul' := fun _ _ => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (smul_sub ..).symm }

theorem boundary_eq {x y : State} {v : Rates} :
    boundary (x, y) = (v, 0) ↔ readout x.2 = v ∧ y.2 = x.2 :=
  Prod.ext_iff.trans (and_congr_right' sub_eq_zero)

theorem boundary_zero {x y : State} :
    boundary (x, y) = 0 ↔ readout x.2 = 0 ∧ y.2 = x.2 :=
  boundary_eq (v := 0)

def target : State := (![-1, 1, 1, 0], 0)

theorem readout_target {a : Squad} :
    readout a = target.1 ↔ a.1.2 0 = -1 ∧ (∀ i, (a.2.1 i).1 i.succ = 1) ∧ a.2.2 = 0 := by
  have b : target.1.b = fun _ => 1 := funext fun i => by fin_cases i <;> rfl
  exact readout_eq.trans (by rw [b]; rfl)

include mark in
theorem mark_boundary : boundary (pair m 0, pair m L) = target :=
  boundary_eq.mpr ⟨readout_target.mpr ⟨mark.norm_z, mark.norm_slow, mark.norm_angle⟩,
    mark.periodic.eq⟩

theorem response_boundary {q} (r : Response g L m q d) :
    boundary (pair d 0, pair d L) = 0 :=
  boundary_zero.mpr ⟨readout_eq.mpr ⟨r.norm_z, r.norm_slow, r.norm_angle⟩, r.ends⟩

end Boundary

include mark dom

omit dom in
theorem pair_deriv (t) :
    HasDerivAt (pair m) (rhs g t (pair m t)) t :=
  (hasDerivAt_const t m.v).prodMk (mark.deriv t)

theorem mark_good (t) : TemporalAt 3 g (m.x t) := dom.good _ (mark.mem t)

theorem mark_good₂ (t) : TemporalAt 2 g (m.x t) :=
  (mark_good mark dom t).of_le (by decide)

theorem sq_reg (t) :
    CAt 1 (Function.uncurry (sq g)) (t, pair m t) := by
  have ht := mark_good mark dom t
  exact Squad.field_cAt ht.smooth ht.temporal (mark.neg t).ne m.v

theorem rhs_reg (t) :
    CAt 1 (Function.uncurry (rhs g)) (t, pair m t) :=
  contDiffAt_const.prodMk (sq_reg mark dom t)

theorem sq_diff (t) : DifferentiableAt ℝ (sq g t) (pair m t) :=
  (sq_reg mark dom t).right.diff1

theorem A_eq (t) : A g m t = fderiv ℝ (rhs g t) (pair m t) :=
  ((hasFDerivAt_const 0 _).prodMk (sq_diff mark dom t).hasFDerivAt).fderiv.symm

theorem coeff (s t) : Ode.Coeff (A g m) s t := by
  have hc : ContDiff ℝ 0 (pair m) :=
    contDiff_zero.mpr (continuous_const.prodMk mark.continuous)
  rw [funext (A_eq mark dom)]
  intro u _
  exact (rhs_reg mark dom u).fderiv hc.contDiffAt (by decide)

/-! ### Triangular structure -/

def tangent (g : GField) (m : Mark) (t : ℝ) :=
  fderiv ℝ (drive g m.v.κ t) (m.z t)

theorem sq_line (t v a) :
    HasDerivAt (fun s : ℝ =>
      Squad.field g (m.v + s • v) t (m.a t + s • a)) (Squad.lin g m t (v, a)) 0 :=
  (sq_diff mark dom t).along_line (v, a)

theorem lin_z (t v a) :
    (Squad.lin g m t (v, a)).1 =
      tangent g m t a.1 +
        v.κ • radialMap (m.z t) := by
  let z (s : ℝ) := m.z t + s • a.1
  have d := (sq_line mark dom t v a).fst_val
  change HasDerivAt (fun s => drive g (m.v.κ + s * v.κ) t (z s)) _ _ at d
  have eq (s) : drive g (m.v.κ + s * v.κ) t (z s) =
      drive g m.v.κ t (z s) + (s * v.κ) • radialMap (z s) := by
    rw [drive_eq_rhs, drive_eq_rhs, add_smul, add_assoc]
  have dr : DifferentiableAt ℝ (drive g m.v.κ t) (m.z t) :=
    drive_diff (mark_good₂ mark dom t) (mark.ne t) _
  have dz : HasDerivAt (fun s => radialMap (z s)) (radialMap a.1) 0 :=
    radialMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_affine ..)
  rw [funext eq] at d
  have h := d.unique ((dr.along_line a.1).add
    (((hasDerivAt_id' (0 : ℝ)).mul_const v.κ).smul dz))
  simpa only [z, zero_mul, one_mul, zero_smul, add_zero, zero_add] using! h

/-- Once κ and ray variations vanish, the remaining components decouple. -/
theorem lin_aux {v : Rates} {a : Squad} (hv : v.κ = 0) (ha : a.1 = 0) (t) :
    (∀ i, (Squad.lin g m t (v, a)).2.1 i =
      tangent g m t (a.2.1 i) -
        (m.v.b i • a.2.1 i + v.b i • m.slow i t)) ∧
    (Squad.lin g m t (v, a)).2.2 = -v.ω := by
  have eq (s : ℝ) : (m.v + s • v).κ = m.v.κ := by
    change m.v.κ + s * v.κ = _
    rw [hv, mul_zero, add_zero]
  have d := (sq_line mark dom t v a).snd_val
  simp only [Squad.field, eq, Prod.fst_add, Prod.smul_fst, ha,
    smul_zero, add_zero] at d
  constructor
  · intro i
    let M := tangent g m t
    have hd := hasDerivAt_pi.mp d.fst_val i
    have dx := hasDerivAt_affine (m.slow i t) (a.2.1 i) 0
    have dy := hasDerivAt_affine (m.v.b i) (v.b i) 0
    have e := hd.unique ((M.hasFDerivAt.comp_hasDerivAt 0 dx).sub (dy.smul dx))
    simpa only [zero_smul, add_zero] using! e
  · exact d.snd_val.unique ((hasDerivAt_affine m.v.ω v.ω 0).const_sub _)

/-- Generator of the joint radial symmetry (rescaling the phase and pushing
both slow modes by dilation). -/
def radialAll : Squad →L[ℝ] Squad :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => (radialMap a.1, fun i => radialMap (a.2.1 i), 0)
      map_add' := fun _ _ => Prod.ext (map_add radialMap _ _)
        (Prod.ext (funext fun _ => map_add radialMap _ _) (add_zero _).symm)
      map_smul' := fun _ _ => Prod.ext (map_smul radialMap _ _)
        (Prod.ext (funext fun _ => map_smul radialMap _ _) (smul_zero _).symm) }

omit mark dom in
theorem radialAll_eq (s : ℝ) (a : Squad) :
    a + s • radialAll a =
      (dil (1+s) a.1, fun i => dil (1+s) (a.2.1 i), a.2.2) := by
  have e (x) : x + s • radialMap x = dil (1+s) x := by
    rw [radialMap_eq, dil, Prod.smul_mk, smul_zero, add_smul, one_smul]
    exact Prod.ext (add_zero _) rfl
  refine Prod.ext (e _) (Prod.ext (funext fun _ => e _) ?_)
  change a.2.2 + s • (0 : ℝ) = a.2.2
  rw [smul_zero, add_zero]

/-- Varying by pure radial symmetry solves the linearization with no rate change. -/
theorem radialAll_sol (t) :
    HasDerivAt (fun u => radialAll (m.a u))
      (Squad.lin g m t (0, radialAll (m.a t))) t := by
  suffices Squad.lin g m t (0, radialAll (m.a t)) =
      radialAll (Squad.field g m.v t (m.a t)) by
    rw [this]
    exact radialAll.hasFDerivAt.comp_hasDerivAt t (mark.deriv t)
  apply (sq_line mark dom t _ _).unique
  apply (hasDerivAt_affine (Squad.field g m.v t (m.a t)) _ 0).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with s hs
  have hp : 0 < 1+s := neg_lt_iff_pos_add'.mp hs
  rw [smul_zero, add_zero, radialAll_eq, radialAll_eq]
  simp only [Squad.field, drive_dil _ _ _ _ hp, show (m.a t).1 = m.z t by rfl,
    fderiv_drive_dil hp, spin_dil _ _ (mark.neg t).ne hp]
  simp only [← dilMap_eq, map_sub, map_smul]

/-! ### Resonance and kernel -/

theorem front_deriv (i) (t) :
    HasDerivAt (fun s => m.front s i)
      (tangent g m t (m.front t i) - m.v.low i • m.front t i) t := by
  rcases i with _|i
  · rw [Mark.front, tangent, Rates.low, zero_smul, sub_zero, radialMap_eq,
      fderiv_drive_radial (mark_good₂ mark dom t) (mark.ne t)]
    exact radialMap.hasFDerivAt.comp_hasDerivAt t (mark.deriv_z t)
  · exact mark.deriv_slow i t

omit dom in
theorem front_end (i) : m.front L i = m.front 0 i := by
  rcases i with _|i
  · exact congrArg radialMap mark.periodic_z.eq
  · exact (mark.periodic_slow i).eq

/-- Fredholm obstruction and homogeneous solution at a front exponent
(zero or either slow exponent). Subtract a secular correction from the
proposed solution z. This gives a homogeneous solution y whose monodromy
would witness a Jordan chain if c were nonzero. -/
theorem resonant (i) (c : ℝ) (z : ℝ → Phase 3) (he : z L = z 0)
    (hd : ∀ t, HasDerivAt z
      (tangent g m t (z t) - m.v.low i • z t + c • m.front t i) t) :
    c = 0 ∧ ∃ r : ℝ, ∀ t, z t = r • m.front t i := by
  let y t := z t - (c*t) • m.front t i
  have y0 : y 0 = z 0 := by simp only [y, mul_zero, zero_smul, sub_zero]
  have dy (t) : HasDerivAt y (tangent g m t (y t) - m.v.low i • y t) t := by
    have h := (hd t).sub (((hasDerivAt_id' t).const_mul c).smul
      (front_deriv mark dom i t))
    rw [mul_one, add_sub_add_right_eq_sub, smul_sub, sub_sub_sub_comm,
      smul_comm (c*t) (m.v.low i)] at h
    dsimp only [y]
    rw [map_sub, map_smul, smul_sub]
    exact h
  have S := mark.scaled dom
  have j := S.jump_floquet dy 0 L
  rw [y0, sub_zero] at j
  dsimp only [y] at j
  rw [he, front_end mark, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul] at j
  conv_lhs at j => rw [← zero_add L]
  obtain ⟨van, r, hr⟩ := mark.simple dom i j
  have zero : c = 0 := by
    simpa only [neg_eq_zero, mul_eq_zero, Real.exp_ne_zero, dom.pos.ne', false_or, or_false]
      using van
  refine ⟨zero, r, fun t => ?_⟩
  have jt := S.jump_floquet dy 0 t
  have yt : y t = z t := by simp only [y, zero, zero_mul, zero_smul, sub_zero]
  rw [yt, y0, hr, map_smul, S.jump_floquet (front_deriv mark dom i), smul_comm r] at jt
  exact smul_right_injective _ (Real.exp_ne_zero _) jt.symm

theorem rest_kernel (v : Rates) (a : ℝ → Squad)
    (hv : v.κ = 0) (ha : ∀ t, (a t).1 = 0)
    (he : a L = a 0)
    (hd : ∀ t, HasDerivAt a (Squad.lin g m t (v, a t)) t) :
    v = 0 ∧ (readout (a 0) = 0 → a 0 = 0) := by
  have modes (i : Fin 2) : -v.b i = 0 ∧
      ∃ r : ℝ, ∀ t, (a t).2.1 i = r • m.slow i t := by
    apply resonant mark dom (some i) _ (fun t => (a t).2.1 i)
    · rw [he]
    · intro t
      have h := hasDerivAt_pi.mp (hd t).snd_val.fst_val i
      rw [(lin_aux mark dom hv (ha t) t).1 i, ← sub_sub] at h
      rw [neg_smul, ← sub_eq_add_neg]
      exact h
  obtain ⟨van, _⟩ := IsMark.scalar_const (c := -v.ω) dom.pos
    (f := fun t => (a t).2.2) (by rw [he])
    (fun t => (lin_aux mark dom hv (ha t) t).2 ▸ (hd t).snd_val.snd_val)
  have eb (i) := neg_eq_zero.mp (modes i).1
  refine ⟨Rates.ext hv (funext eb) (neg_eq_zero.mp van), fun hz => ?_⟩
  obtain ⟨_, hZ, hA⟩ := readout_eq.mp hz
  refine Prod.ext (ha 0) (Prod.ext (funext fun i => ?_) hA)
  obtain ⟨r, hr⟩ := (modes i).2
  specialize hZ i
  rw [hr 0, Prod.smul_fst, Pi.smul_apply, mark.norm_slow, smul_eq_mul, mul_one] at hZ
  change (a 0).2.1 i = 0
  rw [hr 0, show r = 0 from hZ, zero_smul]

/-- Homogeneous linearized solution with equal squad endpoints: rate variations
vanish, and with homogeneous normalization the initial datum vanishes as well. -/
theorem kernel (v : Rates) (a : ℝ → Squad)
    (he : a L = a 0)
    (hd : ∀ t, HasDerivAt a (Squad.lin g m t (v, a t)) t) :
    v = 0 ∧ (readout (a 0) = 0 → a 0 = 0) := by
  obtain ⟨hv, r, hr⟩ := resonant mark dom none v.κ (fun t => (a t).1)
    (by rw [he]) (fun t => by
      rw [Rates.low, zero_smul, sub_zero]
      exact (lin_z mark dom t v (a t)) ▸ (hd t).fst_val)
  let b t := a t - r • radialAll (m.a t)
  have hb (t) : (b t).1 = 0 :=
    sub_eq_zero.mpr (hr t)

  obtain ⟨van, van'⟩ := rest_kernel mark dom v b hv hb
    (by dsimp only [b]; rw [he, mark.periodic.eq]) (fun t => by
      have eq : (v, b t) = (v, a t) - r • ((0 : Rates), radialAll (m.a t)) :=
        Prod.ext (by simp only [Prod.smul_mk, smul_zero, Prod.fst_sub, sub_zero]) rfl
      rw [eq, map_sub, map_smul]
      exact (hd t).sub ((radialAll_sol mark dom t).const_smul r))
  refine ⟨van, fun hz => ?_⟩
  have e := (readout_eq.mp hz).1
  rw [hr 0, Mark.front, radialMap_eq, Prod.smul_snd, Pi.smul_apply,
    mark.norm_z, smul_eq_mul, mul_neg_one] at e
  have eq : b 0 = a 0 := by simp only [b, neg_eq_zero.mp e, zero_smul, sub_zero]
  rw [eq] at van'
  exact van' hz

omit mark dom in
theorem frozen {w : ℝ → State} {I : Set ℝ} (hI : Convex ℝ I)
    (hd : ∀ t ∈ I, ∃ d, HasDerivWithinAt w (0, d) I t)
    {s t} (hs : s ∈ I) (ht : t ∈ I) : (w s).1 = (w t).1 := by
  have h (t) (ht : t ∈ I) : HasDerivWithinAt (fun t => (w t).1) 0 I t := by
    obtain ⟨_, dw⟩ := hd t ht
    exact (ContinuousLinearMap.fst ℝ Rates Squad).hasFDerivAt.comp_hasDerivWithinAt t dw
  have e := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) h (fun _ _ => norm_zero.le) ht hs
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at e

theorem prop_kernel {x : State} (he : (Ode.prop (A g m) 0 L x).2 = x.2) :
    x.1 = 0 ∧ (readout x.2 = 0 → x.2 = 0) := by
  let w t := Ode.prop (A g m) 0 t x
  have hw (t) : HasDerivAt w (A g m t (w t)) t :=
    (coeff mark dom 0 t).hasDerivAt_apply _
  have z : w 0 = x := by dsimp only [w]; rw [Ode.prop_self, ContinuousLinearMap.id_apply]
  rw [← z]
  apply kernel mark dom _ (fun t => (w t).2)
  · rw [z]; exact he
  · intro t
    rw [frozen (w := w) convex_univ (fun s _ => ⟨_, (hw s).hasDerivWithinAt⟩)
      (mem_univ _) (mem_univ t)]
    exact (hw t).snd_val

/-- In particular shooting is regular. -/
theorem regular : Regular L (A g m) boundary := by
  refine ⟨dom.pos, coeff mark dom, ?_⟩
  have inj : Function.Injective (test L (A g m) boundary) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨hz, he⟩ := boundary_zero.mp hx
    obtain ⟨h, h'⟩ := prop_kernel mark dom he
    exact Prod.ext h (h' hz)
  exact ⟨inj, (test L (A g m) boundary).toLinearMap.injective_iff_surjective.mp inj⟩

omit mark dom in
theorem packed {q : ℝ → Squad} {t}
    (hd : HasDerivWithinAt d.a (Squad.lin g m t (d.v, d.a t) + q t) (Icc 0 L) t) :
    HasDerivWithinAt (pair d) (A g m t (pair d t) + (0, q t)) (Icc 0 L) t := by
  rw [apply_A, Prod.mk_add_mk, add_zero]
  exact (hasDerivAt_const t d.v).hasDerivWithinAt.prodMk hd

def driveVar (g : GField) (m : Mark) (q : ℝ → Squad) (r : Mark) (t : ℝ) :=
  A g m t (pair r t) + (0, q t)

omit mark dom in
theorem trial_response {q} (r : Response g L m q d) :
    Trial L boundary (pair d) (driveVar g m q d) :=
  ⟨fun _ ht => packed (r.deriv _ ht), response_boundary r⟩

end Shoot

open Shoot

-- end internal

/-! ## 3. Linear response -/

section Linear
variable {g : GField} {m : Mark} {L : ℝ}

variable (mark : IsMark g L m) (dom : MarkDomain g L)
variable {h h₁ h₂ : GField}
include mark dom

/-- Solvability of the normalized linearized system. -/
public theorem response_spec {q : ℝ → Squad} (hq : Continuous q) :
    Response g L m q (response g L m q) := /-impl-/ by
  apply Classical.epsilon_spec
  obtain ⟨w, d, b⟩ := (regular mark dom).solve
    (q := fun t => (0, q t)) (continuous_const.prodMk hq)
  obtain ⟨hn, he⟩ := boundary_zero.mp b
  obtain ⟨nz, ns, na⟩ := readout_eq.mp hn
  refine ⟨⟨(w 0).1, fun t => (w t).2⟩, fun t ht => ?_, he, nz, ns, na⟩
  simp only [apply_A, Prod.mk_add_mk, add_zero] at d
  dsimp only
  rw [frozen (convex_Icc 0 L) (fun s hs => ⟨_, d s hs⟩)
    (left_mem_Icc.mpr dom.pos.le) ht]
  exact (ContinuousLinearMap.snd ℝ Rates Squad).hasFDerivAt.comp_hasDerivWithinAt t (d t ht)

/-- Uniqueness of the four linearized rates, even without normalization. -/
public theorem response_v_unique {q : ℝ → Squad} (hq : Continuous q)
    (d : Mark)
    (hd : ∀ t ∈ Icc 0 L, HasDerivWithinAt d.a
      (Squad.lin g m t (d.v, d.a t) + q t) (Icc 0 L) t)
    (he : d.a L = d.a 0) :
    (response g L m q).v = d.v := /-impl-/ by
  let w := pair (response g L m q) - pair d
  have r := response_spec mark dom hq
  have e : w L = Ode.prop (A g m) 0 L (w 0) := by
    apply (coeff mark dom 0 L).eq_prop_apply (f := w)
    rw [uIcc_of_le dom.pos.le]
    intro t ht
    have h := (packed (q := q) (r.deriv t ht)).sub (packed (q := q) (hd t ht))
    rw [add_sub_add_right_eq_sub, ← map_sub] at h
    exact h
  have ends : (w L).2 = (w 0).2 := congrArg₂ (· - ·) r.ends he
  rw [e] at ends
  exact sub_eq_zero.mp (prop_kernel mark dom ends).1

-- begin internal

namespace Shoot
omit mark dom

/-! ### Metric variation on tapes -/

def site (t : ℝ) (x : State) := event t x.2.1

def evaluate (w : MetricTape 2 × State) := Squad.fieldTape w.1 w.2.1 w.2.2

def input (g : GField) (t : ℝ) (x : State) :=
  (tape 2 g (site t x), x)

theorem evaluate_reg {x : State} {t : ℝ} (ht : Temporal (g (site t x)))
    (hp : x.2.1.2 0 ≠ 0) :
    CAt ⊤ evaluate (input g t x) :=
  Squad.fieldTape_cAt (J := tape 2 g (site t x)) ht hp x.1

theorem evaluate_eq {t x} (hg : CAt 2 g (site t x))
    (h : HamOK (g (site t x)) x.2.1.2) :
    sq g t x = evaluate (input g t x) :=
  Squad.field_eq_tape h hg x.1

/-- Evaluation of the external forcing on tapes. Uses the chain rule: vary the metric
two-jet *only*, freezing the rest of the input (current state). -/
def kick (g : GField) (m : Mark) (h : GField) (t : ℝ) : Squad :=
  fderiv ℝ evaluate (input g t (pair m t)) (tape 2 h (m.x t), 0)

theorem kick_deriv {t} (ht : Temporal (g (m.x t))) (hp : (m.z t).2 0 ≠ 0)
    {G : ℝ → GField} (hG : CAt 2 (Function.uncurry G) (0, m.x t))
    (e : G 0 =ᶠ[𝓝 (m.x t)] g)
    (dh : HasDerivAt (fun s => tape 2 (G s) (m.x t)) (tape 2 h (m.x t)) 0) :
    HasDerivAt (fun s => Squad.field (G s) m.v t (m.a t)) (kick g m h t) 0 := by
  let f (s : ℝ) := input (G s) t (pair m t)
  have df : HasDerivAt f (tape 2 h (m.x t), 0) 0 :=
    dh.prodMk (hasDerivAt_const _ _)
  have dv : DifferentiableAt ℝ evaluate (input g t (pair m t)) :=
    (evaluate_reg ht hp).diff le_top
  apply (dv.along_path df (Prod.ext (tape_congr e) rfl)).congr_of_eventuallyEq
  have ht0 : Temporal (G 0 (m.x t)) := e.self_of_nhds.symm ▸ ht
  have he := (tape_prereq (k := 0) (f := fun s => (s, m.x t)) (p := fun _ => (m.z t).2) 2
    (contDiffAt_id.prodMk contDiffAt_const) contDiffAt_const
    (hG.lower (by decide)) ht0 (ne_head hp)).2
  exact he.mono fun _ h => evaluate_eq (x := pair m t) (t := t) h.2 h.1

theorem tape_affine {x} (hg : CAt 2 g x) (hh : CAt 2 h x) (s : ℝ) :
    tape 2 (g + s • h) x = tape 2 g x + s • tape 2 h x := by
  rw [← tape_smul s hh]
  exact tape_add hg (contDiffAt_const.smul hh)

theorem forcing_eq {t} (ht : Temporal (g (m.x t))) (hp : (m.z t).2 0 ≠ 0)
    (hg : CAt 2 g (m.x t)) (hh : CAt 2 h (m.x t)) :
    forcing g m h t = kick g m h t := by
  apply HasDerivAt.deriv
  apply kick_deriv ht hp
  · change CAt 2 (fun p : ℝ × X 4 => g p.2 + p.1 • h p.2) _
    exact (hg.comp (0, m.x t) (f := Prod.snd) contDiffAt_snd).add
      (contDiffAt_fst.smul (hh.comp (0, m.x t) (f := Prod.snd) contDiffAt_snd))
  · rw [zero_smul, add_zero]
  · simp only [tape_affine hg hh]
    exact hasDerivAt_affine ..

include mark dom

theorem eval_diff (t) : CAt 1 evaluate (input g t (pair m t)) :=
  (evaluate_reg (x := pair m t) (t := t) (mark_good mark dom t).temporal
    (mark.neg t).ne).lower le_top

theorem eval_d_cont (t) : ContinuousAt (fderiv ℝ evaluate) (input g t (pair m t)) :=
  (eval_diff mark dom t).continuousAt_fderiv (by decide)

theorem mark_kick {t} (hh : CAt 2 h (m.x t)) :
    forcing g m h t = kick g m h t :=
  forcing_eq (mark_good mark dom t).temporal (mark.neg t).ne (mark_good₂ mark dom t).smooth hh

end Shoot

-- end internal

omit mark dom in
/-- Variation along a metric path. -/
public theorem forcing_path {t : ℝ} (hp : (m.z t).2 0 ≠ 0)
    (ht : Temporal (g (m.x t))) (hg : CAt 3 g (m.x t))
    {G : ℝ → GField} (hG : CAt 3 (Function.uncurry G) (0, m.x t))
    (e : G 0 =ᶠ[𝓝 (m.x t)] g) {h : GField}
    (dh : ∀ᶠ x in 𝓝 (m.x t), HasDerivAt (fun s => G s x) (h x) 0) :
    HasDerivAt (fun s => Squad.field (G s) m.v t (m.a t)) (forcing g m h t) 0 := /-impl-/ by
  have he : (fun y => pd () (fun s => G s y) 0) =ᶠ[𝓝 (m.x t)] h := by
    filter_upwards [dh] with x hx
    rw [pd_real, hx.deriv]
  have hc : CAt 2 h (m.x t) :=
    (hG.pd_fst () (by decide)).right.congr he.symm
  rw [forcing_eq ht hp (hg.lower (by decide)) hc]
  apply kick_deriv ht hp (hG.lower (by decide)) e
  have d := (hG.tape_joint 2 (by decide)).left.diff1.hasDerivAt
  rwa [← pd_real, pd_tape_family () hG, tape_congr he] at d

public theorem continuous_forcing (hh : COn 2 h (tube 0.3)) :
    Continuous (forcing g m h) := /-impl-/ by
  have eq : forcing g m h = kick g m h := funext fun t =>
    mark_kick mark dom (hh _ (mark.mem t))
  rw [eq, continuous_iff_continuousAt]
  intro t
  have mx : ContinuousAt m.x t :=
    (event_reg t (m.z t)).continuousAt.comp (f := fun t => (t, m.z t))
      (continuousAt_id.prodMk mark.continuous.fst.continuousAt)
  have hm : ContinuousAt (fun t => input g t (pair m t)) t :=
    (((mark_good mark dom t).smooth.tape (l := 0) 2 (by decide)).continuousAt.comp mx).prodMk
      (continuousAt_const.prodMk mark.continuous.continuousAt)
  exact ((eval_d_cont mark dom t).comp (f := fun t => input g t (pair m t)) hm).clm_apply
    ((((hh _ (mark.mem t)).tape (l := 0) 2 (by decide)).continuousAt.comp mx).prodMk
      continuousAt_const)

-- begin internal

theorem rates_affine (h1 : COn 2 h₁ (tube 0.3)) (h2 : COn 2 h₂ (tube 0.3)) (c : ℝ) :
    linRates g L m (h₁ + c • h₂) = linRates g L m h₁ + c • linRates g L m h₂ := by
  have c1 := continuous_forcing mark dom h1
  have c2 := continuous_forcing mark dom h2
  have eq : forcing g m (h₁ + c • h₂) = forcing g m h₁ + c • forcing g m h₂ := by
    funext t
    have s := h1 _ (mark.mem t)
    have r := h2 _ (mark.mem t)
    have sc : CAt 2 (h₁ + c • h₂) (m.x t) := s.add (contDiffAt_const.smul r)
    rw [Pi.add_apply, Pi.smul_apply, mark_kick mark dom sc, mark_kick mark dom s,
      mark_kick mark dom r]
    unfold kick
    rw [tape_affine s r, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
  unfold linRates
  rw [eq]
  let a := response g L m (forcing g m h₁)
  let b := response g L m (forcing g m h₂)
  have ra := response_spec mark dom c1
  have rb := response_spec mark dom c2
  refine response_v_unique mark dom (c1.add (continuous_const.smul c2))
    ⟨a.v + c • b.v, a.a + c • b.a⟩ (fun t ht => ?_)
    (congrArg₂ (fun x y => x + c • y) ra.ends rb.ends)
  have h := (ra.deriv t ht).add ((rb.deriv t ht).const_smul c)
  rw [smul_add, add_add_add_comm, ← map_smul, ← map_add] at h
  exact h

-- end internal

public theorem linRates_add (h1 : COn 2 h₁ (tube 0.3)) (h2 : COn 2 h₂ (tube 0.3)) :
    linRates g L m (h₁ + h₂) = linRates g L m h₁ + linRates g L m h₂ := /-impl-/ by
  simpa only [one_smul] using rates_affine mark dom h1 h2 1

public theorem linRates_zero : linRates g L m 0 = 0 := /-impl-/ by
  have h : COn 2 (0 : GField) (tube 0.3) := fun _ _ => contDiffAt_const
  simpa only [zero_add, left_eq_add] using linRates_add mark dom h h

public theorem linRates_smul (hh : COn 2 h (tube 0.3)) (b : ℝ) :
    linRates g L m (b • h) = b • linRates g L m h := /-impl-/ by
  simpa only [linRates_zero mark dom, zero_add] using
    rates_affine mark dom (h₁ := 0) (fun _ _ => contDiffAt_const) hh b

omit dom

omit mark in
public theorem linRates_congr (e : ∀ t, h₁ =ᶠ[𝓝 (m.x t)] h₂) :
    linRates g L m h₁ = linRates g L m h₂ := /-impl-/ by
  have eq : forcing g m h₁ = forcing g m h₂ := by
    funext t
    unfold forcing
    congr 1
    funext s
    apply field_congr
    change g + s • h₁ =ᶠ[𝓝 (m.x t)] g + s • h₂
    filter_upwards [e t] with x hx
    simp only [Pi.add_apply, Pi.smul_apply, hx]
  rw [linRates, linRates, eq]

public theorem linRates_congrOn (e : EqOn h₁ h₂ (tube 0.3)) :
    linRates g L m h₁ = linRates g L m h₂ := /-impl-/ by
  apply linRates_congr
  intro t
  filter_upwards [continuous_rad.continuousAt.eventually
    (gt_mem_nhds (mark.clearance t).2)] with x hx using e (show rad x ≤ _ from hx.le)

end Linear

/-! ## 4. Nonlinear shooting

The derivative of the shooting map (`aim`) is invertible by §2.
Every successful trajectory with the open readiness conditions gives
a mark. Given metric convergence at a mark (`Family`), use shooting
and the inverse function theorem to make a nearby mark; also obtain
convergence and local uniqueness results. -/

-- begin internal

namespace Shoot

/-! ### Shooting -/

def run (g : GField) (x : State) (t : ℝ) : State :=
  Ode.flow (rhs g) 0 t x

def aim (g : GField) (L : ℝ) (x : State) : State :=
  boundary (x, run g x L)

section
variable {g : GField} {L : ℝ} {m : Mark}
    (mark : IsMark g L m) (dom : MarkDomain g L)

include mark dom

theorem joint (t) : Joint 1 (rhs g) t (pair m t) :=
  joint_of_contDiffAt (rhs_reg mark dom t)

theorem sol (I) : Ode.Sol (rhs g) (pair m) I :=
  fun t _ => ⟨Ode.regular_of_joint (joint mark dom t) le_rfl,
    (pair_deriv mark t).hasDerivWithinAt⟩

theorem mark_flow (t) : Ode.Flows (rhs g) 0 t m.init :=
  (sol mark dom _).flows

theorem run_mark (t) : run g m.init t = pair m t :=
  (sol mark dom _).flow_eq

theorem aim_mark : aim g L m.init = target := by
  rw [aim, run_mark mark dom]
  exact mark_boundary mark

theorem aim_bijective : Function.Bijective (fderiv ℝ (aim g L) m.init) := by
  have f := mark_flow mark dom L
  have eq (r) : Ode.flow (rhs g) 0 r m.init = pair m r :=
    run_mark mark dom r
  have hv (r) (_ : r ∈ uIcc 0 L) :
      Joint 1 (rhs g) r (Ode.flow (rhs g) 0 r m.init) := by
    rw [eq]; exact joint mark dom r
  have hd := (f.contDiffAt_x hv).differentiableAt (by decide)
  have df : HasFDerivAt (Ode.flow (rhs g) 0 L)
      (Ode.prop (A g m) 0 L) m.init := by
    have h := hd.hasFDerivAt
    rw [f.fderiv_eq_prop hv] at h
    simpa only [eq, ← A_eq mark dom] using! h
  have da : HasFDerivAt (aim g L) (test L (A g m) boundary) m.init :=
    boundary.hasFDerivAt.comp _ ((hasFDerivAt_id _).prodMk df)
  rw [da.fderiv]
  exact (regular mark dom).bijective

end

section
variable {g : GField} {L : ℝ} {x : State}

def Ready (x : State) :=
  ‖x.2.1.1 - focus‖ < 0.01 ∧
    x.2.1.2 0 < 0 ∧
    (∀ i j : Fin 2, j ≠ i →
      |(x.2.2.1 i).1 j.succ| < 0.1 * (x.2.2.1 i).1 i.succ) ∧ x.1.Ordered

theorem periodic_reduce {p : ℝ → Prop} (pos : 0 < L) (per : Function.Periodic p L)
    (h : ∀ t ∈ Icc 0 L, p t) (t : ℝ) : p t := by
  obtain ⟨u, hu, e⟩ := per.exists_mem_Ico₀ pos t
  exact e.mpr (h u (Ico_subset_Icc_self hu))

/-- Hitting the target yields a mark, under the open conditions "Ready". -/
theorem mark_of_aim (dom : MarkDomain g L)
    (f : Ode.Flows (rhs g) 0 L x) (hit : aim g L x = target)
    (rd : ∀ t ∈ Icc 0 L, Ready (run g x t)) :
    ∃ m, IsMark g L m ∧ m.init = x := by
  let v := run g x
  have v0 : v 0 = x := by unfold v run; rw [Ode.flow_self]
  rw [aim, target, boundary_eq] at hit
  -- Rates match too; hence the trajectory exists and is periodic for all times.
  have const (t) (ht : Ode.Flows (rhs g) 0 t x) : (v t).1 = x.1 := by
    rw [frozen (w := v) (convex_uIcc 0 t)
      (fun s hs => ⟨_, (ht.mono hs).hasDerivAt.hasDerivWithinAt⟩)
      right_mem_uIcc left_mem_uIcc, v0]
  have e : Ode.flow (rhs g) 0 L x = x := Prod.ext (const L f) hit.2
  have shift : Function.Periodic (rhs g) L := by
    intro t
    funext x
    rw [rhs, rhs, sq, sq, dom.periodic.field x.1 t]
  have F : ∀ t, Ode.Flows (rhs g) 0 t x := by
    refine periodic_reduce dom.pos ?_ ?_
    · intro t
      dsimp only
      rw [← Ode.flows_shift (t := t) shift, zero_add]
      exact propext ⟨fun h => e ▸ f.change h,
        fun h => f.trans (by rwa [e])⟩
    · rw [← uIcc_of_le dom.pos.le]
      exact fun t ht => f.mono ht
  have p : Function.Periodic v L := by
    intro t
    have h := f.flow_trans (f.change (F (t+L)))
    rw [e] at h
    exact h.symm.trans (by simpa only [zero_add] using! ((F t).shift shift).2)
  have R : ∀ t, Ready (v t) :=
    periodic_reduce dom.pos (p.comp Ready) rd
  have rx : Ready x := v0 ▸ R 0
  have hx : readout (v 0).2 = target.1 := v0.symm ▸ hit.1
  obtain ⟨z, s, a⟩ := readout_target.mp hx
  refine ⟨⟨x.1, fun t => (v t).2⟩, ⟨p.comp Prod.snd, fun t => ?_, z, s, a,
    fun t => (R t).1, fun t => (R t).2.1,
    fun i j h t => (R t).2.2.1 i j h, rx.2.2.2⟩,
    Prod.ext rfl (show (v 0).2 = x.2 from congrArg Prod.snd v0)⟩
  have hd : HasDerivAt (fun t => (v t).2)
      (Squad.field g (v t).1 t (v t).2) t :=
    (F t).hasDerivAt.snd_val
  rwa [const t (F t)] at hd

end

theorem ready_cv {x : ℋ State} {y : State} (h : Cv x y)
    (r : Ready y) : Ev (Ready x) := by
  have hz := h.snd_nhds.fst_nhds
  refine Ev.and (hz.fst_nhds.sub_const focus |>.norm.eventually_lt tendsto_const_nhds r.1)
    (Ev.and ((tendsto_pi_nhds.mp hz.snd_nhds 0).eventually_lt tendsto_const_nhds r.2.1)
      (Ev.and ?_ ?_))
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hj => ?_
    have hs := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.snd_nhds.snd_nhds.fst_nhds i).fst_nhds
    exact (hs j.succ).abs.eventually_lt ((hs i.succ).const_mul 0.1) (r.2.2.1 i j hj)
  · have o := r.2.2.2
    have hb := tendsto_pi_nhds.mp h.fst_nhds
    unfold Ev
    filter_upwards [tendsto_const_nhds.eventually_lt (hb 1) o.pos,
      (hb 1).eventually_lt (hb 2) o.lt,
      (hb 2).eventually_lt ((hb 0).div_const 2) o.half] with _ h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

theorem site_reg (t x) : CAt ⊤ (Function.uncurry site) (t, x) :=
  (event_reg _ _).chain (f := fun p : ℝ × State => (p.1, p.2.2.1))
    (x := (t, x)) (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst)

def clear (t : ℝ) (x : State) :=
  rad (site t x) < 0.3 ∧ x.2.1.2 0 < 0

theorem clear_open {t x} (h : clear t x) : ∀ᶠ p in 𝓝 (t, x), clear p.1 p.2 := by
  have a := continuous_rad.continuousAt.comp (site_reg t x).continuousAt
  have b : ContinuousAt (fun p : ℝ × State => p.2.2.1.2 0) (t, x) :=
    ((continuous_apply 0).comp continuous_snd.snd.fst.snd).continuousAt
  exact (a.eventually (gt_mem_nhds h.1)).and (b.eventually (gt_mem_nhds h.2))

theorem eval_clear {g L t x} (dom : MarkDomain g L) (h : clear t x) :
    sq g t x = evaluate (input g t x) := by
  have ht := dom.good _ (tube_mem.mpr h.1.le)
  exact evaluate_eq (ht.smooth.lower (by decide))
    (.temporal ht.temporal (fun e => h.2.ne (congrFun e 0)))

theorem eval_near {g L t x} (dom : MarkDomain g L) (h : clear t x) :
    Function.uncurry (sq g) =ᶠ[𝓝 (t, x)] evaluate ∘ Function.uncurry (input g) := by
  filter_upwards [clear_open h] with p hp
  exact eval_clear dom hp

variable {g : ℋ GField} {G : GField} {L : ℝ} {M : Mark}

theorem tape_cvjet {x : ℋ (X 4)} {y} {k : ℕ∞} (h : CvJet (k+2) g x G y) :
    CvJet k (tape 2 g) x (tape 2 G) y :=
  CvJet.pi fun w => h.pds _ (by gcongr; exact_mod_cast w.property)

-- Arbitrary coordinates solely to invoke finite-dimensional CvJet APIs.

local instance axes_state : Axes State (Fin (Module.finrank ℝ State)) :=
  Axes.ofBasis (Module.finBasis ℝ State)

/-- Metrics converging to a marked one (don't need markings along the sequence here). -/
structure Family (g : ℋ GField) (G : GField) (M : Mark) (L : ℝ) : Prop where
  mark : IsMark G L M
  dom : MarkDomain G L
  many : Ev (MarkDomain g L)
  cmp : MarkCv 3 g G

namespace Family
variable (F : Family g G M L)
include F

section
variable {t : ℋ ℝ} {x : ℋ State} {s : ℝ}
    (cv : Cv (t, x) (s, pair M s))

theorem safe (s) : clear s (pair M s) :=
  ⟨(F.mark.clearance s).2, F.mark.neg s⟩

include cv
theorem clears : Ev (clear t x) :=
  cv.ev (clear_open (F.safe s))

theorem input_jet :
    CvJet 1 (Function.uncurry (input g)) (t, x)
      (Function.uncurry (input G)) (s, pair M s) := by
  have sitejet := CvJet.fixed ((site_reg _ _).lower (l := 1) le_top) cv
  have hx := F.cmp _ _ sitejet.val
    ((F.clears cv).mono fun h => tube_mem.mpr h.1.le)
  exact ((tape_cvjet (k := 1) hx).comp sitejet).prodMk (CvJet.id cv).snd

theorem sq_jet :
    CvJet 1 (Function.uncurry (sq g)) (t, x)
      (Function.uncurry (sq G)) (s, pair M s) := by
  refine ((F.input_jet cv).smooth (eval_diff F.mark F.dom s)).congr
    ?_ (eval_near F.dom (F.safe s))
  evt [F.many, F.clears cv] with d h
  exact eval_near d h

theorem rhs_jet :
    CvJet 1 (Function.uncurry (rhs g)) (t, x)
      (Function.uncurry (rhs G)) (s, pair M s) :=
  (CvJet.const cv_const).prodMk (F.sq_jet cv)

end

theorem run_jet {x : ℋ State} (cx : Cv x M.init)
    {t : ℋ ℝ} {s : ℝ} (ct : Cv t s) :
    Ev (Ode.Flows (rhs g) 0 t x) ∧
      CvJet 1 (fun a => run g a t) x (fun a => run G a s) M.init := by
  obtain ⟨f, j⟩ := Ode.cvJet_flow_of_family (k := 1) (v := rhs g) (s := 0)
    le_rfl (mark_flow F.mark F.dom s) cv_const ct cx (fun r _ u _ cr z => by
      rw [← run, run_mark F.mark F.dom]
      exact fun cz => F.rhs_jet (cr.prodMk_nhds cz))
  exact ⟨f, j.right.right⟩

theorem run_cv {x : ℋ State} (cx : Cv x M.init)
    {t : ℋ ℝ} {s : ℝ} (ct : Cv t s) :
    Cv (run g x t) (pair M s) := by
  rw [← run_mark F.mark F.dom]
  exact (F.run_jet cx ct).2.val

theorem aim_jet (x : ℋ State) (cx : Cv x M.init) :
    CvJet 1 (aim g L) x (aim G L) M.init :=
  ((CvJet.id cx).prodMk (F.run_jet cx (t := L) cv_const).2).smooth
    boundary.contDiff.contDiffAt

theorem make :
    ∃ m : ℋ Mark, Ev (IsMark g L m) ∧ Cv m.init M.init := by
  obtain ⟨x, cx, hit⟩ := CvJet.exists_cv_preimage F.aim_jet
    (aim_bijective F.mark F.dom).surjective (y := target)
    (by rw [aim_mark F.mark F.dom]; exact cv_const)
  have rd : Ev (∀ t ∈ Icc 0 L, Ready (run g x t)) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro t ht
    obtain ⟨s, _, cs⟩ := exists_cv_mem isCompact_Icc ht
    exact ready_cv (F.run_cv cx cs)
      ⟨F.mark.focused s, F.mark.neg s,
        fun i j h => F.mark.slope i j h s, F.mark.ordered⟩
  have mk : Ev (∃ m, IsMark g L m ∧ m.init = x) := by
    evt [F.many, (F.run_jet cx (t := L) cv_const).1, hit, rd] with d f hit rd
    exact mark_of_aim d f hit rd
  obtain ⟨m, hm⟩ := Ev.exists_iff.mp mk
  exact ⟨m, hm.mono And.left, cx.congr_ev (hm.mono fun h => h.2.symm)⟩

theorem unique {m n : ℋ Mark}
    (hm : Ev (IsMark g L m)) (cm : Cv m.init M.init)
    (hn : Ev (IsMark g L n)) (cn : Cv n.init M.init) :
    Ev (m = n) := by
  have e := CvJet.inj F.aim_jet (aim_bijective F.mark F.dom).injective cm cn (by
    evt [hm, hn, F.many] with hm hn d
    rw [aim_mark hm d, aim_mark hn d])
  evt [hm, hn, e, F.many] with hm hn e d
  have h := congrArg (fun x : State => Ray.dir x.2.1) e
  exact hm.unique d hn h

theorem pair_cv {m : ℋ Mark} (hm : Ev (IsMark g L m)) (cm : Cv m.init M.init)
    {t : ℋ ℝ} {s : ℝ} (ct : Cv t s) :
    Cv (pair m t) (pair M s) := by
  apply (F.run_cv cm ct).congr_ev
  evt [hm, F.many] with hm d
  exact run_mark hm d t

end Family

end Shoot

-- end internal

section Perturb

variable {L : ℝ} {g₀ : GField} {m₀ : Mark}
variable {g : ℋ GField} {m : ℋ Mark}

/-- Existence of nearby marking at fixed period. -/
public theorem exists_mark_near (dom₀ : MarkDomain g₀ L) (mark₀ : IsMark g₀ L m₀)
    (dom : Ev (MarkDomain g L)) (metric : MarkCv 3 g g₀) :
    ∃ m, MarkNear L g m g₀ m₀ := /-impl-/ by
  obtain ⟨m, hm, cm⟩ := (Family.mk mark₀ dom₀ dom metric).make
  exact ⟨m, dom₀, dom, metric, mark₀, hm, cm⟩

namespace MarkNear

variable (near : MarkNear L g m g₀ m₀)
include near

-- begin internal

theorem family : Family g g₀ m₀ L :=
  ⟨near.mark₀, near.domain₀, near.domain, near.metric⟩

-- end internal

public theorem unique {n : ℋ Mark} (hn : Ev (IsMark g L n)) (init : Cv n.init m₀.init) :
    Ev (m = n) := /-impl-/
  near.family.unique near.mark near.init hn init

public theorem rates : Cv m.v m₀.v := /-impl-/
  near.init.fst_nhds

public theorem squad {t : ℋ ℝ} {u : ℝ} (ht : Cv t u) :
    Cv (m.a t) (m₀.a u) := /-impl-/
  (near.family.pair_cv near.mark near.init ht).snd_nhds

/-! ## 5. Secants

We apply §1 (`stable_rate`): the rate differential is identified just
by rescaled consistency of the ODEs (convergence when evaluated on
convergent rescaled solutions); we needn't work out how trial initial
data are picked. This works also with trials from a difference quotient;
we split its derivative telescopically, varying the metric at fixed
state (`metric_diff`, using tapes), then varying the state. -/

-- begin internal

attribute [local instance] Shoot.axes_state

theorem state_cv {t : ℋ ℝ} {s} (ct : Cv t s) :
    Cv (t, pair m t) (s, pair m₀ s) :=
  ct.prodMk_nhds (near.family.pair_cv near.mark near.init ct)

theorem lin_cv {t : ℋ ℝ} {s} (ct : Cv t s) :
    Cv (A g m t) (A g₀ m₀ s) := by
  rw [A_eq near.mark₀ near.domain₀]
  apply ((near.family.rhs_jet (near.state_cv ct)).right.fderiv_cv le_rfl).congr_ev
  evt [near.mark, near.domain] with hm dom
  exact (A_eq hm dom _).symm

theorem stable_rate {h : ℋ GField} {h₀} (hh : MarkCv 2 h h₀)
    (v d : ℋ (ℝ → State)) (hd : Ev (Trial L boundary v d))
    (cv : ∀ t : ℋ ℝ, ∀ s, Cv t s → ∀ (c : ℋ ℝ) a, Cv c a →
      ∀ x, Cv (c • v t) x →
        Cv (c • d t) (A g₀ m₀ s x + a • (0, forcing g₀ m₀ h₀ s))) :
    Cv (v 0).1 (linRates g₀ L m₀ h₀) := by
  have hc := continuous_forcing near.mark₀ near.domain₀ (fun _ hx =>
    (hh _ _ cv_const (Ev.const_iff.mpr hx)).reg)
  exact ((regular near.mark₀ near.domain₀).stable
    (fun t => (0, forcing g₀ m₀ h₀ t)) (continuous_const.prodMk hc)
    (trial_response (response_spec near.mark₀ near.domain₀ hc))
    v d hd (fun t _ => cv t)).fst_nhds

theorem site_cmp {t : ℋ ℝ} {s} (ct : Cv t s)
    {h : ℋ GField} {h₀} (hh : MarkCv 2 h h₀) :
    CvJet 2 h (m.x t) h₀ (m₀.x s) :=
  hh _ _ ((near.state_cv ct).post (site_reg _ _).continuousAt)
    (near.mark.mono fun hm => hm.mem _)

theorem forcing_cv {h : ℋ GField} {h₀} (hh : MarkCv 2 h h₀)
    {t : ℋ ℝ} {s} (ct : Cv t s) :
    Cv (forcing g m h t) (forcing g₀ m₀ h₀ s) := by
  have cmp := near.site_cmp ct hh
  rw [mark_kick near.mark₀ near.domain₀ cmp.reg]
  have c := near.family.input_jet (near.state_cv ct)
  have cv : Cv (kick g m h t) (kick g₀ m₀ h₀ s) :=
    (c.val.post (eval_d_cont near.mark₀ near.domain₀ s)).clm_apply
      ((tape_cvjet (k := 0) cmp).val.prodMk_nhds tendsto_const_nhds)
  apply cv.congr_ev
  evt [near.mark, near.domain, cmp.uc 2 le_rfl] with hm d hh
  exact (mark_kick hm d hh).symm

-- end internal

/-- Continuity of the rate differential. -/
public theorem linRates_cv {h : ℋ GField} {h₀ : GField}
    (reg : Ev (COn 2 h (tube 0.3))) (hh : MarkCv 2 h h₀) :
    Cv (linRates g L m h) (linRates g₀ L m₀ h₀) := /-impl-/ by
  let q : ℋ (ℝ → Squad) := forcing g m h
  let d : ℋ Mark := response g L m q
  apply near.stable_rate hh (pair d) (driveVar g m q d)
  · evt [near.mark, near.domain, reg] with hm dom r
    exact trial_response (response_spec hm dom (continuous_forcing hm dom r))
  · intro t s ct c a ca x cx
    have cv : Cv ((0 : Rates), q t) ((0 : Rates), forcing g₀ m₀ h₀ s) :=
      tendsto_const_nhds.prodMk_nhds (near.forcing_cv hh ct)
    simp only [driveVar, smul_add, ← map_smul]
    exact ((near.lin_cv ct).clm_apply cx).add (ca.smul cv)

-- begin internal

omit near in
theorem input_diff {f g h : GField} {t r : ℝ} {x}
    (hr : r ≠ 0) (e : EqOn (g-f) (r • h) (tube 0.3))
    (safe : clear t x) (fd : MarkDomain f L)
    (hc : CAt 2 h (site t x)) :
    r⁻¹ • (input g t x - input f t x) = (tape 2 h (site t x), 0) := by
  have mem := tube_mem.mpr safe.1.le
  have eq : g =ᶠ[𝓝 (site t x)] f + r • h := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds safe.1)]
      with y hy using (sub_eq_iff_eq_add').mp (e (tube_mem.mpr hy.le))
  rw [input, input, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero,
    tape_congr eq, tape_affine ((fd.good _ mem).smooth.lower (by decide)) hc,
    add_sub_cancel_left, inv_smul_smul₀ hr]

theorem metric_diff {f : ℋ GField} {n : ℋ Mark}
    (near' : MarkNear L f n g₀ m₀)
    {r : ℋ ℝ} (hr : Ev (r ≠ 0)) {h : ℋ GField} {h₀ : GField}
    (e : Ev (EqOn (g - f) (r • h) (tube 0.3))) (hh : MarkCv 2 h h₀)
    {t : ℋ ℝ} {s} (ct : Cv t s) :
    Cv (r⁻¹ • (Shoot.rhs g t (pair m t) - Shoot.rhs f t (pair m t)))
      (0, forcing g₀ m₀ h₀ s) := by
  have c := near.state_cv ct
  have safe := near.family.clears c
  have cmp := near.site_cmp ct hh
  have delta : Cv (r⁻¹ • (input g t (pair m t) - input f t (pair m t)))
      (tape 2 h₀ (m₀.x s), 0) := by
    apply Cv.congr_ev
      ((tape_cvjet (k := 0) cmp).val.prodMk_nhds (tendsto_const_nhds (x := 0)))
    evt [hr, e, safe, near'.domain, cmp.uc 2 le_rfl] with hr e safe fd hc
    exact (input_diff hr e safe fd hc).symm
  have cv : Cv (r⁻¹ • (evaluate (input g t (pair m t)) -
      evaluate (input f t (pair m t)))) (forcing g₀ m₀ h₀ s) := by
    rw [mark_kick near.mark₀ near.domain₀ cmp.reg]
    exact cv_secant (f := evaluate) (fun z cz => by
      have hc := eval_diff near.mark₀ near.domain₀ s
      exact ⟨(cz.ev (hc.ev (by decide))).mono fun h => h.diff1,
        cz.post (eval_d_cont near.mark₀ near.domain₀ s)⟩)
      (near'.family.input_jet c).val (near.family.input_jet c).val delta
  apply Cv.congr_ev ((tendsto_const_nhds (x := 0)).prodMk_nhds cv)
  evt [safe, near'.domain, near.domain] with safe fd gd
  symm
  rw [Shoot.rhs, Shoot.rhs, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero,
    ← eval_clear fd safe, ← eval_clear gd safe]

-- end internal

set_option linter.unusedVariables false in -- keep hr for API compatibility
/-- Secant form of differentiability, using two nearby metrics.
Both metrics converge at order 3; require convergence of their
difference quotient on the tube at order 2 in the sense shown. Then
the corresponding rate difference quotient converges to the rate
differential evaluated on that metric variation. -/
public theorem secant {f : ℋ GField} {n : ℋ Mark} (near' : MarkNear L f n g₀ m₀)
    {r : ℋ ℝ} (hr : Cv r 0) (hr' : Ev (r ≠ 0)) {h : ℋ GField} {h₀ : GField}
    (e : Ev (EqOn (g - f) (r • h) (tube 0.3))) (hh : MarkCv 2 h h₀) :
    Cv (r⁻¹ • (m.v - n.v)) (linRates g₀ L m₀ h₀) := /-impl-/ by
  apply near.stable_rate hh
    (r⁻¹ • (pair m - pair n))
    (r⁻¹ • (fun t => Shoot.rhs g t (pair m t) - Shoot.rhs f t (pair n t)))
  · evt [near.mark, near'.mark] with hm hn
    apply Trial.smul
    refine ⟨fun t _ =>
      ((pair_deriv hm t).sub (pair_deriv hn t)).hasDerivWithinAt, ?_⟩
    change boundary ((pair m 0, pair m L) - (pair n 0, pair n L)) = 0
    rw [map_sub, mark_boundary hm, mark_boundary hn, sub_self]
  · intro t s ct c a ca x cx
    simp only [Pi.smul_apply, Pi.sub_apply, smul_smul] at cx
    have c1 := near.metric_diff near' hr' e hh ct
    have c2 : Cv ((c*r⁻¹) • (Shoot.rhs f t (pair m t) - Shoot.rhs f t (pair n t)))
        (A g₀ m₀ s x) := by
      rw [A_eq near.mark₀ near.domain₀]
      exact CvJet.secant (fun z cz => (near'.family.rhs_jet (ct.prodMk_nhds cz)).right)
        ((near'.state_cv ct).snd_nhds) ((near.state_cv ct).snd_nhds) cx
    have cs := (ca.smul c1).add c2
    rw [add_comm] at cs
    apply Cv.congr_ev cs
    apply Ev.all
    intro
    rw [smul_smul, ← smul_add, sub_add_sub_cancel, Pi.smul_apply, smul_smul]

end MarkNear
end Perturb

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
