module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Duet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Inner and outer masks

Squared partition on the exterior, with derivatives small in local units.
The partition has a common cut below the edge.
The masks let us finish the weak spatial gauge identity, by splitting
the test and comparing to the two reference scenes. We also split the
energy and transport the constraint quietness (`Rehearsal.soft_cover`):
for the two pieces the reference weak constraints are then small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra.Extensions
open scoped Extensions.Matrix Calculator Ultra.Grow

open Ultra Filter MeasureTheory Topology
open Cal (SmoothNear)
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Masking -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def veil (a : X3 → ℝ) (f : X3 → E) (x : X3) := a x • f x
def dam (a : X3 → ℝ) (v : Train) : Train := (veil a v.1, veil a v.2)

variable {a : X3 → ℝ} {f g : X3 → E} {U : Set X3} {x : X3} {m : ℝ}

theorem veil_off (h : x ∉ tsupport a) : veil a f =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y e
  simp [veil,e]

theorem test_veil (ha : ContDiff ℝ ∞ a) (hf : Test U f) : Test (U ∩ tsupport a) (veil a f) := by
  refine ⟨ha.smul hf.smooth, hf.cpt.smul_left, fun y hy => ⟨?_,?_⟩⟩
  · by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hy
    filter_upwards [hf.off h] with z e
    simp [veil,e]
  · by_contra h
    exact notMem_tsupport_iff_eventuallyEq.mpr (veil_off h) hy

theorem pair_veil (ha : ContDiff ℝ ∞ a) {u} (p : PairTest U u) :
    PairTest (U ∩ tsupport a) (veil a u) :=
  ⟨test_veil ha p.toTest, fun x => ⟨(p.sym x).1.smul _,(p.sym x).2.smul _⟩⟩

theorem Ride.dam (ha : ContDiff ℝ ∞ a) {v} (p : Ride U v) :
    Ride (U ∩ tsupport a) (dam a v) :=
  ⟨pair_veil ha p.pair,test_veil ha p.test⟩

variable {u v : FieldPair} {ξ η : Smearing}
theorem ylocal (e : u =ᶠ[𝓝 x] v) : yval m u x = yval m v x := by
  rw [yval,yval,e.self_of_nhds,D_congr (e.mono fun _ => congrArg Prod.fst)]

theorem hlocal (e : ξ =ᶠ[𝓝 x] η) : hval m ξ x = hval m η x := by
  rw [hval,hval,e.self_of_nhds,D_congr e]

theorem yblank (m) (e : u =ᶠ[𝓝 x] 0) : yval m u x = 0 := by
  rw [ylocal e,yval]
  simp [D_const]

theorem hblank (m) (e : ξ =ᶠ[𝓝 x] 0) : hval m ξ x = 0 := by
  rw [hlocal e,hval]
  simp [D_zero]

def fringe (d : X3) (p : E) : I3 → E := fun i => d i • p

theorem d_veil (k : SmoothNear a x) (h : SmoothNear f x) (e : x ∈ ball m) :
    D (veil a f) x = a x • D f x + fringe (ℓ m x • D a x) ((ℓ m x)⁻¹ • f x) := by
  funext i
  rw [partial_step]
  unfold veil; bill_diff
  simp only [partial_D,Pi.add_apply,Pi.smul_apply,fringe]
  rw [smul_eq_mul, mul_smul, smul_comm (ℓ ..) (D a x i), smul_inv_smul₀ (Slab.ℓ_pos e).ne']
  abel

theorem yveil (k : SmoothNear a x) (h : SmoothNear u x) (e : x ∈ ball m) :
    yval m (veil a u) x =
      a x • yval m u x + (0, fringe (ℓ m x • D a x) (yval m u x).1, 0) := by
  refine Prod.ext ?_ (Prod.ext (d_veil (f:=fun y => (u y).1) k (by bill_track) e) ?_)
  · simpa [yval,veil] using smul_comm ((ℓ m x)⁻¹) (a x) (u x).1
  · simp [yval,veil]

theorem hveil (k : SmoothNear a x) (h : SmoothNear ξ x) (e : x ∈ ball m) :
    hval m (veil a ξ) x = a x • hval m ξ x + (0, fringe (ℓ m x • D a x) (hval m ξ x).1) := by
  refine Prod.ext ?_ (d_veil k h e)
  simpa [hval,veil] using smul_comm ((ℓ m x)⁻¹) (a x) (ξ x)

theorem fringe_bound (d : X3) (p : E) : ‖fringe d p‖ ≤ ‖d‖ * ‖p‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm d i) (norm_nonneg _))

end

variable {ρ : Pace} {r m : Hy ℝ} {a : Hy (X3 → ℝ)} {x : Hy X3}
theorem Drift.fringe {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Hy X3} (h : Drift ρ 1 d) {p : Hy E} (k : Light r p) :
    Drift ρ r (fringe d p) :=
  (h.factor k.big (by
    ugrow [show Ev (‖Bill.fringe d p‖ ≤ ‖d‖ * ‖p‖) from .of_forall (fringe_bound ..)])).to
      (by ugrow [])

structure Fabric (m : Hy ℝ) (a : Hy (X3 → ℝ)) (x : Hy X3) : Prop where
  loc : Ev (x ∈ ball m)
  smooth : Ev (SmoothNear a x)
  light : Light 1 (a x)
  slope : Light 1 (ℓ m x • D a x)

variable {u : Hy FieldPair} {ξ : Hy Smearing}

namespace Fabric
variable (k : Fabric m a x)
include k

theorem y (h : Ev (SmoothNear u x)) (g : Light r (yval m u x))
    (t : Drift ρ 1 (ℓ m x • D a x)) :
    Duet ρ r (yval m (veil a u) x) (a x • yval m u x) := by
  have i := (k.light.smul g).to (s:=r) (by ugrow [])
  have e := ((k.smooth.and h).and k.loc).mono fun ⟨⟨p,q⟩,c⟩ => yveil p q c
  refine ⟨(i.add (.prod .zero ((k.slope.fringe g.fst).prod .zero))).via (e.mono Eq.symm),
    i, (Drift.zero.prod ((t.fringe g.fst).prod .zero)).via ?_⟩
  filter_upwards [e] with _ d
  rw [d,add_sub_cancel_left]

theorem h (v : Ev (SmoothNear ξ x)) (g : Light r (hval m ξ x))
    (t : Drift ρ 1 (ℓ m x • D a x)) :
    Duet ρ r (hval m (veil a ξ) x) (a x • hval m ξ x) := by
  have i := (k.light.smul g).to (s:=r) (by ugrow [])
  have e := ((k.smooth.and v).and k.loc).mono fun ⟨⟨p,q⟩,c⟩ => hveil p q c
  refine ⟨(i.add (.prod .zero (k.slope.fringe g.fst))).via (e.mono Eq.symm),
    i, (Drift.zero.prod (t.fringe g.fst)).via ?_⟩
  filter_upwards [e] with _ d
  rw [d,add_sub_cancel_left]

theorem y_light (h : Ev (SmoothNear u x)) (g : Light r (yval m u x)) :
    Light r (yval m (veil a u) x) := (k.y h g k.slope).left

theorem h_light (h : Ev (SmoothNear ξ x)) (g : Light r (hval m ξ x)) :
    Light r (hval m (veil a ξ) x) := (k.h h g k.slope).left

end Fabric

/-! ## The partition -/

open Real (log sin cos smoothTransition)
open scoped Real

def pitch (inner : Bool) (t : ℝ) : ℝ :=
  (if inner then cos else sin) (π/2 * smoothTransition t)

def blend (m : ℝ) (x : X3) : ℝ := 2 * log (R x) / log (m⁻¹) - 1/2

def gate (x : X3) : ℝ := smoothTransition (100 * (x ⬝ᵥ x - 3.44))

def mask (m : ℝ) (inner : Bool) (x : X3) : ℝ :=
  gate x * pitch inner (blend m x)

section
variable {m : ℝ} {x : X3}

theorem pitch_smooth (i) : ContDiff ℝ ∞ (pitch i) := by
  have h : ContDiff ℝ ∞ (fun t => π/2 * smoothTransition t) :=
    contDiff_const.mul Real.smoothTransition.contDiff
  cases i
  · exact h.sin
  · exact h.cos

theorem pitch_left (t : ℝ) (h : t ≤ 0) : pitch true t = 1 ∧ pitch false t = 0 := by
  simp [pitch,Real.smoothTransition.zero_of_nonpos h]

theorem pitch_right (t : ℝ) (h : 1 ≤ t) : pitch true t = 0 ∧ pitch false t = 1 := by
  simp [pitch,Real.smoothTransition.one_of_one_le h]

theorem pitch_bound (i t) : |pitch i t| ≤ 1 := by
  cases i
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

theorem blend_smooth (m) : ContDiff ℝ ∞ (blend m) :=
  (((contDiff_const.mul (Slab.smooth_R.log (fun x => (Slab.R_pos x).ne'))).div_const _).sub
    contDiff_const)

theorem gate_smooth : ContDiff ℝ ∞ gate := by
  refine Real.smoothTransition.contDiff.comp (f := fun x : X3 => 100 * (x ⬝ᵥ x - 3.44)) ?_
  have h : ∀ x, SmoothNear (fun x : X3 => 100*(x ⬝ᵥ x - 3.44)) x := by
    intro; unfold dotProduct; bill_track
  exact contDiff_iff_contDiffAt.mpr (fun x => (h x).self_of_nhds)

theorem gate_edge (h : edge ≤ rad x) : gate =ᶠ[𝓝 x] fun _ => 1 := by
  have g : 1.86 < rad x := by
    unfold edge at h; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  filter_upwards [rad_seen g] with y i
  exact Real.smoothTransition.one_of_one_le (by nlinarith [rad_sq y])

theorem gate_off (h : rad x ≤ 1.85) : gate =ᶠ[𝓝 x] 0 := by
  have k : rad x < 1.851 := by linarith
  filter_upwards [rad_cont.continuousAt.eventually (gt_mem_nhds k)] with y i
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [rad_sq y,rad_nonneg y])

theorem mask_smooth (m i) : ContDiff ℝ ∞ (mask m i) :=
  gate_smooth.mul ((pitch_smooth i).comp (blend_smooth _))

theorem mask_sum (h : x ∈ exterior m) : mask m true x ^ 2 + mask m false x ^ 2 = 1 := by
  simp [mask,pitch,(gate_edge (exterior_shell h).1).self_of_nhds,Real.cos_sq_add_sin_sq]

theorem mask_far (m i) : tsupport (mask m i) ⊆ Mass.far := by
  intro x h
  by_contra g
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ h
  filter_upwards [gate_off (le_of_not_gt g)] with y e
  simp [mask,e]

theorem inner_support (p : 0 < m) (k : m < 1) (h : x ∈ tsupport (mask m true)) :
    (m*R x)^4 ≤ m := by
  have g : blend m x ≤ 1 := by
    by_contra! i
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ h
    filter_upwards [(blend_smooth m).continuous.continuousAt.eventually (lt_mem_nhds i)] with y j
    simp [mask,(pitch_right _ (le_of_lt j)).1]
  have z := (div_le_iff₀ (Real.log_pos (one_lt_inv₀ p |>.mpr k))).mp (sub_le_iff_le_add.mp g)
  refine (Real.log_le_log_iff (pow_pos (mul_pos p (Slab.R_pos _)) _) p).mp ?_
  rw [Real.log_inv] at z
  rw [Real.log_pow,Real.log_mul p.ne' (Slab.R_pos x).ne']
  push_cast
  linarith

theorem outer_support (p : 0 < m) (k : m < 1) (h : x ∈ tsupport (mask m false)) :
    m⁻¹ ≤ (R x)^4 := by
  have g : 0 ≤ blend m x := by
    by_contra! i
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ h
    filter_upwards [(blend_smooth m).continuous.continuousAt.eventually (gt_mem_nhds i)] with y j
    simp [mask,(pitch_left _ (le_of_lt j)).2]
  have z := (le_div_iff₀ (Real.log_pos (one_lt_inv₀ p |>.mpr k))).mp (sub_nonneg.mp g)
  refine (Real.log_le_log_iff (inv_pos.mpr p) (pow_pos (Slab.R_pos _) _)).mp ?_
  rw [Real.log_pow]
  push_cast
  linarith

theorem blend_step (m x i) :
    Track (blend m) x (ax i) (blend m x) (2 / log m⁻¹ / R x^2 * x i) := by
  have u : Track R x (ax i) (R x) (x i / R x) :=
    ⟨.of_forall (fun _ => Slab.smooth_R.contDiffAt),rfl,
      congrFun ((stencil_R Set.univ).eval (Set.mem_univ x)) i⟩
  have nz := (Slab.R_pos x).ne'
  have j (q : ℝ) : Track log (R x) q (log (R x)) (q * (R x)⁻¹) := by
    refine ⟨(eventually_ne_nhds nz).mono fun _ => Real.contDiffAt_log.mpr, rfl,?_⟩
    rw [(Real.hasDerivAt_log nz).hasFDerivAt.fderiv]
    rfl
  unfold blend; bill_track
  ring

theorem mask_gradient (i m x) :
    D (mask m i) x =
      pitch i (blend m x) • D gate x +
        (gate x * deriv (pitch i) (blend m x) * 2 / log m⁻¹ / R x^2) • x := by
  funext k
  have p (v) : SmoothNear (pitch i) v := .of_forall fun _ => (pitch_smooth i).contDiffAt
  have g : SmoothNear gate x := .of_forall fun _ => gate_smooth.contDiffAt
  have z := blend_step m x k
  rw [partial_step]
  unfold mask
  bill_diff
  simp only [partial_D,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have e (v) : fderiv ℝ (pitch i) (blend m x) v = v * deriv (pitch i) (blend m x) := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [e]
  ring

end

theorem dpitch_bound (i) (t : Hy ℝ) : deriv (pitch i) t ≲ 1 := by
  rcases caseEv (t ∈ Set.Icc (0:ℝ) 1) with h | h
  · obtain ⟨_,_,u⟩ := isCompact_Icc.exists_near h
    ugrow [bound_near (u.map ((pitch_smooth i).continuous_deriv (by simp)).continuousAt)]
  have e : Ev (deriv (pitch i) t = 0) := by
    filter_upwards [h] with _ a
    rcases not_and_or.mp a with b | b
    · have k : pitch i =ᶠ[𝓝 t] fun _ => if i then 1 else 0 := by
        filter_upwards [gt_mem_nhds (not_le.mp b)] with z c
        cases i
        · exact (pitch_left z (le_of_lt c)).2
        · exact (pitch_left z (le_of_lt c)).1
      rw [k.deriv_eq,deriv_const']
    · have k : pitch i =ᶠ[𝓝 t] fun _ => if i then 0 else 1 := by
        filter_upwards [lt_mem_nhds (not_le.mp b)] with z c
        cases i
        · exact (pitch_right z (le_of_lt c)).2
        · exact (pitch_right z (le_of_lt c)).1
      rw [k.deriv_eq,deriv_const']
  ugrow [e]

theorem gate_deriv_off (e : Ev (edge ≤ rad x)) : Ev (D gate x = 0) :=
  e.mono fun b => (D_congr (gate_edge b)).trans (D_const ..)

theorem gate_d (x : Hy X3) : R x * ‖D gate x‖ ≲ 1 := by
  rcases caseEv (x ∈ fill) with h | h
  · obtain ⟨_,_,u⟩ := fill_compact.exists_near h
    ugrow [bound_near (u.map Slab.smooth_R.continuous.continuousAt),
      bound_near (u.map (smoothAt_D gate_smooth.contDiffAt).continuousAt)]
  vgrow [gate_deriv_off (h.mono fun b => le_of_lt (not_le.mp b))]

structure FineMass (m : Hy ℝ) : Prop where
  pos : Ev (0 < m)
  tiny : m ≺ 1

theorem Shape.fine {d : Hy Data} {p : Hy Params} (h : Shape d p) : FineMass d.m :=
  ⟨h.mass,h.tiny⟩

namespace FineMass
variable (h : FineMass m)
include h

theorem log_far : 1 ≺ log m⁻¹ := by
  by_contra g
  obtain ⟨C,_,c⟩ := show log m⁻¹ ≲ 1 by ugrow [g]
  have i : Ev (m⁻¹ ≤ Real.exp C) := by
    filter_upwards [h.pos,c] with _ p a
    exact (Real.log_le_iff_le_exp (inv_pos.mpr p)).mp
      ((le_abs_self _).trans (by simpa using a))
  apply g
  ugrow [h.pos,h.tiny,i,Bound.const (Real.exp C)]

theorem small : Ev (m < 1) := by ugrow [h.tiny]

theorem inner (i : Ev (x ∈ tsupport (mask m true))) : m * R x ≺ 1 := by
  have a := ((h.pos.and h.small).and i).mono fun ⟨⟨p,k⟩,e⟩ => inner_support p k e
  ugrow [a,h.tiny]

theorem outer (i : Ev (x ∈ tsupport (mask m false))) : 1 ≺ R x := by
  have a := ((h.pos.and h.small).and i).mono fun ⟨⟨p,k⟩,e⟩ => outer_support p k e
  ugrow [a,h.tiny,h.pos]

theorem inner_ball : Ev (tsupport (mask m true) ⊆ ball m) := by
  change Ev (∀ x, x ∈ tsupport (mask m true) → x ∈ ball m)
  exact ev_forall.mpr fun _ => ev_imp.mpr fun k => (base_short (h.inner k)).1

omit h in
theorem gate_price (x : Hy X3) : gate x ≲ 1 := by
  ugrow [show Ev (0 ≤ gate x) from .of_forall (Real.smoothTransition.nonneg _),
    show Ev (gate x ≤ 1) from .of_forall (Real.smoothTransition.le_one _)]

omit h in
theorem pitch_price (m : Hy ℝ) (i) (x : Hy X3) : pitch i (blend m x) ≲ 1 := by
  ugrow [show Ev (|pitch i (blend m x)| ≤ 1) from .of_forall (pitch_bound ..)]

private theorem slow_part (i) (e : Ev (x ∈ ball m)) :
    Dust 1 (ℓ m x • ((gate x * deriv (pitch i) (blend m x) *
      2 / log m⁻¹ / R x^2) • x)) := by
  change ‖_ • (_ • _)‖ ≺₀ _
  vgrow [gate_price x,dpitch_bound i (blend m x),local_bound h.tiny.bound e,h.log_far]

theorem fabric (i) (e : Ev (x ∈ ball m)) : Fabric m (mask m i) x where
  loc := e
  smooth := .of_forall (.of_forall fun _ => (mask_smooth m i).contDiffAt)
  light := by
    unfold mask; exact .of_real (by ugrow [pitch_price m i x,gate_price x])
  slope := by
    have g : Light 1 (ℓ m x • pitch i (blend m x) • D gate x) := by
      change ‖_ • _‖ ≲ _
      vgrow [pitch_price m i x,gate_d x,local_bound h.tiny.bound e]
    exact (g.add (h.slow_part i e).light).via (.of_forall (by intro; rw [mask_gradient,smul_add]))

theorem slow (i) (e : Ev (x ∈ exterior m)) :
    Dust 1 (ℓ m x • D (mask m i) x) := by
  refine (h.slow_part i (e.mono And.left)).via ?_
  filter_upwards [gate_deriv_off (e.mono fun z => (exterior_shell z).1)] with _ p
  rw [mask_gradient,p,smul_zero,zero_add]

end FineMass

/-! ## Unit price pools -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Hy (Set X3)} {f : Hy (X3 → E)}

theorem test_point {U : Set X3} {f : X3 → E} (h : Test U f) (x) :
    SmoothNear f x := .of_forall fun _ => h.smooth.contDiffAt

theorem test_near (h : Ev (Test U f)) (x : Hy X3) :
    Ev (SmoothNear f x) := h.mono fun c => test_point c x

theorem pair_near (h : Ev (PairTest U u)) (x : Hy X3) :
    Ev (SmoothNear u x) := h.mono fun c => test_point c.toTest x

abbrev Pocket (f : Hy (X3 → E)) :=
  Pool fun (x : Hy X3) w => Light w (f x)
abbrev Crumb (f : Hy (X3 → E)) :=
  Pool fun (x : Hy X3) w => Dust w (f x)

theorem drift_of_region (h : Ev (Test U f))
    (k : Pool fun (x : Hy X3) w => Ev (x ∈ U) → Drift ρ w (f x)) :
    Pool fun (x : Hy X3) w => Drift ρ w (f x) := by
  refine k.mono fun x _ i => ?_
  rcases caseEv (x ∈ U) with e | e
  · exact i e
  exact Drift.zero.via ((h.and e).mono fun ⟨c,d⟩ => (c.off d).self_of_nhds.symm)

omit [NormedSpace ℝ E]
theorem Pocket.size (p : Pocket f) : ltwo f ≲ 1 :=
  Pool.ltwo (p.mono fun _ _ h => (h.to (by ugrow [])).big)

theorem Crumb.size (p : Crumb f) : ltwo f ≺ 1 := by
  have h : ltwo f ≺₀ 1 := Pool.ltwo_little (p.mono fun _ _ h => (h.to (by ugrow [])).tiny)
  ugrow [h]

theorem pocket (e : Ev (Integrable (fun x => ‖f x‖^2))) (h : ltwo f ≲ 1) : Pocket f :=
  (Pool.ltwo_bound e).mono fun _ _ g => g.trans (by ugrow [h])

theorem crumb (e : Ev (Integrable (fun x => ‖f x‖^2))) (h : ltwo f ≺ 1) : Crumb f :=
  (Pool.ltwo_bound e).mono fun x w g => show ‖f x‖ ≺₀ w by ugrow [g,h]

theorem y_pocket (h : Ev (PairTest (ball m) u)) :
    Pocket (yval m u) ↔ ‖(yCore m).ι u‖ ≲ 1 := by
  constructor
  · intro p; ugrow [p.size,y_size h]
  · exact fun i => pocket (h.mono fun k => (test_yval k.toTest).norm_sq) (by ugrow [y_size h,i])

theorem h_pocket (h : Ev (Test (ball m) ξ)) :
    Pocket (hval m ξ) ↔ ‖(hCore m).ι ξ‖ ≲ 1 := by
  constructor
  · intro p; ugrow [p.size,h_size h]
  · exact fun i => pocket (h.mono fun k => (test_hval k).norm_sq) (by ugrow [h_size h,i])

theorem y_crumb (h : Ev (PairTest (ball m) u)) :
    Crumb (yval m u) ↔ ‖(yCore m).ι u‖ ≺ 1 := by
  constructor
  · intro p; ugrow [p.size,y_size h]
  · exact fun i => crumb (h.mono fun k => (test_yval k.toTest).norm_sq) (by ugrow [y_size h,i])

end

/-! ## Weak gauge -/

section
variable {m : ℝ} {d : Data} {p : Params} {u : FieldPair} {ξ φ : Smearing}

theorem Data.Ready.q (k : d.Ready p) (h : PairTest (ball d.m) u) :
    ⟪(office.form d p).1 ((yCore d.m).ι u), (yCore d.m).ι u⟫_ℝ =
    book (exterior d.m) ((d.scene p.2).charge (d.atTime p) u) :=
  (desk k.mass).q_form k.menu h h

theorem Data.Ready.c (k : d.Ready p) (h : PairTest (ball d.m) u)
    (a : Test (ball d.m) ξ) :
    ⟪(office.form d p).2 ((yCore d.m).ι u), (hCore d.m).ι ξ⟫_ℝ =
    book (exterior d.m) ((d.scene p.2).credit (d.atTime p) u ξ) :=
  (desk k.mass).c_form k.menu h a

def Scene.dissonance (s : Scene) (t : ℝ) (f : X3 → ℝ) (φ ξ : Smearing) (x : X3) :=
  s.credit t (lifted s.m f φ) ξ x - lDensity s.m φ ξ x

private theorem lblank {x} (h : ξ =ᶠ[𝓝 x] 0) (m : ℝ) (φ) : lDensity m φ ξ x = 0 := by
  simp [lDensity,h.self_of_nhds,strain,D_congr h,D_zero,mdot,tf,Matrix.trace]

theorem quiet {x} (h : ξ =ᶠ[𝓝 x] 0) (s : Scene) (t f φ) :
    s.dissonance t f φ ξ x = 0 := by
  rw [Scene.dissonance,lblank h,Scene.credit,hblank _ h]
  exact sub_eq_zero.mpr (map_zero _)

def noise (d : Data) (p : Params) (φ ξ : Smearing) :=
  ⟪(office.form d p).2 ((yCore d.m).ι (bRaw d.m φ)), (hCore d.m).ι ξ⟫_ℝ - lRaw d.m φ ξ

theorem noise_book (k : d.Ready p) (a : Test (ball d.m) φ) (b : Test (exterior d.m) ξ) :
    noise d p φ ξ =
    book (exterior d.m) ((d.scene p.2).dissonance (d.atTime p) ψ φ ξ) := by
  rw [noise,k.c (test_bRaw (fun _ h => h) a) b.full,lRaw,
    ← book_full (test_lDensity (fun _ h => h) a b.full).integrable,
    book_narrow (Set.subset_univ (exterior d.m)) (fun _ _ e => lblank (b.off e) _ _)]
  book_in
  rfl

theorem noise_add (a : Test (ball d.m) φ)
    {η} (b : Test (ball d.m) ξ) (c : Test (ball d.m) η) :
    noise d p φ (ξ+η) = noise d p φ ξ + noise d p φ η := by
  unfold noise
  rw [(hValid _).map_add b c,inner_add_right,((lRaw_bilin _).right a).add b c]
  ring

def reference (m : ℝ) (inner : Bool) : Scene := if inner then af else hyp m

def weightOf (inner : Bool) : X3 → ℝ := if inner then ψ else fun _ => 1

theorem in_tune (i t) (a : Test (ball m) φ) (b : Test (exterior m) ξ) :
    book (exterior m) ((reference m i).dissonance t (weightOf i) φ ξ) = 0 := by
  cases i
  · have g : Safe (exterior m) (Hyper.lapsing m φ ξ) :=
      ⟨exterior_open m, fun x hx => Hyper.smooth_lapsing hx.1 (test_point a _) (test_point b _),
        _, b.cpt,b.sub,fun x _ h => by simp [Hyper.lapsing,image_eq_zero_of_notMem_tsupport h]⟩
    refine (book_eq ?_).trans g.div_book
    exact fun x hx => sub_eq_iff_eq_add'.mpr (Hyper.weak_hyp hx.1 (test_point a _) (test_point b _) t)
  · have far {x} (h : x ∈ exterior m) : 1.5 < rad x := edge_large.trans_le (exterior_shell h).1
    have g : Safe (exterior m) (lapsing φ ξ) :=
      ⟨exterior_open m, fun x hx => smooth_lapsing (far hx) (test_point a _) (test_point b _),
        _, b.cpt,b.sub,fun x _ h => by simp [lapsing,image_eq_zero_of_notMem_tsupport h]⟩
    refine (book_eq ?_).trans g.div_book
    exact fun x hx => sub_eq_iff_eq_add'.mpr (weak_af (far hx) (test_point a _) (test_point b _) t)

/-- Mask twice. -/
def quilt (m : ℝ) (i) (ξ : Smearing) :=
  veil (mask m i) (veil (mask m i) ξ)

theorem test_mask {U} (k : Test U ξ) (m i) :
    Test U (veil (mask m i) ξ) :=
  (test_veil (mask_smooth m i) k).mono Set.inter_subset_left

theorem noise_eq (a : Test (ball d.m) φ) (b : Test (exterior d.m) ξ) :
    noise d p φ ξ =
      noise d p φ (quilt d.m true ξ) + noise d p φ (quilt d.m false ξ) := by
  unfold quilt
  rw [← noise_add a (test_mask (test_mask b.full _ _) _ _) (test_mask (test_mask b.full _ _) _ _)]
  congr 1
  funext x
  rw [Pi.add_apply,veil,veil,veil,veil,smul_smul,smul_smul,← add_smul]
  by_cases h : x ∈ exterior d.m
  · rw [← sq,← sq,mask_sum h,one_smul]
  · simp [(b.off h).self_of_nhds]

end

theorem book_discrepancy {U : Hy (Set X3)} {f g : Hy (X3 → ℝ)}
    (h : Pool fun (x : Hy X3) w => Ev (x ∈ U) → Dust (w^2) (f x - g x)) :
    book U f - book U g ≺ 1 := by
  have i := book_tiny (U:=U) (f:=fun x => f x - g x) h (fun _ _ k e => (k e).tiny_real)
  simpa only [book_sub] using i

variable {d : Hy Data} {p : Hy Params} {φ : Hy Smearing}

theorem Shape.chord_mask (h : Shape d p) (i) (e : Ev (x ∈ exterior d.m))
    (a : Ev (x ∈ tsupport (mask d.m i))) :
    Chord d p (reference d.m i) (weightOf i) x := by
  cases i
  · exact h.chord_hyp e (h.fine.outer a)
  · exact h.chord_af e (h.fine.inner a)

theorem Shape.quiet (h : Shape d p) (i)
    (a : Ev (Test (ball d.m) φ)) (b : Ev (Test (exterior d.m) ξ))
    (u : Pocket (hval d.m φ)) (v : Pocket (hval d.m ξ)) :
    noise d p φ (quilt d.m i ξ) ≺ 1 := by
  let η : Hy Smearing := quilt d.m i ξ
  let f : Hy (X3 → ℝ) := (d.scene p.2).dissonance (d.atTime p) ψ φ η
  let g : Hy (X3 → ℝ) := (reference d.m i).dissonance (d.atTime p) (weightOf i) φ η
  have eq : Ev (noise d p φ η = book (exterior d.m) f - book (exterior d.m) g) := by
    filter_upwards [a,b,h.ready] with _ k c z
    have e : Test (exterior d.m) η := test_mask (test_mask c _ _) _ _
    rw [noise_book z k e]
    exact (sub_eq_self.mpr (in_tune _ _ k e)).symm
  suffices j : book (exterior d.m) f - book (exterior d.m) g ≺ 1 by ugrow [eq,j]
  apply book_discrepancy
  pool_with [u,v]
  intro x w l m e
  rcases caseEv (x ∈ tsupport (mask d.m i)) with hx | hx
  · have y := h.fine.fabric i (e.mono And.left)
    have c : Light w (hval d.m η x) :=
      y.h_light (test_near (b.mono fun k => test_mask k _ _) x) (y.h_light (test_near b _) m)
    exact ((h.chord_mask i e hx).weak (test_near a _) l c).gap.to (by ugrow [])
  · refine Drift.zero.via ?_
    filter_upwards [hx] with _ k
    have o : η =ᶠ[𝓝 x] 0 := veil_off k
    unfold f g; rw [Bill.quiet o,Bill.quiet o,sub_zero]

theorem Shape.weak (h : Shape d p)
    (a : Ev (Test (ball d.m) φ)) (b : Ev (Test (exterior d.m) ξ))
    (c : ‖(hCore d.m).ι φ‖ ≲ 1) (k : ‖(hCore d.m).ι ξ‖ ≲ 1) :
    noise d p φ ξ ≺ 1 := by
  have i (j) := h.quiet j a b ((h_pocket a).mpr c) ((h_pocket (b.mono Test.full)).mpr k)
  ugrow [(a.and b).mono (fun ⟨u,v⟩ => noise_eq (p:=p) u v),i true,i false]

/-! ## Passing to sides

Masks transport phases to a reference; constraints can be tested
back. Domains of comparison are chosen to contain the transported
phases.
-/

def zone (m : ℝ) (i : Bool) : Set X3 := if i then Mass.far else exterior m
abbrev massOf (m : ℝ) (i) := (reference m i).m

def coverY (m : ℝ) (i) (u : FieldPair) := veil (mask m i) u
def coverH (m : ℝ) (i) (ξ : Smearing) := veil (mask m i) ξ

section

variable {m : ℝ}

theorem ground (m i) : zone m i ⊆ ball (massOf m i) := by
  cases i
  · exact exterior_sub m
  · exact fun x _ => ball_zero x

theorem zone_sub (m i) : exterior m ⊆ zone m i := by
  cases i
  · exact fun _ h => h
  · exact fun _ h => edge_window.1.trans_le (exterior_shell h).1

private theorem AF_rack {x : X3} (e : x ∈ Mass.far) (t : ℝ) :
    af.tag (R x)⁻¹ (tx t x) ∈ rack := by
  have r : 1.5 < rad x := lt_trans (by norm_num : (1.5:ℝ) < 1.85) e
  have r' : 1.5 < rad (sp (tx t x)) := by simpa
  have z := (Slab.R_pos x).ne'
  have p : prism 0 1 (R x)⁻¹ (sp (tx t x)) ∈ Prism.box :=
    Prism.box_prism r' (by norm_num) (by norm_num) (by rw [sp_tx,inv_mul_cancel₀ z]; norm_num)
  rw [af, Prism.project_pane (inv_ne_zero z) (Prism.box_center p) (smooth_schwarz r'), af_pane r']
  exact interior_subset (rack_interior p)

private theorem ref_rack (pos : 0 < m) (small : m ≤ 1)
    (i) {x : X3} (e : x ∈ zone m i) (t : ℝ) :
    (reference m i).tag (R x)⁻¹ (tx t x) ∈ rack := by
  cases i
  · change x ∈ exterior m at e
    have z := (Slab.R_pos x).ne'
    have p : prism m 0 (R x)⁻¹ (sp (tx t x)) ∈ Prism.box := by
      rw [sp_tx]
      exact Prism.box_prism (edge_large.trans_le (exterior_shell e).1)
        (dil_range pos.le small (exterior_shell e).2) (by norm_num)
        (by rw [inv_mul_cancel₀ z]; norm_num)
    change (hyp m).tag _ _ ∈ _
    rw [hyp, Prism.project_pane (inv_ne_zero z) (Prism.box_center p) (smooth_hyper ..),hyp_pane]
    exact interior_subset (rack_interior p)
  · exact AF_rack e t

end

namespace FineMass
variable (h : FineMass m) {i : Bool}
include h

theorem price (e : Ev (x ∈ zone m i)) (t : Hy ℝ) :
    Light 1 ((reference m i).priceAt t x) := by
  have k := ((h.pos.and h.small).and e).mono
    fun ⟨⟨p,b⟩,g⟩ => ref_rack p b.le i g t
  obtain ⟨z,v,n⟩ := rack_compact.exists_near k
  exact bound_near (n.map (smooth_rank (rack_quite v)).continuousAt)

theorem outer_void : Ev (Disjoint (tsupport (mask m false)) fill) := by
  have i : Ev (∀ x ∈ tsupport (mask m false), x ∉ fill) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun k => ?_
    change Ev (¬rad x ≤ edge)
    ugrow [h.outer k,rad_bound x,Bound.const edge]
  exact i.mono fun k => Set.disjoint_left.mpr (fun _ => k _)

theorem zone_fit (i) : Ev (ball m ∩ tsupport (mask m i) ⊆ zone m i) := by
  cases i
  · exact h.outer_void.mono fun k _ ⟨c,d⟩ => ⟨c, Set.disjoint_left.mp k d⟩
  · exact .of_forall fun ⟨_,d⟩ => mask_far _ _ d

theorem home_fit (i) : Ev (ball (massOf m i) ∩ tsupport (mask m i) ⊆ ball m) := by
  cases i
  · exact .of_forall fun p => p.1
  · exact h.inner_ball.mono fun k _ p => k p.2

theorem ytest (a : Ev (PairTest (ball m) u)) (i) :
    Ev (PairTest (zone m i) (coverY m i u)) :=
  (a.and (h.zone_fit i)).mono fun ⟨c,d⟩ => (pair_veil (mask_smooth m i) c).mono d

theorem htest (a : Ev (Test (ball (massOf m i)) ξ)) :
    Ev (Test (ball m) (coverH m i ξ)) :=
  (a.and (h.home_fit i)).mono fun ⟨c,d⟩ => (test_veil (mask_smooth m i) c).mono d

theorem rhythm (e : Ev (x ∈ ball m)) (k : Ev (x ∈ tsupport (mask m i))) :
    Rhythm .tiny m (massOf m i) x := by
  cases i
  · exact Rhythm.same e
  · exact rhythm_short (h.inner k)

theorem ypay (a : Ev (PairTest (ball m) u)) (i) :
    ‖yval (massOf m i) (coverY m i u) x‖ ≲ ‖yval m u x‖ := by
  rcases caseEv (x ∈ ball m ∩ tsupport (mask m i)) with e | e
  · have y := (h.fabric i (e.mono And.left)).y_light (pair_near a _) (.self_norm _)
    exact ((h.rhythm (e.mono And.left) (e.mono And.right)).yval y).right.big
  · refine (Drift.zero.via ?_).big
    filter_upwards [a,e] with _ k z
    exact (yblank _ ((pair_veil (mask_smooth m i) k).off z)).symm

theorem hpay (a : Ev (Test (ball (massOf m i)) ξ)) :
    ‖hval m (coverH m i ξ) x‖ ≲ ‖hval (massOf m i) ξ x‖ := by
  rcases caseEv (x ∈ ball (massOf m i) ∩ tsupport (mask m i)) with e | e
  · have k := ((h.home_fit i).and e).mono fun ⟨z,g⟩ => z g
    exact ((h.fabric i k).h_light (test_near a _)
      ((h.rhythm k (e.mono And.right)).symm.hval (.self_norm _)).right).big
  · refine (Drift.zero.via ?_).big
    filter_upwards [a,e] with _ k z
    exact (hblank _ ((test_veil (mask_smooth m i) k).off z)).symm

theorem ypool (a : Ev (PairTest (ball m) u)) (p : Pocket (yval m u)) (i) :
    Pocket (yval (massOf m i) (coverY m i u)) :=
  p.mono fun _ _ z => z.smaller (h.ypay a i)

theorem hpool (a : Ev (Test (ball (massOf m i)) ξ)) (p : Pocket (hval (massOf m i) ξ)) :
    Pocket (hval m (coverH m i ξ)) :=
  p.mono fun _ _ z => z.smaller (h.hpay a)

theorem y_echo (a : Ev (SmoothNear u x)) (e : Ev (x ∈ exterior m))
    (b : Light r (yval m u x)) (i) :
    Echo r (mask m i x • yval m u x) (yval (massOf m i) (coverY m i u) x) := by
  have k := e.mono And.left
  have d := (h.fabric i k).y a b (h.slow i e)
  refine d.symm.trans ?_
  rcases caseEv (x ∈ tsupport (mask m i)) with z | z
  · exact (h.rhythm k z).yval d.left
  · exact Duet.zero.via (z.mono fun o => (yblank _ (veil_off o)).symm)
      (z.mono fun o => (yblank _ (veil_off o)).symm)

theorem h_echo (a : Ev (SmoothNear ξ x)) (e : Ev (x ∈ exterior m))
    (b : Light r (hval (massOf m i) ξ x)) :
    Echo r (hval m (coverH m i ξ) x) (mask m i x • hval (massOf m i) ξ x) := by
  have k := e.mono And.left
  rcases caseEv (x ∈ tsupport (mask m i)) with z | z
  · have v := (h.rhythm k z).symm.hval b
    exact ((h.fabric i k).h a v.right (h.slow i e)).trans
      ((Duet.refl (h.fabric i k).light).scale v.symm)
  · exact Duet.zero.via (z.mono fun o => (hblank _ (veil_off o)).symm)
      (z.mono fun o => by rw [image_eq_zero_of_notMem_tsupport o,zero_smul])

end FineMass

section
variable {m : ℝ}

theorem credit_left {u : FieldPair} {x} (e : u =ᶠ[𝓝 x] 0) (s : Scene) (t ξ) :
    s.credit t u ξ x = 0 := by
  rw [Scene.credit,yblank _ e,show ((0,0) : Net) = 0 from rfl,map_zero]; rfl

theorem credit_right {ξ : Smearing} {x} (e : ξ =ᶠ[𝓝 x] 0) (s : Scene) (t u) :
    s.credit t u ξ x = 0 := by
  rw [Scene.credit,hblank _ e]
  exact map_zero _

theorem charge_blank {u : FieldPair} {x} (e : u =ᶠ[𝓝 x] 0) (s : Scene) (t) :
    s.charge t u x = 0 := by
  rw [Scene.charge,yblank _ e]
  exact map_zero _

private theorem price_move (f : Price) (c : ℝ) (u : YVal) (v : HVal) :
    f (u,0) (0,c • v) = f (c • u,0) (0,v) := by
  simpa using show f (u,0) (c • (0,v)) = f (c • (u,0)) (0,v) by rw [map_smul,map_smul]; rfl

private theorem price_square (f : Price) (c : ℝ) (u : YVal) :
    f (c • u,0) (c • u,0) = c^2 * f (u,0) (u,0) := by
  rw [show ((c • u,0):Net) = c • (u,0) by simp,map_smul,map_smul]
  simp [sq,mul_assoc]

end

namespace Shape
variable (h : Shape d p) (e : Ev (x ∈ exterior d.m))
include h e
local notation "s" => d.scene (Prod.snd p)
local notation "t" => d.atTime p

theorem q_echo (a : Ev (SmoothNear u x)) (b : Light r (yval d.m u x)) (i) :
    Echo (r*r)
      (mask d.m i x ^2 * (s).charge t u x)
      ((reference d.m i).charge t (coverY d.m i u) x) := by
  rcases caseEv (x ∈ tsupport (mask d.m i)) with z | z
  · have c := h.chord_mask i e z
    have v := h.fine.y_echo a e b i
    exact ((c.score.price.apply (v.prod .zero)).app (v.prod .zero)).via
      (.of_forall (price_square ..)) (.of_forall rfl)
  · exact Duet.zero.via (z.mono fun o => by simp [image_eq_zero_of_notMem_tsupport o])
      (z.mono fun o => (charge_blank (veil_off o) _ _).symm)

theorem c_echo {i} {w : Hy ℝ} (a : Ev (SmoothNear u x)) (b : Light r (yval d.m u x))
    (j : Ev (SmoothNear ξ x)) (k : Light w (hval (massOf d.m i) ξ x)) :
    Echo (r*w)
      ((s).credit t u (coverH d.m i ξ) x)
      ((reference d.m i).credit t (coverY d.m i u) ξ x) := by
  rcases caseEv (x ∈ tsupport (mask d.m i)) with z | z
  · have c := (h.chord_mask i e z).score.price
    have f := h.fine.h_echo j e k
    have v := h.fine.y_echo a e b i
    exact (((c.apply (.prod (.refl b) .zero)).app (.prod .zero f)).via
      (.of_forall rfl) (.of_forall (price_move ..))).trans
      (((Duet.refl c.right).apply (v.prod .zero)).app (.prod .zero (.refl k)))
  · exact Duet.zero.via (z.mono fun o => (credit_right (veil_off o) _ _ _).symm)
      (z.mono fun o => (credit_left (veil_off o) _ _ _).symm)

end Shape

/-! ## Comparing energies and constraints on the two sides -/

theorem book_stitch {U V : Hy (Set X3)} (s : Ev (U ⊆ V)) {f g : Hy (X3 → ℝ)}
    (h : Pool fun x w => Ev (x ∈ U) → Dust (w^2) (f x - g x))
    (k : Pool fun x w => Ev (x ∈ V) → Ev (x ∉ U) → Dust (w^2) (g x)) :
    book U f - book V g ≺ 1 := by
  classical
  have z : Ev (book U f - book V g = book Set.univ (U.indicator f) - book Set.univ (V.indicator g)) :=
    .of_forall (congrArg₂ (·-·) book_cut book_cut)
  suffices y : book Set.univ (U.indicator f) - book Set.univ (V.indicator g) ≺ 1 by ugrow [y,z]
  apply book_discrepancy
  pool_with [h,k]
  intro x w a b _
  rcases caseEv (x ∈ U) with e | e
  · refine (a e).via ?_
    filter_upwards [e,s] with _ c d; simp [c,d c]
  rcases caseEv (x ∈ V) with j | j
  · refine (b j e).neg.via ?_
    filter_upwards [e,j] with _ c d; simp [c,d]
  · refine Drift.zero.via ?_
    filter_upwards [e,j] with _ c d; simp [c,d]

theorem negligible_lone {f : Hy (X3 → ℝ)} (i : Ev (Integrable f))
    (z : Ev (∀ x, 0 ≤ f x)) :
    ((∫ x, f x) ≺ 1) ↔ Pool fun x w => f x ≺₀ w^2 := by
  constructor
  · intro h
    exact (Pool.of_lone i z).mono fun _ _ k => by ugrow [k,h]
  intro h
  have k : (∫ x, f x) ≺₀ 1 :=
    Pool.integral_little (h.mono fun _ _ a => by ugrow [a])
  ugrow [k]

theorem penalty_pocket (a : Ev (PairTest (ball m) u)) :
    (penaltyRaw m u u ≺ 1) ↔
      Pool fun x w => Ev (x ∈ fill) → Dust w (yval m u x) := by
  classical
  let f : Hy (X3 → ℝ) := fill.indicator (fun x => ydot (yval m u x) (yval m u x))
  have j : Ev (Integrable f) := a.mono fun p => (dotY.test (test_yval p.toTest)
    (test_yval p.toTest)).integrable.indicator fill_compact.measurableSet
  have t : (penaltyRaw m u u ≺ 1) ↔ Pool fun x w => f x ≺₀ w^2 := by
    rw [← negligible_lone j (.of_forall (Set.indicator_nonneg (fun _ _ => dotY.nonneg _)))]
    simp only [f,integral_indicator fill_compact.measurableSet,penaltyRaw]
  rw [t]
  have on (x : Hy X3) (e : Ev (x ∈ fill)) : f x ≐ ‖yval m u x‖^2 := by
    have q : Ev (f x = ydot (yval m u x) (yval m u x)) :=
      e.mono fun p => Set.indicator_of_mem p _
    ugrow [q,dotY.size (yval m u x)]
  constructor
  · exact fun h => h.mono fun x w k e => show ‖yval m u x‖ ≺₀ w by ugrow [k,on x e]
  intro h
  refine h.mono fun x w k => ?_
  rcases caseEv (x ∈ fill) with e | e
  · ugrow [(k e).tiny,on x e]
  · ugrow [show Ev (f x = 0) from e.mono fun p => Set.indicator_of_notMem p _]

/-- Inputs for partitioning energy. -/
structure Rehearsal (d : Hy Data) (p : Hy Params) (u : Hy FieldPair) : Prop where
  shape : Shape d p
  test : Ev (PairTest (ball d.m) u)
  pocket : Pocket (yval d.m u)
  fill : penaltyRaw d.m u u ≺ 1
  quiet : ‖(office.form d p).2 ((yCore d.m).ι u)‖ ≺ 1

def partCharge (d : Data) (p : Params) (u : FieldPair) (i) :=
  book (zone d.m i) ((reference d.m i).charge (d.atTime p) (coverY d.m i u))

def totalCharge (d : Data) (p : Params) (u : FieldPair) :=
  ⟪(office.form d p).1 ((yCore d.m).ι u), (yCore d.m).ι u⟫_ℝ

/-- Constraint smallness in a region including the phase support. -/
def Soft (s : Hy Scene) (t : Hy ℝ) (U : Hy (Set X3)) (u : Hy FieldPair) : Prop :=
  ∀ ξ : Hy Smearing, Ev (Test (ball s.m) ξ) → Pocket (hval s.m ξ) →
    book U (s.credit t u ξ) ≺ 1

namespace Rehearsal
variable (h : Rehearsal d p u)
include h

theorem fine : FineMass d.m := h.shape.fine

theorem off_stage :
    Pool fun x w => Ev (x ∉ exterior d.m) → Dust w (yval d.m u x) := by
  refine ((penalty_pocket h.test).mp h.fill).mono fun x w k e => ?_
  rcases caseEv (x ∈ Slab.fill) with c | c
  · exact k c
  refine Drift.zero.via ?_
  filter_upwards [h.test,e,c] with _ p i j
  exact (yblank _ (p.off (fun a => i ⟨a,j⟩))).symm

theorem off_cover (i) :
    Pool fun x w => Ev (x ∉ exterior d.m) → Dust w (yval (massOf d.m i) (coverY d.m i u) x) :=
  h.off_stage.mono fun _ _ k e => (k e).smaller (h.fine.ypay h.test i)

theorem test_cover (i) : Ev (PairTest (zone d.m i) (coverY d.m i u)) :=
  h.fine.ytest h.test i

theorem pocket_cover (i) : Pocket (yval (massOf d.m i) (coverY d.m i u)) :=
  h.fine.ypool h.test h.pocket i

theorem fill_cover (i) :
    penaltyRaw (massOf d.m i) (coverY d.m i u) (coverY d.m i u) ≺ 1 :=
  (penalty_pocket ((h.test_cover i).mono fun k => k.mono (ground ..))).mpr
    ((h.off_cover i).mono fun _ _ k e => k (e.mono fun b a => a.2 b))

theorem soft : Soft (d.scene p.2) (d.atTime p) (exterior d.m) u := by
  intro ξ a b
  have i : ‖(hCore d.m).ι ξ‖ ≲ 1 := (h_pocket a).mp b
  have v : Ev (|book (exterior d.m) ((d.scene p.2).credit (d.atTime p) u ξ)| ≤
      ‖(office.form d p).2 ((yCore d.m).ι u)‖ * ‖(hCore d.m).ι ξ‖) := by
    filter_upwards [h.shape.ready,h.test,a] with _ k j z
    rw [← k.c j z]; exact abs_real_inner_le_norm _ _
  ugrow [i,v,h.quiet]

theorem soft_cover (i) :
    Soft (reference d.m i) (d.atTime p) (zone d.m i) (coverY d.m i u) := by
  intro ξ a b
  have j := h.soft (coverH d.m i ξ) (h.fine.htest a) (h.fine.hpool a b)
  suffices k : book (exterior d.m) ((d.scene p.2).credit (d.atTime p) u (coverH d.m i ξ)) -
      book (zone d.m i) ((reference d.m i).credit (d.atTime p) (coverY d.m i u) ξ) ≺ 1
    by ugrow [k,j]
  refine book_stitch (.of_forall fun a => zone_sub _ _ a) ?_ ?_
  · pool_with [h.pocket,b]
    intro x w l n e
    exact (h.shape.c_echo e (pair_near h.test _) l (test_near a _) n).gap.to (by ugrow [])
  · pool_with [h.off_cover i,b]
    intro x w l n e z
    exact (((h.fine.price e _).eval ((l z).prod .zero)).app (.prod .zero n)).to (by ugrow [])

theorem split : totalCharge d p u - (partCharge d p u true + partCharge d p u false) ≺ 1 := by
  let q : Hy (Bool → X3 → ℝ) := fun i x =>
    mask d.m i x ^2 * (d.scene p.2).charge (d.atTime p) u x
  have e : Ev (totalCharge d p u =
      book (exterior d.m) (q true) + book (exterior d.m) (q false)) := by
    filter_upwards [h.shape.ready,h.test] with _ k a
    rw [totalCharge,k.q a,book_add]
    exact book_eq fun x l => by unfold q; rw [← add_mul,mask_sum l,one_mul]
  have z (i) : book (exterior d.m) (q i) - partCharge d p u i ≺ 1 := by
    refine book_stitch (.of_forall fun c => zone_sub _ _ c) ?_ ?_
    · exact h.pocket.mono fun _ _ l g =>
        (h.shape.q_echo g (pair_near h.test _) l i).gap.to (by ugrow [])
    · exact (h.off_cover i).mono fun _ _ l g f =>
        (((h.fine.price g _).eval ((l f).prod .zero)).app ((l f).light.prod .zero)).to (by ugrow [])
  have a := e.mono fun b =>
    show totalCharge d p u - (partCharge d p u true + partCharge d p u false) =
      (book (exterior d.m) (q true) - partCharge d p u true) +
      (book (exterior d.m) (q false) - partCharge d p u false) from by rw [b]; ring
  ugrow [a,z true,z false]

theorem combine (c : ∀ i, Crumb (yval (massOf d.m i) (coverY d.m i u))) :
    Crumb (yval d.m u) := by
  pool_with [h.off_stage,h.pocket,c true,c false]
  intro x w k l a b
  rcases caseEv (x ∈ exterior d.m) with e | e
  swap; · exact k e
  have v (i) (z : Dust w (yval (massOf d.m i) (coverY d.m i u) x)) :
      Dust w (mask d.m i x • mask d.m i x • yval d.m u x) := by
    have j := (h.shape.fine.y_echo (pair_near h.test _) e l i).gap
    have d : Dust w (mask d.m i x • yval d.m u x) := (j.add z).via (.of_forall (sub_add_cancel ..))
    exact ((h.fine.fabric i (e.mono And.left)).light.scale d).to (by ugrow [])
  refine ((v _ a).add (v _ b)).via ?_
  filter_upwards [e] with _ g
  rw [smul_smul,smul_smul,← add_smul,← sq,← sq, mask_sum g,one_smul]

end Rehearsal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
