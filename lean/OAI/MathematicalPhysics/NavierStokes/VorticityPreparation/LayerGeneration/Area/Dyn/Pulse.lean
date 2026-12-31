module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Area.Dyn.LocalTestForSignedAreaTrace
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.ExactEquationForGraphState
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Z.Play

/-!
# Verifying the generator on a patch
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Area.Dyn

open Set Filter VortexLayer Phys Z Graph
open scoped ContDiff Topology FastNormed FastVector

/-!
## Fast-stage exact equation, varying the viscosity and velocity

Using Graph.§Exact (the same equation as for spectral bounds) we
explicitly isolate the principal diffusion and transport. We also
vary the equation here. This gives convenient criteria for the
hypothesis `Pulsing` of the local barrier argument.
-/

section Response

/-- A frame evaluation point. -/
structure Spot where
  s : Slice
  x : R3

namespace Spot

variable (o : Spot)

/-- Vector direction for diffusion and transport. -/
def P : Mat 3 3 := o.s.K.comp (o.s.A.comp (o.s.C o.x))

/-- Would be the velocity gradient in frame variables. -/
def grad : Vel →L[ℝ] Mat 3 3 :=
  let left := ContinuousLinearMap.compL ℝ R3 R3 R3
  (left o.s.A).comp
    (((o.s.D o.s.C o.x).flip).comp (ContinuousLinearMap.fst ..) +
     (left (o.s.C o.x)).comp (ContinuousLinearMap.snd ..))

/-- Lower-order terms of one diffusion square. -/
def loss (i : Fin 3) (f : R3 → GS) : GS :=
  let d := o.s.driftSq 1 o.x i
  fderiv ℝ f o.x (o.s.K (o.s.A d.1)) + d.2.2 (f o.x) +
    (2 : ℝ) • o.s.noiseStretch 1 o.x i (fderiv ℝ f o.x (o.P (unitVec i)))

def lower (f : R3 → GS) : GS :=
  ∑ i : Fin 3, o.loss i f

/-- Diffusion at unit multiplier. -/
def dose (f : R3 → GS) : GS :=
  heat o.P o.x f + o.lower f

/-- Response to viscosity multiplier c and scaled velocity β. -/
def rate (c : ℝ) (β : Vel) (f : R3 → GS) : GS :=
  c • o.dose f - (fderiv ℝ f o.x (o.P β.1) + stretch (o.grad β) (f o.x))

/-! ### Exact equation -/

lemma rate_congr {f g : R3 → GS} (h : f =ᶠ[𝓝 o.x] g) (c β) :
    o.rate c β f = o.rate c β g := by
  simp only [rate, dose, lower, loss, heat, h.fderiv_eq, h.fderiv.fderiv_eq, h.self_of_nhds]

section

variable {o : Spot} {M : ℝ} (hs : o.s.Regular M) (hf : o.s.f.fast = true)

include hs hf

lemma rate_one : o.s.rate = 1 := by
  simp [Slice.rate, Frame.b, hf, hs.V_pos.ne']

lemma Y_eq (i) : o.s.Y 1 o.x i = o.s.A (o.s.C o.x (unitVec i)) := by
  simp [Slice.Y, Slice.noise, rate_one hs hf]

lemma ds_P (i) : o.s.ds 1 o.x i = o.P (unitVec i) := by
  rw [Slice.ds, Y_eq hs hf]
  rfl

lemma pull_dose (hx : o.x ∈ o.s.f.dom) {u : R3 → GS} (hu : ContDiff ℝ 2 u) :
    o.s.pull o.x ((1 / o.s.f.V) ^ 2 • coordLaplacian u (o.s.F o.x)) = o.dose (o.s.field u) := by
  rw [coordLaplacian, Finset.smul_sum, map_sum, dose, lower, heat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs.pull_square hx 1 i hu, ds_P hs hf, second]
  unfold loss
  dsimp only
  abel

lemma pull_rate (hx : o.x ∈ o.s.f.dom) {u : R3 → GS} (hu : ContDiff ℝ 2 u)
    {V : R3 → R3} (hv : DifferentiableAt ℝ V (o.s.F o.x)) (c : ℝ) :
    o.s.pull o.x (((1 / o.s.f.V) ^ 2 * c) • coordLaplacian u (o.s.F o.x) - Lie V u (o.s.F o.x)) =
      o.rate c (o.s.f.beta o.s.t o.x V) (o.s.field u) := by
  rw [mul_comm _ c, mul_smul, map_sub, map_smul, pull_dose hs hf hx hu,
    hs.pull_vel hx hv hu.contDiffAt]
  rfl

end

/-- As in `Body.Equations.dt_flat`. Here we assume a fast frame and no
impulse/vortex forcing; we pull in a way that spotlights linearity in
the viscosity multiplier and perturbation velocity. -/
lemma exact_dt {p : Window} {I : Set ℝ} {G M : ℝ} (hw : WinBounds p I G M)
    (hf : p.fast = true)
    {b : Body} {g : ℝ → R3 → GS} (h : b.Equations p I g) (hm : b.fm = 0) (hv : b.fw = 0)
    {t c : ℝ} (ht : t ∈ I) (hc : b.ν t = (1 / p.V) ^ 2 * c)
    {x : R3} (hx : x ∈ box p.w p.B 5) :
    HasDerivWithinAt (fun τ => g τ x)
      ((Spot.mk (slice p t) x).rate c (b.beta p t x) (g t)) (I ∩ Ici t) t := by
  let s := slice p t
  have hs := regular_slice hw ht
  have hx' : x ∈ p.dom := hw.sub (box_mono (by norm_num) hx)
  have enc τ (hτ : τ ∈ I) y (hy : y ∈ box p.w p.B 6) : g τ y = b.pulled p τ y := by
    simpa [Body.shift, h.fastδ hf τ hτ] using h.encode τ hτ y hy
  have eq : g t =ᶠ[𝓝 x] b.pulled p t :=
    mem_of_superset (box_nhds hx (by norm_num)) fun y => enc t ht y
  have hl : s.Forcing 1 (b.v t - b.H t) (b.fδ t) x := by
    have : s.f.fast = true := hf
    filter_upwards [box_nhds hx (show (5 : ℝ) < 6 by norm_num)] with y hy
    rw [ite_eq_left this]
    exact (h.lon t ht y hy).trans (ite_eq_left hf)
  have hd u : p.damp t u = 0 := by
    ext; simp [Frame.damp, Frame.damping, hf]
  have hv' := (h.reg_v t ht (p.F t x)).sub (h.reg_H t ht _)
  refine ((h.dt_pull hw ht hx).congr
    (fun τ hτ => enc τ hτ.1 x (box_mono (by norm_num) hx)) eq.self_of_nhds).congr_deriv ?_
  rw [hd, sub_zero, hc, map_add, Body.forcing, hm, hv]
  simp only [Pi.zero_apply]
  rw [hs.pull_forcing hx' hv' (h.reg_fδ t ht _) hl, Slice.lonTerm, ite_eq_left hf, add_zero,
    rate_congr _ eq, Body.pulled_eq]
  exact pull_rate (o := ⟨s, x⟩) hs hf hx' (h.reg_raw.contDiff ht) hv' _

/-! ### Two-side algebra -/

lemma rate_zero (f) : o.rate 0 0 f = 0 := by simp [rate]

lemma rate_step_left (r : ℝ) (c c' : ℝ) (β β' : Vel) (f) :
    o.rate (r • (c - c')) (r • (β - β')) f = r • (o.rate c β f - o.rate c' β' f) := by
  simp only [rate, Prod.smul_fst, Prod.fst_sub, map_smul, map_sub, smul_apply, sub_apply,
    smul_eq_mul, mul_smul, sub_smul, smul_sub, smul_add]
  abel

lemma rate_sub_right (c β) {f g : R3 → GS} (hf : ContDiffAt ℝ 2 f o.x)
    (hg : ContDiffAt ℝ 2 g o.x) :
    o.rate c β (f - g) = o.rate c β f - o.rate c β g := by
  have hd := fderiv_sub (diff_one hf) (diff_one hg)
  have hl : o.lower (f - g) = o.lower f - o.lower g := by
    simp only [lower, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [loss, hd, sub_apply, Pi.sub_apply, map_sub, smul_sub]
    abel
  have hh : heat o.P o.x (f - g) = heat o.P o.x f - heat o.P o.x g := by
    simp only [heat, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [sub_apply, iteratedFDeriv_two_apply] using
      DFunLike.congr_fun (iteratedFDeriv_sub_apply (i := 2) hf hg) (fun _ => o.P (unitVec i))
  simp only [rate, dose, hd, Pi.sub_apply, sub_apply, hl, hh, map_sub, smul_add, smul_sub]
  abel

lemma rate_smul_right (c β) (r : ℝ) (f : R3 → GS) :
    o.rate c β (r • f) = r • o.rate c β f := by
  have hh : heat o.P o.x (r • f) = r • heat o.P o.x f := by
    rw [heat, heat, fderiv_const_smul_field,
      fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ f) r]
    simp only [Pi.smul_apply, smul_apply, ← Finset.smul_sum]
  simp only [rate, dose, lower, loss, hh, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    map_smul, smul_comm (2 : ℝ) r, ← smul_add, ← Finset.smul_sum, smul_comm c r, ← smul_sub]

/-- In a bilinear operation on a field pair: for the first argument, the
leading coefficient. -/
def front : Eye → Bool
  | .side b => b
  | .sec => true

/-- Coupling coefficient. -/
def foot {E : Type*} [AddCommGroup E] [Module ℝ E] (p : TierBudgets) (f : Bool → E) : Eye → E
  | .side _ => 0
  | .sec => step p f

lemma see_rate (p : TierBudgets) (i : Eye) (ζ : Bool → ℝ) (β : Bool → Vel) {f : Bool → R3 → GS}
    (hf : ∀ b, ContDiffAt ℝ 2 (f b) o.x) :
    i.see p (fun b => o.rate (1 + ζ b) (β b) (f b)) =
      o.rate (1 + ζ (front i)) (β (front i)) (i.see p f) +
      o.rate (foot p ζ i) (foot p β i) (f false) := by
  cases i with
  | side b => simp [foot, rate_zero, Eye.see, front]
  | sec =>
    simp only [Eye.see, front, foot, step]
    rw [show ζ true - ζ false = 1 + ζ true - (1 + ζ false) by abel,
      rate_step_left, rate_smul_right, rate_sub_right _ _ _ (hf _) (hf _), ← smul_add,
      sub_add_sub_cancel]

/-! ### The drive and its error -/

def drive (p : TierBudgets) (β : Bool → Vel) : Drive where
  P := o.P
  wind i := (β (front i)).1
  couple i := (foot p β i).1

/-- Error due to viscosity variation and stretching approximation. -/
def miss (ζ : ℝ) (β : Vel) (target : Mat 3 3) (f : R3 → GS) : GS :=
  ζ • o.dose f - stretch (o.grad β - target) (f o.x)

/-- Error relative to the modeled drive. -/
def error (p : TierBudgets) (ζ : Bool → ℝ) (β : Bool → Vel)
    (target : Mat 3 3) (f : Fields GS) (t : ℝ) (i : Eye) : GS :=
  o.lower (f i t) +
    o.miss (ζ (front i)) (β (front i)) target (f i t) +
    o.miss (foot p ζ i) (foot p β i) 0 (f (.side false) t)

lemma law (p : TierBudgets) (ζ : Bool → ℝ) (β : Bool → Vel) (target : Mat 3 3)
    {f : Fields GS} {t : ℝ} {I : Set ℝ}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i t) o.x)
    (hsee : ∀ (i : Eye) s, i.see p (fun b => f (.side b) s) = f i s)
    (dt : ∀ b, HasDerivWithinAt (fun s => f (.side b) s o.x)
      (o.rate (1 + ζ b) (β b) (f (.side b) t)) (I ∩ Ici t) t) :
    (o.drive p β).Law I t o.x f
      (fun i => o.error p ζ β target f t i - stretch target (f i t o.x)) := by
  refine ⟨hf, fun i => ?_⟩
  have d : HasDerivWithinAt (fun s => f i s o.x)
      (i.see p (fun b => o.rate (1 + ζ b) (β b) (f (.side b) t))) (I ∩ Ici t) t := by
    cases i with
    | side b => exact dt b
    | sec =>
      simp_rw [← hsee .sec]
      exact ((dt true).sub (dt false)).const_smul _
  refine d.congr_deriv ?_
  rw [see_rate _ _ _ _ _ (fun _ => hf _), hsee]
  simp only [rate, dose, Drive.op, Drive.drift, Drive.speed, Drive.stir, drive, error, miss,
    map_sub, sub_apply, map_zero, zero_apply, add_smul, one_smul]
  abel

/-! ### Budget -/

/-- Common diffusion costs. -/
structure StateCost (p : TierBudgets) (f : R3 → GS) : Prop where
  state : ‖f o.x‖ ≤ p.T ^ (0.01 : ℝ)
  lower : ‖o.lower f‖ ≤ p.E ^ (-7 : ℝ)
  dose : ‖o.dose f‖ ≤ p.T ^ (0.1 : ℝ)

/-- Velocity and viscosity prices for one mode. -/
structure RateCost (p : TierBudgets) (ζ : ℝ) (β : Vel) (v : R2) (target : Mat 3 3) : Prop where
  visc : ‖ζ‖ ≤ p.E ^ (-7 : ℝ)
  amp : ‖β.1‖ ≤ p.T ^ (-0.04 : ℝ)
  speed : ‖hor (o.P β.1) - v‖ ≤ p.r * p.T ^ (-0.62 : ℝ)
  grad : ‖o.grad β - target‖ ≤ p.E ^ (-7 : ℝ)

/-- A common quantity, observed in one mode. -/
def shared {E : Type*} [Zero E] (v : E) : Eye → E
  | .side _ => v
  | .sec => 0

structure Prices (d : Rigging) (ζ : Bool → ℝ) (β : Bool → Vel)
    (v : R2) (target : Mat 3 3) (f : Fields GS) (t : ℝ) : Prop where
  noise (i : Fin 3) : ‖gauge d (o.P (unitVec i))‖ ≤ d.p.E ^ (-0.4 : ℝ)
  state (i) : o.StateCost d.p (f i t)
  rate (i : Eye) : o.RateCost d.p (i.see d.p ζ) (i.see d.p β) (shared v i) (shared target i)

variable {o : Spot} {p : TierBudgets}

lemma RateCost.miss {ζ : ℝ} {β : Vel} {v target} (hr : o.RateCost p ζ β v target)
    (costs : Costs p) {f} (hf : o.StateCost p f) :
    ‖o.miss ζ β target f‖ ≤ p.E ^ (-6 : ℝ) := by
  unfold Spot.miss
  payfund [hf.state, hf.dose, hr.visc, hr.grad, costs.stretch]

namespace Prices

variable {d : Rigging} {ζ : Bool → ℝ} {β : Bool → Vel}
    {v : R2} {target : Mat 3 3} {f : Fields GS} {t : ℝ}
    (h : o.Prices d ζ β v target f t)

include h

lemma lead (i) : o.RateCost d.p (ζ (front i)) (β (front i)) v target :=
  h.rate (.side (front i))

lemma follow (i) : o.RateCost d.p (foot d.p ζ i) (foot d.p β i) 0 0 := by
  cases i with
  | sec => exact h.rate .sec
  | side _ => constructor <;> simp [foot] <;> payfund []

lemma tuned : (o.drive d.p β).Tuned d v where
  noise := h.noise
  wind i := (h.lead i).amp
  couple i := (h.follow i).amp
  speed i := (h.lead i).speed
  stir i := by simpa only [sub_zero] using! (h.follow i).speed

lemma err (costs : Costs d.p) (i) :
    ‖o.error d.p ζ β target f t i‖ ≤ d.p.E ^ (-5 : ℝ) := by
  unfold error
  payfund [(h.state i).lower, (h.lead i).miss costs (h.state i),
    (h.follow i).miss costs (h.state (.side false))]

end Prices

end Spot

end Response

/-!
## Diffusion directions on a test patch

In the fast frame's anisotropic units, chart changes in all directions
are very small; thus formulas for pulling the physical Laplacian reduce
to frozen diffusion directions up to tiny errors. The derivatives they
involve are available through order two. Importantly these derivatives
cost only fixed powers of mild budgets: they are taken at the vertical
**diffusion length**, not the (much larger) vertical frame unit.
-/

section Noise

/-! ### A test in the experiment -/

variable {d : Rigging} {r : Ripple}

structure Test (R : Run d r) where
  t : ℝ
  a : R3
  x : R3
  ht : t ∈ era d
  ha : 0.601 ≤ d.n.U.hot a
  hx : x ∈ patch d a

namespace Test

variable {R : Run d r} (e : Test R)

lemma dom : e.x ∈ d.U.dom := R.patch_dom e.ha e.hx
lemma lit : e.x ∈ d.litU := le_trans (by norm_num) (R.patch_hot e.ha e.hx)

def s : Slice := ⟨d.fastU, e.t⟩
def spot : Spot := ⟨e.s, e.x⟩

lemma regular : e.s.Regular (d.p.T ^ (0.0001 : ℝ)) :=
  regular_slice (R.bounds e.ha) e.ht

lemma smooth (i) : ContDiffAt ℝ 2 (R.G i e.t) e.x :=
  (R.smooth_patch e.ha i).smooth ⟨e.ht, e.hx⟩

/-! ### Scales

A, converting vector components into frame units, gains in all
directions; in the vertical direction it gains even an inverse power
of V. The vertical direction in the vector formulas will also be
measured in d-units (diffusion length), for which A there is neutral.
-/

lemma down : ‖e.s.f.down e.s.t‖ ≤ d.p.E ^ (-32 : ℝ) := by
  apply e.regular.norm_down.trans
  rw [e.regular.unit_eq]
  change max (d.R e.t)⁻¹ (d.R e.t ^ 2 * d.Q⁻¹) ≤ _
  payfund [R.ok.r_fast e.ht, R.ok.pitch, R.ok.q]

lemma A : ‖e.s.A‖ ≤ d.p.r * d.p.T ^ (0.21 : ℝ) := by
  rw [Slice.A, norm_smul, Real.norm_of_nonneg e.regular.b_pos.le]
  apply (mul_le_mul_of_nonneg_left e.regular.norm_up e.regular.b_pos.le).trans
  change d.p.V⁻¹ * max (d.R e.t) (d.R e.t ^ 2 * d.Q⁻¹)⁻¹ ≤ _
  payfund [R.ok.r_fast e.ht, R.ok.pitch, R.ok.q]

lemma A_vert_eq (v : R3) :
    d.Q⁻¹ * (e.s.A v) 2 = d.fastU.d e.t * v 2 := by
  have h := e.s.K_A_vert e.regular.toFrameScales v
  rw [Frame.d, mul_inv]
  exact (vertScale_2 ..).symm.trans h

lemma A_vert (v : R3) : |(e.s.A v) 2| ≤ d.p.V ^ (-0.1 : ℝ) * ‖v‖ := by
  have hQ : 0 < d.Q := by payfund [R.ok.pitch, R.ok.q]
  rw [inv_mul_eq_iff_eq_mul₀ hQ.ne' |>.mp (e.A_vert_eq v)]
  rw [abs_mul, abs_mul, abs_of_pos hQ, abs_of_pos (show 0 < d.fastU.d e.t from e.regular.d_pos)]
  have : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
  change d.Q * ((d.p.V * d.R e.t ^ 2)⁻¹ * _) ≤ _
  payfund [R.ok.r_fast e.ht, R.ok.pitch, R.ok.q, this]

/-- Convert A vector to derivative units in the flat chart. -/
def byDepth (v : R3) := put (hor (e.s.A v)) (v 2)

lemma byDepth_le (v : R3) : ‖e.byDepth v‖ ≤ 2 * ‖v‖ := by
  apply (norm_put_le ..).trans
  rw [two_mul]
  refine add_le_add ?_ (PiLp.norm_apply_le v 2)
  apply (norm_hor_le _).trans
  payfund [e.A]

lemma K_eq : e.s.K = vertScale d.Q⁻¹ := rfl

lemma depth_convert (v : R3) :
    vertScale (d.fastU.d e.t) (e.byDepth v) = e.s.K (e.s.A v) := by
  rw [byDepth, e.K_eq]
  apply coord_ext <;> simp [A_vert_eq]

/-! ### Frame changes -/

attribute [local trop_rule] ContinuousLinearMap.opNorm_comp_le

lemma jet_C :
    JetBoundAt 2 2 (d.p.E ^ (31 : ℝ)) (fun v => e.s.C (e.x + e.s.K v)) 0 (d.p.tierBudget 114000) := by
  have hk : e.s.K = (e.s.f.ax e.s.t).comp (e.s.f.down e.s.t) :=
    (e.s.f.ax_down e.regular.R_pos.ne').symm
  rw [hk]
  refine (JetBoundAt.precomp (f := fun v => e.s.C (e.x + e.s.f.ax e.s.t v))
    (A := 160 * d.p.tierBudget 113000 ^ 4) (s := (4 * d.p.tierBudget 113000)⁻¹)
    (e.s.f.down e.s.t) ?_ (by payfund [e.down])).weaken (by payfund [])
  rw [map_zero]
  exact (R.bounds e.ha).jet_inverse_L e.ht e.dom 2

lemma C : ‖e.s.C e.x‖ ≤ d.p.tierBudget 114000 := by
  simpa using e.jet_C.norm_le

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma axis (f : R3 → W) :
    fderiv ℝ (fun v => f (e.x + e.s.K v)) = fun v => e.s.D f (e.x + e.s.K v) := by
  have h : e.s.K.IsInvertible := mat_isInvertible.mpr (by
    rw [Slice.K, det_vertScale]
    exact e.regular.k_pos.ne')
  exact funext (fderiv_on_axis h f e.x)

lemma slow {f : R3 → W}
    (hj : JetBoundAt 2 2 (d.p.E ^ (31 : ℝ)) (fun v => f (e.x + e.s.K v)) 0 (d.p.tierBudget 114000)) :
    ‖e.s.D f e.x‖ ≤ d.p.E ^ (-30 : ℝ) ∧
    ‖e.s.D (e.s.D f) e.x‖ ≤ d.p.E ^ (-30 : ℝ) := by
  have h₁ := hj.fderiv_le (by payfund []) (by decide)
  have h₂ := hj.iter_le (by payfund []) le_rfl
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂
  simp only [e.axis, map_zero, add_zero] at h₁ h₂
  norm_num at h₂
  exact ⟨h₁.trans (by payfund []), h₂.trans (by payfund [])⟩

lemma D_C : ‖e.s.D e.s.C e.x‖ ≤ d.p.E ^ (-30 : ℝ) :=
  (e.slow e.jet_C).1

lemma noise_jet (i) :
    JetBoundAt 2 2 (d.p.E ^ (31 : ℝ))
      (fun v => e.s.noise 1 i (e.x + e.s.K v)) 0 (d.p.tierBudget 114000) := by
  have hr : e.s.rate = 1 := Spot.rate_one (o := e.spot) e.regular rfl
  simp only [Slice.noise, hr, mul_one, one_smul]
  exact e.jet_C.map_of_le_one _ (norm_apply_unitVec_le ℝ R3 i)

lemma noise (i) :
    ‖e.s.D (e.s.noise 1 i) e.x‖ ≤ d.p.E ^ (-30 : ℝ) ∧
    ‖e.s.D (e.s.D (e.s.noise 1 i)) e.x‖ ≤ d.p.E ^ (-30 : ℝ) :=
  e.slow (e.noise_jet i)

lemma Y (i) : ‖e.s.Y 1 e.x i‖ ≤ 1 := by
  rw [show e.s.Y 1 e.x i = e.s.A (e.s.C e.x (unitVec i)) from
    Spot.Y_eq (o := e.spot) e.regular rfl i]
  payfund [e.A, e.C, norm_unitVec (𝕜 := ℝ) i]

lemma noiseStretch (i) :
    ‖e.s.noiseStretch 1 e.x i‖ ≤ d.p.E ^ (-29 : ℝ) := by
  rw [Slice.noiseStretch]
  payfund [(e.noise i).1, e.A, R.costs.stretch]

lemma driftSq (i) :
    ‖(e.s.driftSq 1 e.x i).1‖ ≤ d.p.E ^ (-28 : ℝ) ∧
    ‖(e.s.driftSq 1 e.x i).2.2‖ ≤ d.p.E ^ (-28 : ℝ) := by
  dsimp only [Slice.driftSq]
  constructor
  · payfund [(e.noise i).1, e.Y i]
  payfund [(e.noise i).2, e.A, R.costs.stretch, e.Y i, e.noiseStretch i]

/-! ### Noise fits in patch -/

lemma C_unit (i) : ‖e.s.C e.x (unitVec i)‖ ≤ d.p.tierBudget 115000 := by
  payfund [e.C, norm_unitVec (𝕜 := ℝ) i]

lemma gauge_K (u : R3) :
    gauge d (e.s.K u) = put (d.p.E • hor u) (d.p.E ^ 9 * u 2) := by
  have hQ : 0 < d.Q := by payfund [R.ok.q, R.ok.pitch]
  apply coord_ext
  · simp [gauge, e.K_eq]
  simp [gauge, e.K_eq]
  field_simp

lemma patch_fit (i) : ‖gauge d (e.spot.P (unitVec i))‖ ≤ d.p.E ^ (-0.4 : ℝ) := by
  let v := e.s.C e.x (unitVec i)
  have hv : ‖v‖ ≤ d.p.tierBudget 115000 := e.C_unit i
  change ‖gauge d (e.s.K (e.s.A v))‖ ≤ _
  rw [e.gauge_K]
  apply (norm_put_le ..).trans
  rw [abs_mul, abs_of_pos (by payfund [] : 0 < d.p.E ^ 9)]
  payfund [hv, e.A, norm_hor_le (e.s.A v), e.A_vert v]

/-! ### Diffusion price -/

lemma value (i) : ‖R.G i e.t e.x‖ ≤ d.p.T ^ (0.01 : ℝ) :=
  (R.jet e.ht (R.patch_hot e.ha e.hx) i).norm_le

/-- Derivatives in the depth units of the spectral stage. -/
def sample (i) := Principal.sample 0 (d.fastU.d e.t) (R.G i e.t) e.x

lemma grad (i) (u) :
    fderiv ℝ (R.G i e.t) e.x (vertScale (d.fastU.d e.t) u) = (e.sample i).2.1 u := rfl

lemma jet (i) :
    max ‖(e.sample i).2.1‖ ‖(e.sample i).2.2‖ ≤ d.p.T ^ (0.02 : ℝ) := by
  apply (norm_snd_le (e.sample i)).trans
  refine (Principal.sample_norm _ (e.smooth i) (R.jet e.ht (R.patch_hot e.ha e.hx) i)).trans ?_
  payfund []

lemma P_apply (u) : e.spot.P u = e.s.K (e.s.A (e.s.C e.x u)) := rfl

lemma loss (i j) : ‖e.spot.loss j (R.G i e.t)‖ ≤ d.p.E ^ (-10 : ℝ) := by
  unfold Spot.loss
  rw [e.P_apply]
  dsimp only [spot]
  rw [← e.depth_convert, ← e.depth_convert, e.grad, e.grad]
  payfund [e.value i, (max_le_iff.mp (e.jet i)).1, e.C_unit j, e.noiseStretch j, e.driftSq j,
    e.byDepth_le (e.s.driftSq 1 e.x j).1, e.byDepth_le (e.s.C e.x (unitVec j))]

private lemma heat_term (i j) :
    ‖fderiv ℝ (fderiv ℝ (R.G i e.t)) e.x
      (e.spot.P (unitVec j)) (e.spot.P (unitVec j))‖ ≤ d.p.T ^ (0.03 : ℝ) := by
  rw [e.P_apply, ← e.depth_convert]
  let v := e.byDepth (e.s.C e.x (unitVec j))
  change ‖(e.sample i).2.2 v v‖ ≤ _
  payfund [(max_le_iff.mp (e.jet i)).2, e.C_unit j, e.byDepth_le (e.s.C e.x (unitVec j))]

lemma lower (i) : ‖e.spot.lower (R.G i e.t)‖ ≤ d.p.E ^ (-7 : ℝ) := by
  apply (norm_sum_le_of_le _ (fun j _ => e.loss i j)).trans
  norm_num
  payfund []

lemma state (i) : e.spot.StateCost d.p (R.G i e.t) where
  state := e.value i
  lower := e.lower i
  dose := by
    have hh : ‖heat e.spot.P e.spot.x (R.G i e.t)‖ ≤ d.p.T ^ (0.04 : ℝ) := by
      apply (norm_sum_le_of_le _ (fun j _ => e.heat_term i j)).trans
      norm_num
      payfund []
    unfold Spot.dose
    payfund [hh, e.lower i]

end Test

end Noise

/-!
## Fast velocity pricing

The spectator controls horizontal wave motion. In the frame,
horizontal velocity is close enough to the nominal velocity,
even allowing for incident wind. And stretching is substantially
more accurate than velocity: it is almost precisely shear at the
nominal rate.

Details:
* `β` = scaled velocity and its Frame-derivative. The velocity is
  small in physical coordinates.
* `Fast.model` compares both to nominal spectator, with velocity
  accurate to a power of T and its derivative to much higher accuracy.
* Thus it all comes down to properties of the nominal velocity;
  in particular after pulling it into the frame its horizontal part
  is exactly the ripple.
* Remainder: vertical stretched output is tiny because in that direction
  the velocity conversion from physical to frame gains even a V power.

This completes pricing the exact PDE.
-/

section Pulse

variable {d : Rigging} {r : Ripple}

namespace Run

variable (R : Run d r)

lemma unit (b) : |R.param b| ≤ 1 :=
  (show |R.param b| ≤ 0.85 from R.hit b).trans (by norm_num)

/-- Viscosity excess over 1. -/
def ζ (b : Bool) := (R.s.pt (R.param b)).ζ

lemma ζ_le (i : Eye) : ‖i.see d.p R.ζ‖ ≤ d.p.E ^ (-7 : ℝ) := by
  cases i with
  | side b => exact (R.scan _ (R.unit b)).ζ.trans (by payfund [])
  | sec =>
    change |step d.p (fun b => (R.s.pt (d.p.pair R.u b)).ζ)| ≤ _
    rw [step_unit (f := fun v => (R.s.pt v).ζ) d.p R.u R.s.base.ζ R.s.tan.ζ (fun _ => rfl)]
    apply (abs_sub ..).trans
    payfund [(R.scan 1 (by simp)).ζ, (R.scan 0 (by simp)).ζ]

end Run

namespace Test

variable {R : Run d r} (e : Test R)

/-- Actual relative velocity. -/
def rel (b : Bool) : R3 → R3 := R.f.v (R.param b) e.t - d.H e.t

def β (b : Bool) : Vel := d.fastU.beta e.t e.x (e.rel b)

lemma exact_dt (b) :
    HasDerivWithinAt (fun s => R.G (.side b) s e.x)
      (e.spot.rate (1 + R.ζ b) (e.β b) (R.G (.side b) e.t)) (era d ∩ Ici e.t) e.t := by
  refine Spot.exact_dt (R.bounds e.ha) rfl (R.equations e.ha b) rfl rfl e.ht ?_
    (box_mono (by norm_num) (patch_box R.ok _ e.hx))
  change R.f.ν _ = (1 / d.p.V) ^ 2 * (1 + R.ζ b)
  rw [R.early.viscosity, Input.ν, Real.rpow_neg (by payfund []), Real.rpow_two,
    one_div, inv_pow, Run.ζ]

lemma velocity (i : Eye) : ‖i.see d.p e.β‖ ≤ d.p.T ^ (-0.05 : ℝ) :=
  i.see_along R.hit (R.early.fastU.velocity e.t e.ht e.x e.lit)

/-! ### Spectator model -/

lemma start_le : start ≤ e.t := (show start ≤ release by norm_num [start, release]).trans e.ht.1

def nominal : Vel := d.fastU.beta e.t e.x (r.u d e.t)

lemma diff_nominal : Differentiable ℝ (r.u d e.t) :=
  fun _ => R.ripple.ideal.u_reg.diff (by simp) ⟨⟨e.start_le, e.ht.2⟩, mem_univ _⟩

open Spot (shared)

def delta (i : Eye) := i.see d.p e.β - shared e.nominal i

lemma delta_le (i) :
    ‖(e.delta i).1‖ ≤ d.p.T ^ (-0.9 : ℝ) ∧ ‖(e.delta i).2‖ ≤ d.p.E ^ (-19 : ℝ) := by
  have sh : i.see d.p (fun _ => e.nominal) = shared e.nominal i := by
    cases i
    · rfl
    · exact step_const ..
  rw [delta, ← sh, ← i.see_sub]
  exact i.see_along R.hit (R.early.fastU.model e.t e.ht e.x e.lit)

lemma nominal_wave :
    r.v d e.t = fun x => hor (e.s.A (e.s.vel (r.u d e.t) x).1) := by
  funext x
  change hor (e.s.f.ax e.s.t (e.s.C x (r.u d e.t (e.s.F x)))) = _
  rw [← e.regular.b_vel]
  simp [Chart.ax, Slice.A, Frame.up]

lemma nominal_speed :
    hor (e.spot.P e.nominal.1) = r.v d e.t e.x := by
  rw [e.nominal_wave, e.P_apply, e.K_eq, hor_vertScale]
  rfl

lemma nominal_grad (u : R3) :
    hor (e.spot.grad e.nominal u) = fderiv ℝ (r.v d e.t) e.x (e.s.K u) := by
  have hd := R.ripple.good.v.reg.diff (by simp) ⟨e.ht, e.dom⟩
  rw [e.nominal_wave] at hd ⊢
  have hv := e.regular.deriv_vel e.dom (e.diff_nominal _) u
  exact ((hv.map e.s.A).map hor).unique (hd.hasFDerivAt.hasLineDerivAt _)

/-! ### Freezing on the patch -/

def wave := r.v d e.t e.a

def target := shear (r.vp d e.t e.a)

lemma wave_err (i) :
    ‖hor (e.spot.P (shared e.nominal i).1) - shared e.wave i‖ ≤ d.p.E ^ (-10 : ℝ) := by
  cases i
  · rw [shared, shared, e.nominal_speed]
    exact R.frozen e.ha e.ht e.hx R.ripple.good.v
  · simp [shared]
    payfund []

lemma target_vert (i) (u : R3) : shared e.target i u 2 = 0 := by
  cases i <;> simp [shared, target, shear_apply]

lemma shear_err (i) {u : R3} (hu : ‖u‖ = 1) :
    ‖hor (e.spot.grad (shared e.nominal i) u) - hor (shared e.target i u)‖ ≤
      d.p.E ^ (-9 : ℝ) := by
  cases i
  · rw [shared, shared, e.nominal_grad, e.K_eq, target, shear_apply, map_smul, hor_put]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (u 2 • r.vp d e.t e.x) _).trans
    rw [← smul_sub]
    refine (add_le_add (R.ripple.good.v.deriv_shear e.ht e.dom _ u) le_rfl).trans ?_
    payfund [hu, norm_hor_le u, R.frozen e.ha e.ht e.hx R.ripple.good.vp, PiLp.norm_apply_le u 2]
  · simp [shared]
    payfund []

lemma grad_apply (β : Vel) (u) :
    e.spot.grad β u = e.s.A (e.s.D e.s.C e.x u β.1 + e.s.C e.x (β.2 u)) := rfl

lemma speed (i : Eye) :
    ‖hor (e.spot.P (i.see d.p e.β).1) - shared e.wave i‖ ≤ d.p.r * d.p.T ^ (-0.62 : ℝ) := by
  have hh : ‖hor (e.spot.P (e.delta i).1)‖ ≤ d.p.r * d.p.T ^ (-0.64 : ℝ) := by
    rw [e.P_apply, e.K_eq, hor_vertScale]
    apply (norm_hor_le _).trans
    payfund [e.A, e.C, (e.delta_le i).1]
  rw [delta, Prod.fst_sub, map_sub, map_sub] at hh
  apply (norm_sub_le_norm_sub_add_norm_sub _ (hor (e.spot.P (shared e.nominal i).1)) _).trans
  payfund [hh, e.wave_err i]

lemma grad_delta (i) {u : R3} (hu : ‖u‖ = 1) :
    ‖hor (e.spot.grad (e.delta i) u)‖ ≤ d.p.E ^ (-12 : ℝ) := by
  apply (norm_hor_le _).trans
  rw [e.grad_apply]
  payfund [hu, e.A, e.C, e.D_C, e.delta_le i]

lemma grad_vert (i : Eye) {u : R3} (hu : ‖u‖ = 1) :
    |e.spot.grad (i.see d.p e.β) u 2| ≤ d.p.E ^ (-12 : ℝ) := by
  rw [e.grad_apply]
  apply (e.A_vert _).trans
  have h := e.velocity i
  payfund [hu, e.D_C, e.C, (norm_fst_le _).trans h, (norm_snd_le _).trans h]

lemma grad_err (i : Eye) :
    ‖e.spot.grad (i.see d.p e.β) - shared e.target i‖ ≤ d.p.E ^ (-7 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by payfund []) (fun u hu => ?_)
  have split (v : R3) : ‖v‖ ≤ ‖hor v‖ + |v 2| := by simpa using norm_put_le (hor v) (v 2)
  have hh := e.grad_delta i hu
  rw [delta, map_sub, sub_apply, map_sub] at hh
  apply (split _).trans
  rw [sub_apply, map_sub, PiLp.sub_apply, e.target_vert, sub_zero]
  apply (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add hh (e.shear_err i hu)))
    (e.grad_vert i hu)).trans
  payfund []

lemma prices : e.spot.Prices d R.ζ e.β e.wave e.target R.G e.t where
  noise := e.patch_fit
  state := e.state
  rate i := {
    visc := R.ζ_le i
    amp := (norm_fst_le _).trans ((e.velocity i).trans (by payfund []))
    speed := e.speed i
    grad := e.grad_err i
  }

end Test

lemma Run.pulsing (R : Run d r) : R.Pulsing := by
  intro a ha t ht x hx
  let e : Test R := ⟨t, a, x, ht, ha, hx⟩
  refine ⟨_, _, e.prices.tuned, e.prices.err R.costs, ?_⟩
  exact e.spot.law (t := e.t) _ _ _ e.target e.smooth (fun _ _ => rfl) e.exact_dt

end Pulse

end VorticityPreparation.LayerGeneration.Area.Dyn

end

end OAI.MathematicalPhysics.NavierStokes
