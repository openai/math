module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Sources
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsRaysZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Polar launches. Calculus of the thin strip

Geometry of the incoming force near either pole. We use the conormal
estimates of `Strip.Ribbon` on their **slid** sheet.

The calculus here uses germs. At any internal basepoint near launch, append
to ordinary coordinates one more variable, the offset from this sheet
divided by the width there. Conormal jet bounds mean a local factorization
through these augmented coordinates, with ordinary jet bounds on the outer
function. The incoming polar charts give just such a factorization.
This makes differentiation easy: one need only control the action on the
extra coordinate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped RM.Charge Ultra.Grow

open Ultra Micro RM Years MeasureTheory Set Filter
open scoped Real ContDiff Topology ComplexConjugate
open scoped Years.TimePrice FastInstances FastInstances.Normed

open Action.Strip

/-! ## Local factorization -/

section

variable {G E F : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : Hy ESU} {K : Hy (ESU → G)} {b : Budget} {A B : Hy ℝ}
  {f f' : Hy (ESU → E)} {g : Hy (ESU → F)}

/-- Bounded germ in the variables `K`. -/
def In (p : Hy ESU) (K : Hy (ESU → G)) (b : Budget) (A : Hy ℝ)
    (f : Hy (ESU → E)) : Prop :=
  ∃ H : Hy (G → E), AllJetAt b A H (K p) ∧ Ev (f =ᶠ[𝓝 p] H ∘ K)

namespace In

@[charge_adjust] lemma mono (h : In p K b A f) (ha : A ≲[b] B) : In p K b B f :=
  let ⟨_, hj, he⟩ := h
  ⟨_, hj.mono ha, he⟩

lemma mono_budget (h : In p K b A f) {c : Budget} (ha : b ≤ c) : In p K c A f :=
  let ⟨_, hj, he⟩ := h
  ⟨_, hj.mono_budget ha, he⟩

lemma congr (h : In p K b A f) (he : Ev (f' =ᶠ[𝓝 p] f)) : In p K b A f' := by
  obtain ⟨_, hj, eq⟩ := h
  exact ⟨_, hj, (he.and eq).mono (fun ⟨a, b⟩ => a.trans b)⟩

lemma val (h : In p K b A f) : ‖f p‖ ≲[b] A := by
  obtain ⟨H, hj, eq⟩ := h
  have : Ev (‖f p‖ = ‖H (K p)‖) := eq.mono fun h => congrArg _ h.eq_of_nhds
  ugrow [this, hj.val]

lemma const {c : Hy E} (hc : ‖c‖ ≲[b] A) : In p K b A (fun _ => c) :=
  ⟨_, .const hc, .of_forall .rfl⟩

@[charge_rule low] lemma cost_const (c : Hy E) : In p K b ‖c‖ (fun _ => c) :=
  .const .rfl

lemma post (h : In p K b 1 f) {t : Hy (E → F)}
    (ht : AllJetAt b A t (f p)) : In p K b A (fun y => t (f y)) := by
  obtain ⟨_, hj, eq⟩ := h
  refine ⟨_, hj.comp_left (ht.congr_point (eq.mono fun h => h.eq_of_nhds)), ?_⟩
  exact eq.mono fun h => h.mono fun _ hy => congrArg _ hy

lemma id (h : ‖K p‖ ≲[b] 1) : In p K b 1 K :=
  ⟨_, .id h, .of_forall .rfl⟩

lemma extend {K' : Hy (ESU → F)} (h : In p K b A f) (h' : In p K' b 1 K) :
    In p K' b A f :=
  let ⟨_, hj, eq⟩ := h
  (h'.post hj).congr eq

lemma map (h : In p K b A f) (L : E →L[ℝ] F) :
    In p K b A (fun y => L (f y)) :=
  let ⟨_, hj, eq⟩ := h
  ⟨_, hj.map L, eq.mono fun he => he.mono fun _ hy => congrArg _ hy⟩

@[charge_rule] lemma zero : In p K b A (fun _ => (0 : E)) :=
  ⟨_, .zero, .of_forall .rfl⟩

lemma zip {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (h : In p K b A f) (g' : In p K b B g) {C : Hy ℝ} (L : E → F → T)
    (hL : ∀ {H : Hy (G → E)} {J : Hy (G → F)}, AllJetAt b A H (K p) →
      AllJetAt b B J (K p) → AllJetAt b C (fun x => L (H x) (J x)) (K p)) :
    In p K b C (fun y => L (f y) (g y)) :=
  let ⟨_, hj, eq⟩ := h
  let ⟨_, gj, eg⟩ := g'
  ⟨_, hL hj gj, (eq.and eg).mono fun ⟨a, d⟩ =>
    (a.and d).mono fun _ ⟨a, d⟩ => congrArg₂ L a d⟩

@[charge_rule] lemma add (h : In p K b A f) (g' : In p K b A f') :
    In p K b A (fun y => f y + f' y) :=
  h.zip g' (· + ·) AllJetAt.add

@[charge_rule] lemma sub (h : In p K b A f) (g' : In p K b A f') :
    In p K b A (fun y => f y - f' y) :=
  h.zip g' (· - ·) AllJetAt.sub

@[charge_rule] lemma pair (h : In p K b A f) (g' : In p K b A g) :
    In p K b A (fun y => (f y, g y)) :=
  h.zip g' Prod.mk AllJetAt.prodMk

@[charge_rule] lemma smul {r : Hy (ESU → ℝ)} (hr : In p K b A r) (h : In p K b B f) :
    In p K b (A*B) (fun y => r y • f y) :=
  hr.zip h (· • ·) AllJetAt.smul

@[charge_rule] lemma mul {r t : Hy (ESU → ℝ)} (hr : In p K b A r) (h : In p K b B t) :
    In p K b (A*B) (fun y => r y * t y) :=
  hr.smul h

lemma ap {L : Hy (ESU → E →L[ℝ] F)} (hL : In p K b A L) (h : In p K b B f) :
    In p K b (A*B) (fun y => L y (f y)) :=
  hL.zip h (fun R x => R x) AllJetAt.clm_apply

lemma eval {I : Type} [Fintype I] {r : Hy (ESU → I → E)} (h : In p K b A r) (i : I) :
    In p K b A (fun y => r y i) :=
  h.map (ContinuousLinearMap.proj i)

@[charge_rule] lemma neg (h : In p K b A f) : In p K b A (fun y => -f y) :=
  h.map (-.id ℝ E)

@[charge_rule] lemma fst {r : Hy (ESU → E × F)} (h : In p K b A r) :
    In p K b A (fun y => (r y).1) :=
  h.map (.fst ..)

@[charge_rule] lemma snd {r : Hy (ESU → E × F)} (h : In p K b A r) :
    In p K b A (fun y => (r y).2) :=
  h.map (.snd ..)

@[charge_rule] lemma sum {I : Type} {r : Hy (I → ESU → E)} {s : Finset I}
    (h : ∀ i ∈ s, In p K b A (r i)) : In p K b A (fun y => ∑ i ∈ s, r i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {v : Hy (ESU → V 4)}

lemma vf (h : In p K b A f) (hk : Ev (CmAt ESU 1 K p))
    (hv : In p K b B (vfDer v K)) : In p K b (A*B) (vfDer v f) := by
  obtain ⟨H, hj, eq⟩ := h
  have i : In p K b A (fderiv ℝ H ∘ K) := ⟨_, hj.fderiv, .of_forall .rfl⟩
  apply (i.ap hv).congr
  have sm : Ev (ContDiffAt ℝ 1 H (K p)) := by simpa using (hj 1).1
  filter_upwards [hk, eq, sm] with _ hk he sm
  filter_upwards [hk.eventually ESU.reg (by decide), he.eventually_nhds,
    hk.continuousAt.eventually (sm.eventually (by decide))] with y h yhe hm
  rw [vfDer, vfDer, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have he : f =ᶠ[𝓝 y] H ∘ K := yhe
  exact congrArg _ ((frD_congr (M := ESU) _ i he).trans
    (frD_postcomp _ h (hm.differentiableAt one_ne_zero) _))

end In

end

/-- A near-standard basepoint. -/
structure Dot where
  x : Hy ESU
  pt : ESU
  near : Ultra.Near (𝓝 pt) x

namespace Dot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (ESU → E)} {b : Budget} {A B : Hy ℝ}

@[charge_unfold] abbrev Ord (d : Dot) := In (E := E) d.x (ESU.chart d.pt)

variable (d : Dot)

lemma source : Ev (d.x ∈ (ESU.chart d.pt).source) :=
  d.near ((ESU.chart d.pt).open_source.mem_nhds (ESU.mem _))

lemma reg : Ev (CmAt ESU 1 (ESU.chart d.pt) d.x) :=
  d.source.mono fun h => ((ESU.reg.isChart _).cdAt h).cmAt

lemma std {g : ESU → E} (hg : CmAt ESU ∞ g d.pt) : d.Ord b 1 g := by
  let e := ESU.chart d.pt
  have he : ContDiffAt ℝ ∞ (g ∘ e.symm) (e d.pt) := by
    exact hg.chart' d.pt (ESU.mem _)

  refine ⟨_, .of_near he (d.near.map (e.continuousAt (ESU.mem _))), ?_⟩
  exact d.source.mono fun h =>
    (eventually_mem_set.mpr (e.open_source.mem_nhds h)).mono fun _ hy =>
      congrArg g (e.left_inv hy).symm

lemma chart : d.Ord b 1 (ESU.chart d.pt) :=
  d.std ((ESU.reg.isChart _).cdAt (ESU.mem _)).cmAt

variable {d}

lemma Ord.vf {v : Hy (ESU → V 4)} (h : d.Ord b A f) (hv : d.Ord b B v) :
    d.Ord b (A*B) (vfDer v f) := by
  apply In.vf h d.reg
  unfold vfDer
  apply In.sum
  intro i _
  simpa only [mul_one] using (hv.eval i).smul
    (d.std ((((ESU.reg.isChart _).cdAt (ESU.mem d.pt)).cmAt).Ederiv i))
end Dot

def unitV (i : Fin 4) (_ : ESU) : V 4 := Pi.single i 1

lemma vf_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 4) (g : ESU → E) : vfDer (unitV i) g = Ederiv i g := by
  funext x
  simp [vfDer, unitV, Pi.single_apply]

namespace Dot
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (ESU → E)} {b : Budget} {A : Hy ℝ} {d : Dot}

lemma Ord.e (h : d.Ord b A f) (i : Fin 4) : d.Ord b A (Ederiv i f) := by
  have hv : d.Ord b 1 (unitV i) := In.const (.const _)
  simpa only [vf_unit, mul_one] using h.vf hv

lemma Ord.es (h : d.Ord b A f) (is : List (Fin 4)) : d.Ord b A (Ederivs is f) := by
  induction is with
  | nil => exact h
  | cons i _ ih => exact ih.e i

end Dot

/-! ## The two poles -/

def eps (a : Bool) : ℝ := if a then -1 else 1

def pane (a : Bool) (p : ESU) := if a then ESU.mirror p else p

/-- Distance to the pole. -/
def radius (a : Bool) (p : ESU) := ESU.chi (pane a p)

/-- Launch direction in strip coordinates. -/
def angle (a : Bool) (p : ESU) :=
  (radius a p)⁻¹ • S3.log (pane a p).2

/-- Launch momentum. -/
def aim (a : Bool) (p : ESU) := eps a • angle a p

def Open (a : Bool) (p : ESU) : Prop := radius a p ∈ Ioo 0 π

section
variable {k : ℕ∞ω} (a : Bool)

lemma eps_abs : |eps a| = 1 := by cases a <;> simp [eps]
lemma eps_sq : eps a ^ 2 = 1 := by cases a <;> simp [eps]

lemma pane_fst (p : ESU) : (pane a p).1 = p.1 := by cases a <;> rfl
lemma pane_xyz (p : ESU) : S3.xyz (pane a p).2 = S3.xyz p.2 := by
  cases a; · rfl
  exact S3.xyz_mirror _

lemma cd_pane : Cd ESU ESU k (pane a) := by
  cases a; · exact ESU.reg
  exact ESU.cd_mirror

lemma radius_cont : Continuous (radius a) :=
  ESU.continuous_chi.comp (cd_pane (k := 1) a).continuous

variable {a} {p : ESU}

lemma Open.near (hp : Open a p) : ∀ᶠ y in 𝓝 p, Open a y :=
  (radius_cont a).continuousAt (Ioo_mem_nhds hp.1 hp.2)

lemma cmAt_radius_sq (h : radius a p < π) : CmAt ESU k (fun y => radius a y ^ 2) p :=
  (S3.cmAt_chi_sq h).comp p (cd_pane a p).snd

lemma cmAt_pane_log (h : radius a p < π) :
    CmAt ESU k (fun y => S3.log (pane a y).2) p :=
  (S3.cdAt_log h).cmAt.comp p (cd_pane a p).snd

namespace Open

lemma r (h : Open a p) : CmAt ESU k (radius a) p := by
  have H := (cmAt_radius_sq (k := k) h.2).postcomp
    (Real.contDiffAt_sqrt (pow_ne_zero _ h.1.ne'))
  exact H.congr_of_eventuallyEq (Eventually.of_forall fun y => (Real.sqrt_sq (S3.chi_nonneg _)).symm)

lemma θ (h : Open a p) : CmAt ESU k (angle a) p :=
  (h.r.inv h.1.ne').smul (cmAt_pane_log h.2)

lemma n (h : Open a p) : CmAt ESU k (aim a) p :=
  cmAt_const.smul h.θ

lemma rad_angle (h : Open a p) : rad (angle a p) = 1 := by
  rw [angle, rad_smul, S3.rad_log h.2, abs_of_pos (inv_pos.mpr h.1)]
  exact inv_mul_cancel₀ h.1.ne'

lemma rad_aim (h : Open a p) : rad (aim a p) = 1 := by
  rw [aim, rad_smul, eps_abs, h.rad_angle, one_mul]

lemma exp_angle (h : Open a p) :
    S3.exp (radius a p • angle a p) = (pane a p).2 := by
  rw [angle, smul_inv_smul₀ h.1.ne', S3.exp_log h.2]

lemma xyz (h : Open a p) :
    S3.xyz p.2 = Real.sin (radius a p) • angle a p := by
  rw [← pane_xyz a p, ← h.exp_angle, S3.xyz_exp, rad_smul, h.rad_angle,
    mul_one, abs_of_pos h.1, smul_smul, sinc_mul_self]

lemma xyz_i (h : Open a p) (i : Fin 3) :
    S3.xyz p.2 i = Real.sin (radius a p) * angle a p i := by rw [h.xyz]; rfl

end Open

lemma cos_radius (a : Bool) (p : ESU) :
    Real.cos (radius a p) = eps a * ESU.z p := by
  rw [radius, ESU.chi, S3.cos_chi]
  cases a
  · exact (one_mul _).symm
  · rw [show eps true = -1 by rfl, neg_one_mul]
    rfl

lemma z_radius (a : Bool) (p : ESU) :
    S3.z p.2 = eps a * Real.cos (radius a p) := by
  rw [cos_radius, ← mul_assoc, ← sq, eps_sq, one_mul]; rfl

lemma Open.e_radius (h : Open a p) (i : Fin 4) :
    Ederiv i (radius a) p = vecT 0 (aim a p) i := by
  apply mul_left_cancel₀ (neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne')
  calc
    _ = Ederiv i (fun y => Real.cos (radius a y)) p := by
      rw [Ederiv, Ederiv, frD_postcomp _ h.r Real.differentiableAt_cos, fderiv_eq_smul_deriv,
        Real.deriv_cos, smul_eq_mul, mul_comm]
    _ = eps a * Ederiv i ESU.z p := by
      simp only [cos_radius]
      exact frD_const_smul _ ESU.cm_z.cmAt (eps a) i
    _ = _ := by
      rw [Ederiv_z]
      cases i using Fin.cases
      · rw [vecT_zero, vecT_zero, mul_zero, mul_zero]
      · rw [vecT_succ, vecT_succ, Pi.neg_apply, h.xyz_i, aim, Pi.smul_apply, smul_eq_mul]
        ring

end

/-- Optical function prior to any shift in the launch sheet. -/
def tmr (a : Bool) (p : ESU) : ℝ := p.1 - radius a p

section
open Leak
variable {a : Bool} {p : ESU}

lemma Open.e_tmr (h : Open a p) (i : Fin 4) : Ederiv i (tmr a) p =
    (if i = 0 then 1 else 0) - vecT 0 (aim a p) i := by
  rw [← h.e_radius, ← Ederiv_fst p]
  exact frD_sub _ ESU.cm_fst.cmAt h.r i

lemma Open.v_tmr (h : Open a p) (v : ESU → V 4) :
    vfDer v (tmr a) p = v p 0 - space (v p) ⬝ᵥ aim a p := by
  rw [vfDer, Fin.sum_univ_succ]
  simp only [h.e_tmr, vecT_zero, vecT_succ, ite_true, Fin.succ_ne_zero, ite_false, smul_eq_mul,
    sub_zero, mul_one, zero_sub, mul_neg, Finset.sum_neg_distrib]
  rfl

private lemma wedge (u : V 3) (c d : ℝ) : cross3 (c • u) (d • u) = 0 := by
  funext i
  simp only [cross3, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring_nf
  fin_cases i <;> rfl

private lemma zdot (h : Open a p) (i : Fin 4) :
    zGrad i p ⬝ᵥ aim a p =
      packQ (Real.cos (radius a p) • angle a p)
        (-(eps a * Real.sin (radius a p))) i := by
  rw [show zGrad i p ⬝ᵥ _ = _ from congrFun (S3.basis_mulVec p.2 (aim a p)) i,
    S3.basisAt, mulQ, reQ_packQ, imQ_packQ]
  rw [show imQ _ = _ from h.xyz, show reQ _ = _ from z_radius a p,
    aim, wedge, add_zero, zero_smul, zero_add, smul_smul,
    smul_dotProduct, dotProduct_smul, ← rad_sq, h.rad_angle,
    one_pow, smul_eq_mul, smul_eq_mul, mul_one, zero_mul, zero_sub]
  rw [mul_right_comm (eps a), ← sq, eps_sq, one_mul]

def zFactor (z : ZIdx) (a : Bool) (p : ESU) : ℝ := match z with
  | .inl (.inl i) => -angle a p i
  | .inl (.inr _) => 0
  | .inr _ => Real.cos (radius a p)

lemma Open.z_tmr (h : Open a p) (z : ZIdx) :
    vfDer (Z z) (tmr a) p = zFactor z a p * Real.sin (tmr a p) := by
  have hs (s : ℝ) (v : V 4) : space (s • v) = s • space v := rfl
  have h3 (u : V 3) (s : ℝ) : packQ u s 3 = s := rfl
  rw [h.v_tmr, tmr, Real.sin_sub]
  rcases z with (i|i) | _
  all_goals simp only [Z, zFactor, hs, vecT_zero, space_vecT, sub_dotProduct, smul_dotProduct,
    zdot h, packQ_castSucc, h3, Pi.smul_apply, smul_eq_mul, h.xyz_i, z_radius a]
  · ring
  · ring
  · linear_combination (Real.cos (radius a p) ^ 2 * Real.sin p.1 -
      Real.cos (radius a p) * Real.cos p.1 * Real.sin (radius a p)) * eps_sq a

end

section
open scoped Ultra.Auction
variable [Request] [Design] [Scene] [Sparse]

namespace Cost

lemma strap_tone : strap ≤ tone := by
  unfold strap r2
  have h : Huge 0 (d ^ (S 520 : ℝ))⁻¹ := by
    intro x hx; obtain ⟨c,hc⟩ := std_zero_iff.mp hx
    price [hc]
  exact (h.poly_le_iff (Budget.subpow_powers _ _)).mpr
    (huge_M.bound_subpow_iff.mpr (by
      intro x hx p; obtain ⟨c,hc⟩ := std_zero_iff.mp hx; price [hc,p]))

lemma one_r0 : 1 ≲[tone] r0 := by
  have h : r0⁻¹ ≲[tone] 1 :=
    huge_M.bound_subpow_iff.mpr (by
      intro x hx p; obtain ⟨c,hc⟩ := std_zero_iff.mp hx; unfold r0; price [hc,p])
  aprice [h, show Ev (0 < r0) from .of_forall r0_pos]

lemma r0_small : r0 ≺ 1 := by unfold r0; price []

end Cost

def rho [UIdx] (a : Bool) (p : ESU) := radius a p / r0

def Ann [UIdx] (a : Bool) (p : ESU) := rho a p ∈ Icc (1/2) (3/2)

lemma annulus : Ev (∀ a p, Ann a p → Open a p ∧ radius a p ≤ 1) := by
  have h : Ev (1.5 * r0 < 1) := by price [Cost.r0_small]
  filter_upwards [h] with _ h a p hp
  have hu := (div_le_iff₀ r0_pos).mp hp.2
  have hl := (le_div_iff₀ r0_pos).mp hp.1
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hl, hu, h, Real.two_le_pi, r0_pos]

namespace Dot

variable {a : Bool} {d : Dot}

lemma inner (h : Ev (Ann a d.x)) : radius a d.pt < π := by
  refine lt_of_le_of_lt ?_ (show 1 < π by linarith [Real.two_le_pi])
  exact isClosed_Iic.mem_of_tendsto (d.near.map (radius_cont a).continuousAt)
    ((annulus.and h).mono fun ⟨g, h⟩ => (g _ _ h).2)

lemma ord_rho (h : Ev (Ann a d.x)) : d.Ord tone 1 (rho a) := by
  have h2 : d.Ord tone 1 (fun p => (r0⁻¹)^2 * radius a p ^ 2) := by
    charge [d.std (b := tone) (cmAt_radius_sq (inner h))]
    aprice [Cost.one_r0]
  have hq : d.Ord tone 1 (fun p => rho a p ^ 2) := by
    unfold rho
    simpa only [div_eq_inv_mul, mul_pow] using h2
  have hs : d.Ord tone 1 (fun p => √(rho a p ^ 2)) :=
    hq.post (t := Real.sqrt) (.of_compact
      (s := Icc (1/4) 4) isCompact_Icc (fun y hy => Real.contDiffAt_sqrt (by linarith [hy.1])) ?_)
  exact hs.congr (.of_forall (Eventually.of_forall fun y =>
    (Real.sqrt_sq (div_nonneg (S3.chi_nonneg _) r0_pos.le)).symm))
  exact h.mono fun g => ⟨by nlinarith [g.1], by nlinarith [g.1, g.2]⟩

lemma ord_r (h : Ev (Ann a d.x)) : d.Ord tone 1 (radius a) := by
  have hq : d.Ord tone 1 (fun p => r0 * rho a p) := by
    charge [ord_rho h]; aprice [Cost.r0_small]
  exact hq.congr (.of_forall (Eventually.of_forall fun y => by
    beta_reduce; rw [rho, mul_div_cancel₀ _ r0_pos.ne']))

lemma ord_θ (h : Ev (Ann a d.x)) : d.Ord tone 1 (angle a) := by
  have qi : d.Ord tone 1 (fun p => (rho a p)⁻¹) :=
    (ord_rho h).post (t := Inv.inv) (.of_compact isCompact_Icc (fun y hy =>
      contDiffAt_id.inv (by dsimp; linarith [hy.1])) h)
  have ri : d.Ord tone 1 (fun p => r0⁻¹ * (rho a p)⁻¹) := by
    charge [qi]; aprice [Cost.one_r0]
  have ri' : d.Ord tone 1 (fun p => (radius a p)⁻¹) :=
    ri.congr (.of_forall (Eventually.of_forall fun y => by
      beta_reduce; rw [rho, ← mul_inv, mul_div_cancel₀ _ r0_pos.ne']))
  unfold angle
  charge [ri', d.std (b := tone) (cmAt_pane_log (inner h))]; ugrow []

lemma ord_n (h : Ev (Ann a d.x)) : d.Ord tone 1 (aim a) := by
  unfold aim; charge [ord_θ h]; ugrow []

omit [Request] [Design] [Scene] [Sparse]

lemma time {b : Budget} (d : Dot) : d.Ord (E := ℝ) b 1 Prod.fst :=
  d.std ESU.cm_fst.cmAt

lemma Ord.cm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} (h : d.Ord b A f) :
    Ev (CmAt ESU 1 f d.x) := by
  obtain ⟨_, hj, eq⟩ := h
  filter_upwards [d.reg, (hj 1).1, eq] with _ h g e using
    (h.postcomp (by simpa using g)).congr_of_eventuallyEq e

end Dot

/-! ## Conormal germs -/

abbrev Slide := ℝ → V 3 → ℝ

def Small (s : Hy Slide) : Prop :=
  ∀ x : Hy (ℝ × V 3), AllJetAt faint m (Function.uncurry s) x

section
variable [UIdx]

def shim (a : Bool) (s : Slide) (p : ESU) := s p.1 (angle a p)

def lag (a : Bool) (p : ESU) := tmr a p - edgeTime

def skew (a : Bool) (s : Slide) (p : ESU) := lag a p - shim a s p

def gauge (a : Bool) (s : Slide) (p : ESU) := m + |skew a s p|

omit [Sparse] in
lemma skew_eq (a : Bool) (s : Slide) (p : ESU) :
    skew a s p = rim s p.1 (angle a p) - radius a p := by
  unfold skew lag shim tmr rim
  ring

end

/-- A near-standard base point in the polar annulus. -/
structure Lens (a : Bool) (s : Hy Slide) extends Dot where
  ann : Ev (Ann a x)
  small : Small s

lemma Cost.tone_faint : tone ≤ faint := Cost.tone_haze.trans Cost.haze_faint

lemma Cost.edge : edgeTime ≺ 1 := by unfold edgeTime; price []

namespace Lens

variable {a : Bool} {s : Hy Slide}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {A B : Hy ℝ} {f : Hy (ESU → E)}

variable (l : Lens a s)

abbrev w [UIdx] := gauge a s l.x

def u [UIdx] (p : ESU) := l.w⁻¹ * skew a s p

def K [UIdx] (p : ESU) := (ESU.chart l.pt p, l.u p)

@[charge_unfold] abbrev Con := In (E := E) l.x l.K

lemma shim_ord : l.Ord faint m (shim a s) :=
  (l.time.pair ((Dot.ord_θ l.ann).mono_budget Cost.tone_faint)).post (l.small _)

lemma shim_easy : l.Ord tone 1 (shim a s) := by
  obtain ⟨_, hj, eq⟩ := l.shim_ord
  refine ⟨_, fun k => ⟨(hj k).1, ?_⟩, eq⟩
  aprice [(hj k).2, Cost.faint_small]

lemma tmr_ord : l.Ord tone 1 (tmr a) := l.time.sub (Dot.ord_r l.ann)

lemma lag_ord : l.Ord tone 1 (lag a) :=
  l.tmr_ord.sub (.const (by aprice [Cost.edge]))

lemma skew_ord : l.Ord tone 1 (skew a s) := l.lag_ord.sub l.shim_easy

section
omit [Sparse]

lemma pos [UIdx] : 0 < l.w :=
  add_pos_of_pos_of_nonneg m_pos (abs_nonneg _)

lemma wp : Ev (0 < l.w) := .of_forall l.pos

lemma mw : m ≲ l.w := by
  unfold w gauge
  ugrow [show Ev (0 < m) from .of_forall m_pos]

lemma skew_base : skew a s l.x ≲ l.w := by
  unfold w gauge
  ugrow [show Ev (0 < m) from .of_forall m_pos]

end

lemma w_small : l.w ≲[tone] 1 := by
  unfold w gauge
  ugrow [l.skew_ord.val, Cost.faint_small]

lemma u_ord : l.Ord tone l.w⁻¹ l.u := by
  unfold u; charge [l.skew_ord]; ugrow []

lemma reg : Ev (CmAt ESU 1 l.K l.x) := by
  filter_upwards [l.toDot.reg, l.u_ord.cm] with _ h g using h.prodMk g

section
omit [Sparse]

lemma refl : l.Con tone 1 l.K := by
  apply In.id
  unfold K u
  change (fun [UIdx] => max ‖ESU.chart l.pt l.x‖ ‖l.w⁻¹ * skew a s l.x‖) ≲[tone] 1
  aprice [l.skew_base, l.wp, (l.chart (b := tone)).val]

lemma lift (hb : tone ≤ b) (h : l.Ord b A f) : l.Con b A f :=
  h.extend (l.refl.fst.mono_budget hb)

lemma con_skew : l.Con tone l.w (skew a s) := by
  have hu : l.Con tone 1 l.u := l.refl.snd
  have h : l.Con tone l.w (fun p => l.w * l.u p) := by
    charge [hu]; ugrow []
  exact h.congr (.of_forall (Eventually.of_forall fun y =>
    (mul_inv_cancel_left₀ l.pos.ne' _).symm))

end

lemma coarse (h : l.Ord tone A f) : l.Con faint A f :=
  (l.lift le_rfl h).mono_budget Cost.tone_faint

lemma con_lag : l.Con faint l.w (lag a) := by
  have h : l.Con faint l.w (fun p => skew a s p + shim a s p) :=
    (l.con_skew.mono_budget Cost.tone_faint).add
      ((l.lift Cost.tone_faint l.shim_ord).mono (by ugrow [l.mw]))
  simpa only [skew, sub_add_cancel] using h

lemma con_tmr : l.Con faint (N * l.w) (tmr a) := by
  have h : l.Con faint (N * l.w) (fun p => lag a p + edgeTime) := by
    charge [l.con_lag]
    · price []
    · unfold edgeTime
      aprice [l.mw]
  simpa only [lag, sub_add_cancel] using h

lemma con_sin : l.Con faint (N * l.w) (fun p => Real.sin (tmr a p)) := by
  have ct : Continuous (tmr a) :=
    continuous_fst.sub (radius_cont a)
  have cs : ContDiffAt ℝ ∞ Real.sinc (tmr a l.pt) := by
    have e : Real.sinc = fun r => -(deriv S3.cs (r^2)) * 2 := by
      funext r; rw [S3.deriv_cs_sq]; ring
    rw [e]
    exact (((S3.analytic_cs _).deriv.contDiffAt.comp _
      (contDiffAt_id.pow 2)).neg.mul contDiffAt_const)
  have hs : l.Con faint 1 (fun p => Real.sinc (tmr a p)) :=
    (l.coarse l.tmr_ord).post (.of_near cs (l.near.map ct.continuousAt))
  simpa only [one_mul, sinc_mul_self] using hs.mul l.con_tmr

lemma open_ev : Ev (Open a l.x) :=
  (annulus.and l.ann).mono fun ⟨g,h⟩ => (g _ _ h).1

open Leak in
lemma z_tmr (z : ZIdx) : l.Con faint (N * l.w) (vfDer (Z z) (tmr a)) := by
  have hf : l.Ord tone 1 (zFactor z a) := by
    rcases z with (i|i) | _
    · exact ((Dot.ord_θ l.ann).eval i).neg
    · exact In.zero
    · exact (Dot.ord_r l.ann).post (.of_near Real.contDiff_cos.contDiffAt
        (l.near.map (radius_cont a).continuousAt))
  convert ((l.coarse hf).mul l.con_sin).congr
    (l.open_ev.mono fun h => h.near.mono fun _ hy => hy.z_tmr z) using 1
  simp

variable {v : Hy (ESU → V 4)} {l}

lemma Con.raw (h : l.Con b A f) (hb : tone ≤ b) (hv : l.Ord b 1 v) :
    l.Con b (A*l.w⁻¹) (vfDer v f) := by
  have k : l.Ord tone l.w⁻¹ l.K :=
    (l.chart.mono (by aprice [l.w_small, l.wp])).pair l.u_ord
  apply h.vf l.reg
  apply l.lift hb
  simpa only [mul_one] using Dot.Ord.vf (k.mono_budget hb) hv

lemma Con.e (h : l.Con b A f) (hb : tone ≤ b) (i : Fin 4) :
    l.Con b (A*l.w⁻¹) (Ederiv i f) := by
  rw [show (fun [UIdx] => Ederiv i f) = (fun [UIdx] => vfDer (unitV i) f) from
    funext (fun _ => (vf_unit ..).symm)]
  exact h.raw hb (.const (.const _))

lemma Con.tangent (h : l.Con faint A f) (hv : l.Ord faint 1 v)
    (ht : l.Con faint (B*l.w) (vfDer v (tmr a))) (hb : 1 ≲[faint] B) :
    l.Con faint (A*B) (vfDer v f) := by
  have h₁ := l.lift Cost.tone_faint (l.chart.vf hv)
  have h₂ := l.lift Cost.tone_faint (l.shim_ord.vf hv)
  have hk : l.Con faint B (fun p => (vfDer v (ESU.chart l.pt) p,
      l.w⁻¹ * (vfDer v (tmr a) p - vfDer v (shim a s) p))) := by
    charge [h₁, ht, h₂] <;> aprice [l.wp, l.mw, hb]
  apply h.vf l.reg
  apply hk.congr
  filter_upwards [l.toDot.reg, l.tmr_ord.cm, l.shim_ord.cm] with _ hc hf hg
  filter_upwards [hc.eventually ESU.reg (by decide), hf.eventually ESU.reg (by decide),
    hg.eventually ESU.reg (by decide)] with y c d g
  have d' : CmAt ESU 1 (lag a) y := d.sub cmAt_const
  have d'' : CmAt ESU 1 (skew a s) y := d'.sub g
  have e : CmAt ESU 1 l.u y := cmAt_const.mul d''
  have ek (i) : Ederiv i l.K y = (Ederiv i (ESU.chart l.pt) y, Ederiv i l.u y) :=
    frD_prodMk _ c e i
  rw [vfDer, vfDer, vfDer, vfDer, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [ek]
  apply Prod.ext
  · rw [Prod.fst_sum]; rfl
  · rw [Prod.snd_sum]
    simp only [Prod.smul_snd, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : Ederiv i l.u y = l.w⁻¹ * Ederiv i (skew a s) y :=
      frD_const_smul _ d'' l.w⁻¹ i
    rw [he]
    unfold Ederiv skew
    rw [frD_sub _ d' g]
    unfold lag
    rw [frD_sub _ d cmAt_const, frD_const]
    ring

/-! ## From strip charts -/

variable (l)

def chartArg [UIdx] (p : ESU) :=
  ((p.1 : ℝ) - (l.x.1 : ℝ), angle a p - angle a l.x, l.u p - l.u l.x)

lemma con_arg : l.Con tone 1 l.chartArg := by
  have t := l.lift le_rfl (l.time (b := tone))
  have θ := l.lift le_rfl (Dot.ord_θ l.ann)
  have u : l.Con tone 1 l.u := l.refl.snd
  exact (t.sub (.const t.val)).pair
    ((θ.sub (.const θ.val)).pair (u.sub (.const u.val)))

def polarMap [UIdx] := chart s l.x.1 (angle a l.x) (radius a l.x)

omit [Sparse] in
lemma width_eq [UIdx] : width s l.x.1 (angle a l.x) (radius a l.x) = l.w := by
  rw [w, gauge, width, skew_eq]

omit [Sparse] in
lemma polar_arg [UIdx] (p : ESU) (h : Open a p) :
    l.polarMap (l.chartArg p) = pane a p := by
  unfold polarMap chart chartArg
  dsimp only
  rw [add_sub_cancel, add_sub_cancel, h.rad_angle, inv_one, one_smul,
    l.width_eq, mul_sub, u, u, mul_inv_cancel_left₀ l.pos.ne',
    mul_inv_cancel_left₀ l.pos.ne', ← skew_eq, add_sub_cancel, skew_eq, sub_sub_cancel, polar,
    h.exp_angle]
  exact Prod.ext (pane_fst a p).symm rfl

lemma of_band {d : ℕ} (h : Band univ s d f)
    (hx : Ev (radius a l.x ∈ Icc (0.7*r0) (1.3*r0))) :
    l.Con tone (m / l.w ^ d) (f ∘ pane a) := by
  have hp := (h.sharp l.x.1 (angle a l.x) (radius a l.x)
    ((l.open_ev.and hx).mono fun ⟨g, hr⟩ => ⟨trivial, g.rad_angle, hr⟩)).mono_budget Cost.strap_tone
  simp only [width_eq] at hp
  have eq : Ev (0 = l.chartArg l.x) := .of_forall (by intro; simp [chartArg]; rfl)
  apply (l.con_arg.post (t := f ∘ l.polarMap) (hp.congr_point eq)).congr
  exact l.open_ev.mono fun g => g.near.mono fun p h =>
    congrArg f (l.polar_arg p h).symm

end Lens

end

/-! ## Collars of the launch annulus

Nested cutoffs, all smooth even at the poles since supported inside.
We use half-widths .22 (initial split, inside the .25 collar),
.28 (localize outputs for the shift test), .35 (taper the optical
function and fields). -/

lemma shadow (p : Hy ESU) {C : ℝ} (h : Ev (|(p.1 : ℝ)| ≤ C)) :
    ∃ q : ESU, Ultra.Near (𝓝 q) p := by
  have hk : IsCompact ((Icc (-C) C) ×ˢ (@univ S3)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨q, _, h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hk (ultra.map (@p))
    (le_principal_iff.mpr (h.mono fun g => ⟨abs_le.mp g, trivial⟩))
  exact ⟨q, h⟩

def plateau (L R t : ℝ) :=
  Real.smoothTransition (100 * (t-L) + 1) * Real.smoothTransition (100 * (R-t) + 1)

namespace plateau
open Real.smoothTransition

lemma smooth (L R : ℝ) : ContDiff ℝ ∞ (plateau L R) := by
  unfold plateau
  exact ((Real.smoothTransition.contDiff).comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const)).mul
    ((Real.smoothTransition.contDiff).comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const))

lemma mem (L R t : ℝ) : plateau L R t ∈ Icc 0 1 :=
  ⟨mul_nonneg (nonneg _) (nonneg _), (mul_le_of_le_one_left (nonneg _) (le_one _)).trans (le_one _)⟩

lemma one {L R t : ℝ} (h : t ∈ Icc L R) : plateau L R t = 1 := by
  rw [plateau, one_of_one_le (by linarith [h.1]), one_of_one_le (by linarith [h.2]), one_mul]

lemma zero {L R t : ℝ} (h : t ∉ Ioo (L-0.01) (R+0.01)) : plateau L R t = 0 := by
  unfold plateau
  by_cases h' : L-0.01 < t
  · exact mul_eq_zero_of_right _ (zero_of_nonpos (by
      have : ¬t < R+0.01 := fun g => h ⟨h',g⟩
      linarith))
  · rw [zero_of_nonpos (by linarith), zero_mul]

end plateau

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth spatial coefficient with good jets. -/
structure Tile [Request] [Design] [Scene] (f : Hy (ESU → E)) : Prop where
  smooth : Ev (Cm ESU ∞ f)
  space : Ev (∀ p q : ESU, p.2 = q.2 → f p = f q)
  ord (d : Dot) : d.Ord tone 1 f

variable [Request] [Design] [Scene] {f : Hy (ESU → E)}

lemma Tile.per (h : Tile f) : Ev (Per f) :=
  h.space.mono fun g p => g _ p rfl

lemma Tile.coeff (h : Tile f) : Coeff tone 1 f := by
  refine ⟨h.per, fun k => h.smooth.mono (fun g => g.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  intro l p
  let y : Hy ESU := (0,p.2)
  obtain ⟨q,hq⟩ := shadow y (C := 1) (.of_forall (by intro; dsimp [y]; norm_num))
  let d : Dot := ⟨y,q,hq⟩
  have e : Ev (‖Ederivs l f p‖ = ‖Ederivs l f d.x‖) := by
    filter_upwards [h.space] with _ g
    have hy : ESU.shift p.1 d.x = p := Prod.ext (zero_add _) rfl
    have hz := Ederivs_shift p.1 l f d.x
    rw [hy, show (fun z => f (ESU.shift p.1 z)) = f from funext fun z => g _ z rfl] at hz
    rw [hz]
  ugrow [e, ((h.ord d).es l).val]

section
variable [UIdx]

def Patch (a : Bool) (j : ℝ) (p : ESU) := rho a p ∈ Icc (1-j) (1+j)

lemma patch_closed (a : Bool) (j : ℝ) : IsClosed {p | Patch a j p} :=
  isClosed_Icc.preimage ((radius_cont a).div_const r0)

lemma Patch.mono {a : Bool} {j k : ℝ} {p : ESU} (h : Patch a j p) (hk : j ≤ k) : Patch a k p :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

def mask (a : Bool) (j : ℝ) (p : ESU) := plateau (1-j) (1+j) (rho a p)

lemma mask_space (a : Bool) (j : ℝ) {p q : ESU} (h : p.2 = q.2) :
    mask a j p = mask a j q := by
  rcases p with ⟨_,x⟩; rcases q with ⟨_,_⟩; dsimp at h; subst x; cases a <;> rfl

variable {a : Bool} {p : ESU} {i j : ℝ}

lemma Patch.mask (h : Patch a j p) : mask a j p = 1 :=
  plateau.one h

lemma mask_zero (hj : i+0.01 ≤ j) (h : ¬Patch a j p) : mask a i p = 0 :=
  plateau.zero fun ⟨hl,hr⟩ => h ⟨by linarith, by linarith⟩

lemma Patch.ann (h : Patch a j p) (hj : j ≤ 0.5) : Ann a p :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

lemma Patch.near (h : Patch a i p) (hj : i < j) : ∀ᶠ y in 𝓝 p, Patch a j y :=
  ((radius_cont a).div_const r0).continuousAt
    (Icc_mem_nhds (x := rho a p) (by linarith [h.1]) (by linarith [h.2]))

private lemma mask_off (hj : j ≤ 0.4) (h : ¬Ann a p) : ∀ᶠ y in 𝓝 p, mask a j y = 0 :=
  ((patch_closed a 0.5).isOpen_compl.eventually_mem
    (show ¬Patch a 0.5 p from fun g => h (g.ann le_rfl))).mono
    fun _ g => mask_zero (by linarith) g

lemma mask_cmAt (h : Open a p) : CmAt ESU ∞ (mask a j) p :=
  ((h.r).postcomp (contDiffAt_id.div_const r0)).postcomp (plateau.smooth _ _).contDiffAt

end

variable [Sparse] {a : Bool}

lemma masked {j : ℝ} (hj : j ≤ 0.4)
    (h : Ev (∀ p, Open a p → CmAt ESU ∞ f p))
    (hs : Ev (∀ p q : ESU, p.2 = q.2 → f p = f q))
    (ho : ∀ d : Dot, Ev (Ann a d.x) → d.Ord tone 1 f) :
    Tile (fun p => mask a j p • f p) := by
  have hz : Ev (∀ p, ¬Ann a p → (fun y => mask a j y • f y) =ᶠ[𝓝 p] fun _ => 0) :=
    .of_forall fun p hp => (mask_off hj hp).mono fun y g => by beta_reduce; rw [g, zero_smul]
  constructor
  · filter_upwards [h, annulus, hz] with _ h g z p
    by_cases hp : Ann a p
    · have r := (g _ _ hp).1
      exact (mask_cmAt r).smul (h p r)
    exact cmAt_const.congr_of_eventuallyEq (z p hp)
  · filter_upwards [hs] with _ h p q e
    rw [h _ _ e, mask_space a j e]
  · intro d
    by_cases hp : Ev (Ann a d.x)
    · have hh : d.Ord tone 1 (mask a j) :=
        (Dot.ord_rho hp).post (.of_compact isCompact_Icc
          (fun _ _ => (plateau.smooth _ _).contDiffAt) hp)
      simpa only [one_mul] using hh.smul (ho d hp)
    exact In.zero.congr (hz.mp ((ev_not.mpr hp).mono fun g z => z _ g))

lemma tile_mask (a : Bool) {j : ℝ} (hj : j ≤ 0.4) : Tile (mask a j) := by
  simpa only [smul_eq_mul, mul_one] using masked (a := a) (f := fun _ => (1 : ℝ)) hj
    (.of_forall fun _ _ => cmAt_const) (.of_forall fun _ _ _ => rfl)
    (fun _ _ => In.const (.const _))

def tape [UIdx] (a : Bool) (p : ESU) := mask a 0.35 p * radius a p

def vane [UIdx] (a : Bool) (p : ESU) := mask a 0.35 p • aim a p

def drift [UIdx] (a : Bool) (i : Fin 3) (p : ESU) :=
  mask a 0.35 p • (unitV i.succ p + aim a p i • unitV 0 p)

lemma tile_tape (a : Bool) : Tile (tape a) := by
  refine masked (f := radius a) (by norm_num)
    (.of_forall fun _ h => h.r) ?_ (fun _ h => Dot.ord_r h)
  refine .of_forall ?_
  rintro _ ⟨_,_⟩ ⟨_,_⟩ (h : _ = _)
  cases a <;> cases h <;> rfl

lemma tile_vane (a : Bool) : Tile (vane a) := by
  refine masked (f := aim a) (by norm_num)
    (.of_forall fun _ h => h.n) ?_ (fun _ h => Dot.ord_n h)
  refine .of_forall ?_
  rintro _ ⟨_,_⟩ ⟨_,_⟩ h
  cases a <;> cases h <;> rfl

lemma tile_drift (a : Bool) (i : Fin 3) : Tile (drift a i) := by
  unfold drift unitV
  apply masked (by norm_num)
  · exact .of_forall fun _ h => cmAt_const.add ((h.n.apply i).smul cmAt_const)
  · refine .of_forall ?_
    rintro _ ⟨_,_⟩ ⟨_,_⟩ h
    cases a <;> cases h <;> rfl
  · intro d h
    charge [(Dot.ord_n h).eval i] <;> ugrow []

omit [Sparse] in
lemma drift_vf [UIdx] (a : Bool) (i : Fin 3) (g : ESU → E) (p : ESU) :
    vfDer (drift a i) g p =
      mask a 0.35 p • (Ederiv i.succ g p + aim a p i • Ederiv 0 g p) := by
  rw [← vf_unit, ← vf_unit]
  simp only [vfDer, drift, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_smul,
    add_smul, ← Finset.smul_sum, Finset.sum_add_distrib]

lemma Lens.Con.d_drift {s : Hy Slide} {l : Lens a s} {A : Hy ℝ}
    (h : l.Con faint A f) (i : Fin 3) :
    l.Con faint A (vfDer (drift a i) f) := by
  suffices ht : l.Con faint (1*l.w) (vfDer (drift a i) (tmr a)) by
    simpa only [mul_one] using
      h.tangent (((tile_drift a i).ord _).mono_budget Cost.tone_faint) ht .rfl
  apply In.zero.congr
  filter_upwards [l.open_ev] with _ g
  filter_upwards [g.near] with y g
  rw [drift_vf]
  simp [g.e_tmr, vecT_succ]

lemma ann_side : Ev (∀ a p, Ann a p → 0 < eps a * S3.z p.2) := by
  have hr : Ev (1.5*r0 < π/2) := by price [Cost.r0_small, Real.two_le_pi]
  filter_upwards [hr] with _ hr a p hp
  rw [show S3.z p.2 = ESU.z p by rfl, ← cos_radius]
  have hu := (div_le_iff₀ r0_pos).mp hp.2
  have hl := (le_div_iff₀ r0_pos).mp hp.1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, r0_pos], by linarith⟩

lemma drift_tangent (a : Bool) (i : Fin 3) : Ev (IsTangent (drift a i)) := by
  filter_upwards [ann_side] with _ g p h
  have e : ¬Ann a p := fun hp =>
    (g a p hp).ne' (by rw [show S3.z p.2 = ESU.z p by rfl, h, mul_zero])
  rw [drift, (mask_off (by norm_num) e).self_of_nhds]
  simp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force
