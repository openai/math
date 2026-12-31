module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton.Jacobi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectExteriorTNewtonQuartic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The tilted circle and its quartic approximation

Here we start at the unit circle and continue to small parameters.
We evaluate the quartic ansatz from `Quartic` on the half-circle for pure tilt;
since it solves the equations up to fifth-order error it also differs from the
actual solution of the half-circle problem by a fifth-order error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ADS.Ext.T.Newton
open Newton.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

/-! ## More ultrapower estimates -/

-- Convergence (standard part).

scoped notation:50 x:51 " ⇝₀ " y:51 => Near (𝓝 y) x

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {x x' y y' : Hy E} {a : E} {r t : Hy ℝ}

def Close (r : Hy ℝ) (x y : Hy E) : Prop := ‖x-y‖ ≲ r

namespace Close

lemma bound (h : Close r x y) : ‖x-y‖ ≲ r := h

lemma of_eq (h : Ev (x = y)) : Close r x y :=
  Bound.zero.qto (h.mono fun e => by dsimp only; rw [e, sub_self, norm_zero])

lemma refl (x : Hy E) : Close r x x := of_eq (.of_forall rfl)

lemma symm (h : Close r x y) : Close r y x :=
  h.bound.qto (.of_forall (norm_sub_rev ..))

lemma trans (h : Close r x y) (g : Close r y x') : Close r x x' :=
  (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))).trans
    (h.bound.add g.bound)

lemma shift (h : Close r x y) (he : Ev (x-y = x'-y')) : Close r x' y' :=
  h.bound.qto (he.mono fun e => congrArg norm e)

lemma weaken (h : Close r x y) (hr : r ≲ t) : Close t x y :=
  h.bound.trans hr

lemma scalar {x y : Hy ℝ} (h : Close r x y) : x-y ≲ r :=
  (abs_same _).2.trans h.bound

lemma real {x y : Hy ℝ} (h : x-y ≲ r) : Close r x y :=
  h.abs

lemma pair {z w : Hy F} (h : Close r x y) (g : Close r z w) :
    Close r (x,z) (y,w) :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))).trans
    (h.bound.add g.bound)

lemma near (h : Close r x y) (hy : y ⇝₀ a) (hr : r ≺ 1) : x ⇝₀ a :=
  hy.trans_dist (((h.symm.bound.trans_strict hr).qzero).congr (.of_forall (dist_eq_norm ..).symm))

lemma map [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : Close r x y) (L : E →L[ℝ] F) : Close r (L x) (L y) :=
  ((Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (L.le_opNorm ..))).trans
    (h.bound.const_mul ‖L‖)).qto (.of_forall (congrArg norm (map_sub ..)))

lemma push [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
    (h : Close r x y) (hx : x ⇝₀ a) (hy : y ⇝₀ a) (hf : ContDiffAt ℝ 1 f a) :
    Close r (f x) (f y) := by
  obtain ⟨K,s,hs,hK⟩ := hf.exists_lipschitzOnWith
  exact (Bound.of_le (.of_forall (norm_nonneg _))
    (((hx.mem hs).and (hy.mem hs)).mono fun e => hK.norm_sub_le e.1 e.2)).trans
      (h.bound.const_mul K)

lemma complex {x y : Hy ℂ} (hr : Close r x.re y.re) (hi : Close r x.im y.im) :
    Close r x y :=
  (hr.pair hi).map Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma pi {ι : Type} [Fintype ι] {x y : Hy (ι → E)} (h : ∀ i, Close r (x i) (y i)) :
    Close r x y := by
  have hs : ∑ i, ‖x i - y i‖ ≲ r :=
    Bound.sum (f := fun i => ‖x i - y i‖) (fun i _ => (h i).bound)
  refine (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)).trans hs
  intro j
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    (fun i => Finset.single_le_sum (f := fun k => ‖x k - y k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

end Close

lemma trail_peak (f : Hy (Trail E)) : ∃ s : Hy Arc, Ev (‖f s‖ = ‖f‖) := by
  have : Ev (∃ s, ‖f s‖ = ‖f‖) := by
    refine .of_forall ?_
    intro i
    obtain ⟨s, _, h⟩ := isCompact_univ.exists_isMaxOn
      ⟨start, mem_univ _⟩ f.continuous.norm.continuousOn
    exact ⟨s, le_antisymm (f.norm_coe_le_norm _) ((f.norm_le (norm_nonneg _)).mpr
      fun u => h (mem_univ u))⟩
  exact ev_exists.mp this

lemma Close.trail {f g : Hy (Trail E)} (h : ∀ s : Hy Arc, Close r (f s) (g s)) :
    Close r f g :=
  let ⟨s, he⟩ := trail_peak (f-g)
  (h s).bound.qto he

lemma near_trail {f : Hy (Trail E)} {g : Trail E}
    (h : ∀ (s : Hy Arc) (θ : Arc), s ⇝₀ θ → f s ⇝₀ g θ) : f ⇝₀ g := by
  obtain ⟨s, he⟩ := trail_peak (g-f)
  obtain ⟨θ, hs⟩ := exists_near_of_compactSpace s
  have hd := (hs.map_nhds g.continuous.continuousAt).sub (h s θ hs)
  have hn : ‖g-f‖ ⇝₀ 0 := ((hd.qto (sub_self _)).norm.qto (norm_zero ..)).congr he
  exact (Near.const _).trans_dist (hn.congr (.of_forall (dist_eq_norm ..).symm))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.trail_at {f : Hy (Trail E)} {g : Trail E} {s : Hy Arc} {θ : Arc}
    (h : f ⇝₀ g) (hs : s ⇝₀ θ) : f s ⇝₀ g θ :=
  (h.prodMk hs).map_nhds continuous_eval.continuousAt

lemma near_complex {x : Hy ℂ} {z : ℂ} (hr : x.re ⇝₀ z.re) (hi : x.im ⇝₀ z.im) :
    x ⇝₀ z :=
  (hr.prodMk hi).map_nhds Complex.equivRealProdCLM.symm.continuous.continuousAt

end

/-! ## Circle data -/

def cis (s : ℝ) : ℂ := ⟨Real.cos s, Real.sin s⟩

lemma Tan.cplx {s : ℝ} {f g : ℝ → ℝ} {x y dx dy : ℝ}
    (hf : Tan s f x dx) (hg : Tan s g y dy) :
    Tan s (fun t => Complex.mk (f t) (g t)) ⟨x,y⟩ ⟨dx,dy⟩ :=
  (hf.pair hg).map Complex.equivRealProdCLM.symm.toContinuousLinearMap

lemma cis_tan (s : ℝ) : Tan s cis (cis s) (I * cis s) :=
  ((Real.hasDerivAt_cos s).ntan.cplx (Real.hasDerivAt_sin s).ntan).change
    (by apply Complex.ext <;> simp [cis])

lemma cis_cont : Continuous cis :=
  continuous_iff_continuousAt.mpr fun s => (cis_tan s).deriv.continuousAt

lemma dot_cis (s : ℝ) : dot (cis s) (cis s) = 1 := by
  unfold dot cis
  dsimp
  rarith [Real.sin_sq_add_cos_sq s]

lemma cis_norm (s : ℝ) : ‖cis s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← dot_self, dot_cis]

lemma cis_ne (s : ℝ) : cis s ≠ 0 :=
  norm_ne_zero_iff.mp ((cis_norm s).trans_ne one_ne_zero)

lemma cis_conj (s : ℝ) : cis s * conj (cis s) = 1 := by
  rw [Complex.mul_conj]
  change (dot _ _ : ℂ) = _
  rw [dot_cis, Complex.ofReal_one]

lemma dot_spin (z : ℂ) : dot (I*z) z = 0 := by
  simp [dot, mul_comm]

lemma dot_rot (s : ℝ) (z w : ℂ) :
    dot (cis s * z) (cis s * w) = dot z w := by
  trans dot (cis s) (cis s) * dot z w
  · simp only [dot, Complex.mul_re, Complex.mul_im]
    rarith
  · rw [dot_cis, one_mul]

def roundState (s : ℝ) : Phase :=
  Phase.mk (cis s) (cis s) 1 0 1 0

def origin : Param := (0,1)

def Bank.world (b : Bank) : World := (b,0)

def Bank.par (b : Bank) (l : ℝ) : Param := (b.world,l)

def pureBank (t : ℝ) : Bank := (t,0)

def tiltPar (t : ℝ) : Param := (pureBank t).par 1

lemma World.field_blank (b : Bank) (loc : Two) (z : ℂ) :
    World.field (b,loc,0) z = b.field z := by
  simp [World.field, World.power, World.bank]

lemma Bank.field_plain (t : ℝ) (d : Four) (z : ℂ) :
    Bank.field (t,d,0) z = (conj z)⁻¹ - t := by
  simp [Bank.field, Bank.a, Bank.tilt]

lemma pure_g (t l : ℝ) (x : Phase) :
    ((pureBank t).par l).g x = (conj x.z)⁻¹ - t :=
  (World.field_blank _ _ _).trans (Bank.field_plain ..)

section

variable (s : ℝ)

lemma round_g : origin.g (roundState s) = cis s := by
  refine (pure_g 0 1 _).trans ?_
  rw [Complex.ofReal_zero, sub_zero]
  exact inv_eq_of_mul_eq_one_left (cis_conj s)

lemma round_m : (roundState s).m = 1 := dot_cis s

lemma round_r : origin.r (roundState s) = 0 := by
  rw [Param.r, logRate, round_g, round_m]
  change -(_ * dot (I * cis s) _) / 1 = _
  rw [dot_spin, mul_zero, neg_zero, zero_div]

lemma round_b : origin.b (roundState s) = 2 := by
  rw [Param.b, bend, round_g, round_m]
  change 2*1*dot (cis s) (cis s) / 1 = _
  rw [dot_cis, div_one, mul_one, mul_one]

lemma round_q : origin.q (roundState s) = 2 := by
  rw [Param.q, stiffness, round_g, round_m, dot_cis]
  change 2*1^2*1 / 1 = _
  rarith

lemma round_freq : (roundState s).freq = √2 := by
  rw [Phase.freq, round_m]
  change √2 * 1 / 1^2 = _
  rarith

lemma round_slip : origin.slip (roundState s) = 1 := by
  rw [Param.slip, round_b, round_m]
  change (2*1-1)/1 = _
  rarith

lemma Param.flow_mk (p : Param) (x : Phase) :
    p.flow x = Phase.mk
      (p.ell * (I*x.n)) (p.ell * (I*p.g x))
      x.pu (2*p.r x*x.pu - p.q x*x.u + pin x)
      x.pv (2*p.r x*x.pv - p.q x*x.v + p.ell*p.b x) :=
  rfl

lemma round_deriv : HasDerivAt roundState (origin.flow (roundState s)) s := by
  rw [Param.flow_mk, round_g, round_b, round_r, round_q, pin, round_m]
  change HasDerivAt _ (Phase.mk
    ((1:ℝ)*(I*cis s)) ((1:ℝ)*(I*cis s))
    0 (2*0*0-2*1+2*1^2/1^3) 0 (2*0*0-2*1+1*2)) _
  rw [Complex.ofReal_one, one_mul,
    show (2:ℝ)*0*0-2*1+2*1^2/1^3=0 by rarith, show (2:ℝ)*0*0-2*1+1*2=0 by rarith]
  exact Phase.deriv (cis_tan s).deriv (cis_tan s).deriv
    (hasDerivAt_const ..) (hasDerivAt_const ..) (hasDerivAt_const ..) (hasDerivAt_const ..)

lemma round_axis (h : Real.sin s = 0) : (roundState s).Axis := by
  intro i
  fin_cases i
  · exact h
  · exact h
  · rfl
  · rfl

end

lemma Bank.zero_clear {z : ℂ} (h : z ≠ 0) : Bank.Clear 0 z :=
  ⟨h, fun i => by simp [Bank.den, Bank.d]⟩

lemma World.zeros_clear {b : Bank} {z : ℂ} (h : b.Clear z) :
    b.world.Clear z :=
  ⟨h, fun j => by simp [World.den, Bank.world, World.loc, h.1]⟩

lemma round_cont : Continuous roundState :=
  continuous_iff_continuousAt.mpr fun s => (round_deriv s).continuousAt

def circle : Track := ⟨_, round_cont.comp continuous_subtype_val⟩

lemma circle_safe : Safe origin circle :=
  fun s => ⟨World.zeros_clear (Bank.zero_clear (cis_ne s)),
    (round_m s).trans_gt zero_lt_one, zero_lt_one, zero_lt_one⟩

private lemma constant_rate {f : Arc → ℝ} {c : ℝ}
    (h : Along f (fun _ => c)) (hz : f start = 0) (s : Arc) :
    f s = c * s := by
  obtain ⟨_, h⟩ := h
  have hd : Along (fun s => f s - c * s) (fun _ => 0) :=
    ⟨_, fun s => ((h s).sub ((Tan.param s).lmul c)).change (by rarith)⟩
  exact sub_eq_zero.mp ((hd.unchanged s).trans (by rw [hz]; change 0 - c*0 = 0; rarith))

lemma circle_angle (s : Arc) : angle circle s = √2 * s :=
  constant_rate (circle_safe.angle_motion.change fun s => round_freq s) (angle_start _) s

lemma circle_lag (s : Arc) : lag origin circle s = s :=
  (constant_rate (circle_safe.lag_motion.change fun s => round_slip s) (lag_start ..) s).trans
    (one_mul _)

lemma circle_shear : shear origin circle = 1 := by
  rw [shear, circle_lag]
  exact div_self Real.pi_pos.ne'

lemma one_lt_sqrt2 : 1 < √2 := by
  rw [Real.lt_sqrt zero_le_one]
  rarith

lemma sqrt2_lt : √2 < 3/2 := by
  rw [Real.sqrt_lt' (by rarith : (0:ℝ) < 3/2)]
  rarith

theorem circle_good : Good origin circle := by
  have h : Real.sin (2 * angle circle finish) ≠ 0 := by
    rw [circle_angle]
    change Real.sin (2 * (√2 * π)) ≠ 0
    rw [← Real.sin_sub_two_pi]
    exact (Real.sin_pos_of_pos_of_lt_pi
      (by rarith [one_lt_sqrt2 * Real.pi_pos])
      (by rarith [sqrt2_lt * Real.pi_pos])).ne'
  have h₁ : Real.sin (angle circle finish) ≠ 0 := by
    intro e
    rw [Real.sin_two_mul, e, mul_zero, zero_mul] at h
    exact h rfl
  exact ⟨⟨circle_safe, h₁, h, circle_shear.trans_ne one_ne_zero⟩,
    ⟨⟨_, fun s => (round_deriv s).ntan⟩,
      round_axis _ Real.sin_zero, round_axis _ Real.sin_pi⟩⟩

/-! ## Regular continuation -/

def orbit (p : Param) : Track := branch p circle

lemma orbit_cd : ContDiffAt ℝ ω orbit origin :=
  circle_good.branch_cd.ncomp (f := fun p => (p,circle))
    (contDiffAt_id.prodMk contDiffAt_const) rfl

lemma orbit_origin : orbit origin = circle := circle_good.self

lemma orbit_tendsto : Tendsto orbit (𝓝 origin) (𝓝 circle) :=
  (show Tendsto orbit _ (𝓝 (orbit origin)) from orbit_cd.continuousAt) |>.mono_right
    (le_of_eq (congrArg nhds orbit_origin))

lemma orbit_good : ∀ᶠ p in 𝓝 origin, Good p (orbit p) :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually circle_good.continuation

lemma orbit_eq {p : Hy Param} {x : Hy Track} (hp : p ⇝₀ origin) (hx : x ⇝₀ circle)
    (h : Ev (residual (p,x) = 0)) : Ev (orbit p = x) := by
  have he := ((hp.prodMk hx).prodMk (.const circle)).ev circle_good.pivot_residual.restore
  exact (he.and h).mono fun e => by
    have g := e.1
    dsimp only at g
    rw [e.2] at g
    exact g

lemma orbit_close {p : Hy Param} {x : Hy Track} {r : Hy ℝ}
    (hp : p ⇝₀ origin) (hx : x ⇝₀ circle)
    (h : Close r (residual (p,x)) 0) : Close r (orbit p) x := by
  have hpiv := circle_good.pivot_residual
  have hr := ((hp.prodMk hx).map_nhds hpiv.cd.continuousAt).qto circle_good.zero
  have hc := (((Close.refl p).pair h.symm).pair (.refl circle)).push
    ((hp.prodMk (.const 0)).prodMk (.const circle))
    ((hp.prodMk hr).prodMk (.const circle))
    (hpiv.solve_cd hpiv.cd)
  exact hc.trans (.of_eq (((hp.prodMk hx).prodMk (.const circle)).ev hpiv.restore))

lemma tiltPar_cd : ContDiffAt ℝ ω tiltPar 0 :=
  ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const).prodMk contDiffAt_const

lemma tiltPar_tendsto : Tendsto tiltPar (𝓝 0) (𝓝 origin) :=
  tiltPar_cd.continuousAt

def tilted (t : ℝ) : Track := orbit (tiltPar t)

lemma tilted_cd : ContDiffAt ℝ ω tilted 0 := orbit_cd.ncomp tiltPar_cd rfl

lemma tilted_zero : tilted 0 = circle := orbit_origin

lemma tilted_good : ∀ᶠ t in 𝓝 0, Good (tiltPar t) (tilted t) :=
  tiltPar_tendsto.eventually orbit_good

/-! ## The quartic ansatz -/

namespace Quartic

def Z (t s : ℝ) : ℂ := ⟨zx.run t s, zy.run t s⟩

def N (t s : ℝ) : ℂ := ⟨wy.run t s, -wx.run t s⟩

-- Negative acceleration in the ansatz.

def H (t s : ℝ) : ℂ := ⟨-(wx.d - wy).run t s, -(wy.d + wx).run t s⟩

-- Actual gradient at trial state, also in rotating frame.

def G (t s : ℝ) : ℂ := (conj (Z t s))⁻¹ - t * conj (cis s)

def trial (t s : ℝ) : Phase :=
  Phase.mk (cis s * Z t s) (cis s * N t s)
    (u.run t s) (u.d.run t s) (v.run t s) (v.d.run t s)

def rate (t s : ℝ) : Phase :=
  Phase.mk (cis s * (I * N t s)) (cis s * (I * H t s))
    (u.d.run t s) (u.d.d.run t s) (v.d.run t s) (v.d.d.run t s)

lemma Z_tan (t s : ℝ) : Tan s (Z t) (Z t s) (I * N t s - I * Z t s) := by
  refine ((zx.deriv t s).ntan.cplx (zy.deriv t s).ntan).change ?_
  apply Complex.ext <;>
    simp [Z, N, wx, wy, Jet.run_sub, Jet.run_add]

lemma N_tan (t s : ℝ) : Tan s (N t) (N t s) (I * H t s - I * N t s) := by
  refine ((wy.deriv t s).ntan.cplx (wx.deriv t s).ntan.neg).change ?_
  apply Complex.ext <;>
    simp [H, N, Jet.run_sub, Jet.run_add]

lemma trial_deriv (t s : ℝ) : HasDerivAt (trial t) (rate t s) s := by
  have hz := (cis_tan s).mul (Z_tan t s)
  have hn := (cis_tan s).mul (N_tan t s)
  exact Phase.deriv
    (hz.change (show _ = cis s * (I * N t s) by ring)).deriv
    (hn.change (show _ = cis s * (I * H t s) by ring)).deriv
    (u.deriv t s) (u.d.deriv t s) (v.deriv t s) (v.d.deriv t s)

lemma trial_axis (t s : ℝ) (h : Real.sin s = 0) : (trial t s).Axis := by
  intro i
  fin_cases i
  · change (cis s * Z t s).im = 0
    simp [cis, Z, zy.ends t s rfl h, h]
  · change (cis s * N t s).im = 0
    simp [cis, N, wx.ends t s rfl h, h]
  · exact u.d.ends t s rfl h
  · exact v.d.ends t s rfl h

lemma trial_cont (t : ℝ) : Continuous (trial t) :=
  continuous_iff_continuousAt.mpr fun s => (trial_deriv t s).continuousAt

lemma rate_cont (t : ℝ) : Continuous (rate t) := by
  have cm {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun s => Complex.mk (a s) (b s)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  have hn : Continuous (N t) :=
    cm (wy.run_cont t) (wx.run_cont t).neg
  have hh : Continuous (H t) :=
    cm ((wx.d - wy).run_cont t).neg ((wy.d + wx).run_cont t).neg
  apply continuous_pi
  intro i
  fin_cases i
  · exact cis_cont.mul (continuous_const.mul hn)
  · exact cis_cont.mul (continuous_const.mul hh)
  · exact cm (u.d.run_cont t) (u.d.d.run_cont t)
  · exact cm (v.d.run_cont t) (v.d.d.run_cont t)

def path (t : ℝ) : Track :=
  ⟨_, (trial_cont t).comp continuous_subtype_val⟩

def speed (t : ℝ) : Track :=
  ⟨_, (rate_cont t).comp continuous_subtype_val⟩

lemma path_step (t : ℝ) : step (path t, speed t) = path t :=
  (step_iff ..).mpr
    ⟨⟨_, fun s => (trial_deriv t s).ntan⟩, trial_axis _ _ Real.sin_zero,
      trial_axis _ _ Real.sin_pi⟩

lemma trial_g (t s : ℝ) : (tiltPar t).g (trial t s) = cis s * G t s := by
  rw [tiltPar, pure_g, G]
  change (conj (cis s * Z t s))⁻¹ - _ = _
  rw [map_mul, mul_inv, inv_eq_of_mul_eq_one_left (cis_conj s), mul_sub,
    mul_left_comm (cis s) (t:ℂ), cis_conj, mul_one]

lemma trial_m (t s : ℝ) : (trial t s).m = dot (N t s) (N t s) :=
  dot_rot ..

namespace Frame

variable (F : Frame)

-- Using the certificate in this frame.

def X (F : Frame) : Hy Phase := trial F.t F.θ
def P (F : Frame) : Hy Param := tiltPar F.t

lemma read_m : Read F m F.X.m := by
  refine (((F.read wx).mul (F.read wx)).add ((F.read wy).mul (F.read wy))).congr
    (.of_forall ?_)
  intro i
  change _ = (trial F.t F.θ).m
  rw [trial_m]
  unfold dot N
  dsimp
  rarith

lemma read_mi : Read F mi (F.X.m)⁻¹ :=
  F.read_m.inv cert.speed_inv

lemma read_zi : Read F zi (Complex.normSq (Z F.t F.θ))⁻¹ :=
  (((F.read zx).mul (F.read zx)).add ((F.read zy).mul (F.read zy))).inv cert.pos_inv

lemma read_ui : Read F ui (F.X.u)⁻¹ :=
  (F.read u).inv cert.width_inv

lemma read_gx : Read F gx (G F.t F.θ).re :=
  (((F.read zx).mul F.read_zi).sub Read.X).congr (.of_forall <| by
    intro i
    dsimp only [G]
    rw [Complex.sub_re, Complex.inv_re, Complex.normSq_conj, div_eq_mul_inv]
    simp [Z,cis])

lemma read_gy : Read F gy (G F.t F.θ).im :=
  (((F.read zy).mul F.read_zi).add Read.Y).congr (.of_forall <| by
    intro i
    dsimp only [G]
    rw [Complex.sub_im, Complex.inv_im, Complex.normSq_conj, div_eq_mul_inv]
    simp [Z,cis])

lemma read_r : Read F r (F.P.r F.X) := by
  refine ((((F.read wx).mul F.read_gx).add
    ((F.read wy).mul F.read_gy)).neg.mul F.read_mi).congr (.of_forall ?_)
  intro i
  dsimp only [P, X, Param.r, logRate]
  rw [trial_g]
  change _ = -(1 * dot (I * (cis F.θ * N F.t F.θ)) _) / _
  rw [mul_left_comm I, dot_rot, one_mul, div_eq_mul_inv]
  simp [dot, N]

lemma read_b : Read F b (F.P.b F.X) := by
  refine ((Read.two.mul (((F.read wy).mul F.read_gx).sub
    ((F.read wx).mul F.read_gy))).mul F.read_mi).congr (.of_forall ?_)
  intro i
  dsimp only [P, X, Param.b, bend]
  rw [trial_g]
  change _ = 2*1*dot (cis F.θ * N F.t F.θ) _ / _
  rw [dot_rot, mul_one, div_eq_mul_inv]
  simp [dot, N, sub_eq_add_neg]

lemma read_q : Read F q (F.P.q F.X) := by
  refine ((Read.two.mul ((F.read_gx.mul F.read_gx).add
    (F.read_gy.mul F.read_gy))).mul F.read_mi).congr (.of_forall ?_)
  intro i
  dsimp only [P, X, Param.q, stiffness]
  rw [trial_g, dot_rot, div_eq_mul_inv]
  change _ = 2*1^2*_ * _
  rw [one_pow, mul_one]
  rfl

lemma read_pin : Read F (2*(m*m)*(ui*ui*ui)) (pin F.X) :=
  ((Read.two.mul (F.read_m.mul F.read_m)).mul
    ((F.read_ui.mul F.read_ui).mul F.read_ui)).congr (.of_forall <| by
      intro i; dsimp only [pin]; rw [div_eq_mul_inv, ← inv_pow]; rarith)

lemma read_acc_u : Read F u.d.d (F.P.flow F.X).pu :=
  ((((Read.two.mul F.read_r).mul (F.read u.d)).sub
    (F.read_q.mul (F.read u))).add F.read_pin).back cert.width_u

lemma read_acc_v : Read F v.d.d (F.P.flow F.X).pv := by
  refine (((((Read.two.mul F.read_r).mul (F.read v.d)).sub
    (F.read_q.mul (F.read v))).add F.read_b).back cert.width_v).congr
    (.of_forall ?_)
  intro i
  change _ = _ + 1*F.P.b F.X
  rw [one_mul]
  rfl

lemma G_close : Close (F.t^5) (G F.t F.θ) (H F.t F.θ) := by
  have hx := ((F.read _).change cert.orbit_x)
  have hy := ((F.read _).change cert.orbit_y)
  refine Close.complex ?_ ?_
  · refine Close.real ((hx.diff F.read_gx.neg).qto (.of_forall ?_))
    intro i
    dsimp only [H]
    rarith
  · refine Close.real ((hy.diff F.read_gy.neg).qto (.of_forall ?_))
    intro i
    dsimp only [H]
    rarith

lemma rate_close : Close (F.t^5) (F.P.flow F.X) (rate F.t F.θ) := by
  apply Close.pi
  intro j
  fin_cases j
  · refine Close.of_eq (.of_forall ?_)
    intro i
    change (1:ℝ) * (I * (cis F.θ * N F.t F.θ)) = _ * (I * _)
    rw [Complex.ofReal_one, one_mul, mul_left_comm I]
  · refine F.G_close.bound.qto (.of_forall ?_)
    intro i
    change _ = ‖(1:ℝ) * (I * (tiltPar F.t).g (trial F.t F.θ)) -
      cis F.θ * (I * H F.t F.θ)‖
    rw [Complex.ofReal_one, one_mul, trial_g, mul_left_comm I,
      ← mul_sub, ← mul_sub, norm_mul, norm_mul, cis_norm, Complex.norm_I, one_mul, one_mul]
  · exact Close.complex (.refl _) (.real F.read_acc_u.error)
  · exact Close.complex (.refl _) (.real F.read_acc_v.error)

-- Primitive readings.

lemma read_pitch : Read F (pf.d + mf) (F.X.m / F.X.u^2) :=
  ((F.read_m.mul (F.read_ui.mul F.read_ui)).congr (.of_forall <| by
    intro i
    rw [div_eq_mul_inv, ← inv_pow, sq])).back cert.pitch

lemma read_area : Read F (pe.d + me) F.X.v :=
  (F.read v).back cert.area

lemma read_period : Read F (pl.d + ml) (F.P.slip F.X) :=
  ((((F.read_b.mul (F.read v)).sub Read.one).mul F.read_mi).back cert.period).congr
    (.of_forall (div_eq_mul_inv ..).symm)

end Frame

/-! ## Initial and linear terms -/

def Jet.linearCheck (a : Jet) (c x y : Q) : Bool :=
  a.a00.check c && a.a10.check x && a.a01.check y

private lemma Jet.linear {a : Jet} {c x y : Q} (h : a.linearCheck c x y) :
    a.init = c.val ∧ ∀ r s, a.lin r s = r*x.val + s*y.val := by
  simp only [linearCheck, Bool.and_eq_true, Q.sound] at h
  exact ⟨h.1.1, fun _ _ => by rw [lin, h.1.2, h.2]⟩

private lemma lin_zx : zx.init = 1 ∧ ∀ r s, zx.lin r s = 3 * r := by
  obtain ⟨h,e⟩ := Jet.linear (show zx.linearCheck 1 3 0 from rfl)
  refine ⟨h.trans Q.val_one, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_num 3]
  push_cast
  rarith

private lemma lin_zy : zy.init = 0 ∧ ∀ r s, zy.lin r s = -5 * s := by
  obtain ⟨h,e⟩ := Jet.linear (show zy.linearCheck 0 0 (-5) from rfl)
  refine ⟨h.trans Q.val_zero, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_neg, Q.val_num 5]
  push_cast
  rarith

private lemma lin_wx : wx.init = 0 ∧ ∀ r s, wx.lin r s = 2 * s := by
  obtain ⟨h,e⟩ := Jet.linear (show wx.linearCheck 0 0 2 from rfl)
  refine ⟨h.trans Q.val_zero, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_num 2]
  push_cast
  rarith

private lemma lin_wy : wy.init = 1 ∧ ∀ r s, wy.lin r s = -2 * r := by
  obtain ⟨h,e⟩ := Jet.linear (show wy.linearCheck 1 (-2) 0 from rfl)
  refine ⟨h.trans Q.val_one, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_neg, Q.val_num 2]
  push_cast
  rarith

private lemma lin_u : u.init = 1 ∧ ∀ r s, u.lin r s = -8/7 * r := by
  obtain ⟨h,e⟩ := Jet.linear (show u.linearCheck 1 (-Q.frac 8 7) 0 from rfl)
  refine ⟨h.trans Q.val_one, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_neg, Q.val_frac _ _ (by decide)]
  push_cast
  rarith

private lemma lin_du : u.d.init = 0 ∧ ∀ r s, u.d.lin r s = 8/7 * s := by
  obtain ⟨h,e⟩ := Jet.linear (show u.d.linearCheck 0 0 (Q.frac 8 7) from rfl)
  refine ⟨h.trans Q.val_zero, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_frac _ _ (by decide)]
  push_cast
  rarith

private lemma lin_v : v.init = 1 ∧ ∀ r s, v.lin r s = 4 * r := by
  obtain ⟨h,e⟩ := Jet.linear (show v.linearCheck 1 4 0 from rfl)
  refine ⟨h.trans Q.val_one, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_num 4]
  push_cast
  rarith

private lemma lin_dv : v.d.init = 0 ∧ ∀ r s, v.d.lin r s = -4 * s := by
  obtain ⟨h,e⟩ := Jet.linear (show v.d.linearCheck 0 0 (-4) from rfl)
  refine ⟨h.trans Q.val_zero, fun r s => ?_⟩
  rw [e, Q.val_zero, Q.val_neg, Q.val_num 4]
  push_cast
  rarith

lemma Frame.limit (F : Frame) : F.X ⇝₀ roundState F.angle := by
  have hc := F.shadow.map_nhds cis_cont.continuousAt
  apply near_pi.mpr
  intro j
  fin_cases j
  · have hz : Z F.t F.θ ⇝₀ 1 :=
      near_complex ((F.near zx).qto lin_zx.1) ((F.near zy).qto lin_zy.1)
    exact (hc.mul hz).qto (mul_one _)
  · have hw := (F.near wx).qto lin_wx.1
    have hn : N F.t F.θ ⇝₀ 1 :=
      near_complex ((F.near wy).qto lin_wy.1) (hw.neg.qto (neg_zero ..))
    exact (hc.mul hn).qto (mul_one _)
  · exact near_complex ((F.near u).qto lin_u.1) ((F.near u.d).qto lin_du.1)
  · exact near_complex ((F.near v).qto lin_v.1) ((F.near v.d).qto lin_dv.1)

lemma Jet.tangent (a : Jet) (s : ℝ) :
    Tan 0 (fun t => a.run t s) a.init (a.lin (Real.cos s) (Real.sin s)) := by
  have t := Tan.param 0
  refine ((Tan.const _).add (t.mul ((Tan.const _).add
    (t.mul ((Tan.const _).add (t.mul ((Tan.const _).add (t.rmul _)))))))).as_eq ?_ ?_
  · rw [zero_mul, add_zero]
  · rw [zero_mul, add_zero, zero_add, one_mul, zero_mul, add_zero]

end Quartic

open Real (cos sin)

/-- The linear term of the orbit and widths at zero tilt. -/
def tip (s : ℝ) : Phase :=
  Phase.mk
    (cis s * ⟨3 * cos s, -5 * sin s⟩)
    (cis s * ⟨-2 * cos s, -(2 * sin s)⟩)
    (-8/7 * cos s) (8/7 * sin s)
    (4 * cos s) (-4 * sin s)

namespace Quartic

lemma trial_tip (s : ℝ) : HasDerivAt (fun t => trial t s) (tip s) 0 :=
  Phase.deriv
    ((((zx.tangent s).change (lin_zx.2 ..)).cplx
      ((zy.tangent s).change (lin_zy.2 ..))).lmul (cis s)).deriv
    ((((wy.tangent s).change (lin_wy.2 ..)).cplx
      (((wx.tangent s).change (lin_wx.2 ..)).neg)).lmul (cis s)).deriv
    ((u.tangent s).change (lin_u.2 ..)).deriv
    ((u.d.tangent s).change (lin_du.2 ..)).deriv
    ((v.tangent s).change (lin_v.2 ..)).deriv
    ((v.d.tangent s).change (lin_dv.2 ..)).deriv

/-! ## From the approximation to the solution -/

variable {t : Hy ℝ}

lemma path_limit (ht : t ⇝₀ 0) : path t ⇝₀ circle :=
  near_trail fun _ _ hs =>
    Frame.limit ⟨_, _, _, ht, hs.map_nhds continuous_subtype_val.continuousAt⟩

lemma path_safe (ht : t ⇝₀ 0) : Ev (Safe (tiltPar t) (path t)) :=
  ((ht.map tiltPar_tendsto).prodMk (path_limit ht)).ev circle_safe.eventually

lemma tilted_close (ht : t ⇝₀ 0) : Close (t^5) (tilted t) (path t) := by
  have hd : Close (t^5) (dynamics (tiltPar t, path t)) (speed t) := by
    apply Close.trail
    intro s
    obtain ⟨θ,hθ⟩ := exists_near_of_compactSpace s
    have e := (path_safe ht).mono fun h => congrFun h.dynamics_eq s
    exact (Close.of_eq e).trans (Frame.rate_close
      ⟨_, _, _, ht, hθ.map_nhds continuous_subtype_val.continuousAt⟩)
  apply orbit_close (ht.map tiltPar_tendsto) (path_limit ht)
  refine (((Close.refl (path t)).pair hd.symm).map step).shift (.of_forall ?_)
  intro i
  rw [path_step, sub_zero, residual]

-- Means. Compare primitive readings with exact primitives.

def mean : Trail ℝ →L[ℝ] ℝ := π⁻¹ • ((evAt finish).comp prim)

private def ref (d : Jet) (c m t : ℝ) : Trail ℝ :=
  ⟨fun s => c * (d.d.run t s + m),
    continuous_const.mul (((d.d.run_cont t).comp continuous_subtype_val).add
      continuous_const)⟩

private lemma ref_mean (d : Jet) (hz : d.zeroEnds) (c m t : ℝ) :
    mean (ref d c m t) = c*m := by
  have h (s : ℝ) : HasDerivAt (fun s => c*(d.run t s + m*s)) (c*(d.d.run t s + m)) s :=
    (((d.deriv t s).ntan.add ((Tan.param s).lmul m)).lmul c).deriv.congr_deriv
      (by rw [mul_one])
  change π⁻¹ * anti _ finish = _
  rw [anti_of_deriv _ (fun s => h s)]
  dsimp only [finish]
  rw [d.ends _ _ hz Real.sin_zero, d.ends _ _ hz Real.sin_pi]
  rarith [(inv_mul_cancel₀ Real.pi_pos.ne') * (c*m)]

private lemma mean_close (ht : t ⇝₀ 0) (d m : Jet) (c : ℝ)
    (f w : ℝ → ℝ → ℝ) (M : ℝ → ℝ) (p : ℝ → Trail ℝ)
    (hz : d.zeroEnds) (hm : ∀ T s, m.run T s = M T)
    (he : Ev (∀ s : Arc, p t s = f t s))
    (hc : ∀ T s, f T s = c * w T s)
    (hw : ∀ F : Frame, Read F (d.d + m) (w F.t F.θ)) :
    Close (t^5) (mean (p t)) (c * M t) := by
  have h : Close (t^5) (p t) (ref d c (M t) t) := by
    apply Close.trail
    intro s
    obtain ⟨θ,hθ⟩ := exists_near_of_compactSpace s
    have hw' : w t s - (d.d + m).run t s ≲ t^5 :=
      hw ⟨_, _, _, ht, hθ.map_nhds continuous_subtype_val.continuousAt⟩
    refine Close.real ((hw'.const_mul c).qto (he.mono ?_))
    intro i hi
    change _ = p t s - c * _
    rw [Jet.run_add, hm, hi, hc, mul_sub]
  exact (h.map mean).trans (.of_eq (.of_forall (ref_mean d hz ..)))

lemma pitch_mean (x : Track) : pitch x = mean (pack fun s => (x s).freq) :=
  div_eq_inv_mul ..

lemma shear_mean (p : Param) (x : Track) :
    shear p x = mean (pack fun s => p.slip (x s)) :=
  div_eq_inv_mul ..

lemma pitch_close (ht : t ⇝₀ 0) :
    pitch (tilted t) - √2 * (1 + 6/7*t^2 - 14331/5488*t^4) ≲ t^5 := by
  have ht' := (ht.map tiltPar_tendsto).map orbit_tendsto
  have hc := (tilted_close ht).push ht' (path_limit ht)
    (circle_safe.pitch_cd.of_le le_top)
  apply Close.scalar
  refine hc.trans ((Close.of_eq (.of_forall (pitch_mean _))).trans ?_)
  refine mean_close ht pf mf √2 (fun t s => (trial t s).freq)
    (fun t s => (trial t s).m / (trial t s).u^2)
    _ (fun t => pack fun s => (path t s).freq) rfl mf_run ?_ ?_ Frame.read_pitch
  · exact (path_safe ht).mono fun h => congrFun (pack_eq h.trFreq.cont.self_of_nhds)
  · intro T s
    rw [Phase.freq, mul_div_assoc]

lemma shear_close (ht : t ⇝₀ 0) :
    shear (tiltPar t) (tilted t) - (1 + 12*t^2 + 51/4*t^4) ≲ t^5 := by
  have hp := ht.map tiltPar_tendsto
  have hc := ((Close.refl (tiltPar t)).pair (tilted_close ht)).push
    (hp.prodMk (hp.map orbit_tendsto)) (hp.prodMk (path_limit ht))
    (circle_safe.shear_cd.of_le le_top)
  apply Close.scalar
  refine hc.trans ((Close.of_eq (.of_forall (shear_mean ..))).trans ?_)
  let f (t s : ℝ) := (tiltPar t).slip (trial t s)
  refine (mean_close ht pl ml 1 f f _
    (fun t => pack fun s => (tiltPar t).slip (path t s))
    rfl ml_run ?_ (fun _ _ => (one_mul _).symm) Frame.read_period).trans
      (.of_eq (.of_forall (one_mul _)))
  exact (path_safe ht).mono fun h => congrFun (pack_eq h.trSlip.cont.self_of_nhds)

lemma vavg_close (ht : t ⇝₀ 0) :
    vavgL (tilted t) - (1 + 93/8*t^4) ≲ t^5 := by
  apply Close.scalar
  refine ((tilted_close ht).map vavgL).trans ?_
  let f (t s : ℝ) := (trial t s).v
  exact (mean_close ht pe me 1 f f _ (fun t => along Phase.vL (path t))
    rfl me_run (.of_forall fun _ => rfl)
    (fun _ _ => (one_mul _).symm) Frame.read_area).trans
      (.of_eq (.of_forall (one_mul _)))

end Quartic

/-! ## Identifying the state tangent -/

def Tiny (t : Hy ℝ) : Prop := Near (𝓝[≠] (0:ℝ)) t

lemma Tiny.tends {t : Hy ℝ} (ht : Tiny t) : t ⇝₀ 0 :=
  Near.of_within ht

lemma Tiny.ne {t : Hy ℝ} (ht : Tiny t) : Ev (t ≠ 0) :=
  Near.mem_of_within ht

lemma Tiny.pow {t : Hy ℝ} (ht : Tiny t) (n : ℕ) (hn : n ≠ 0) : Tiny (t^n) :=
  ((ht.tends.pow n).qto (zero_pow hn)).within (ht.ne.mono fun e => pow_ne_zero _ e)

lemma tiny_exists : ∃ t, Tiny t := exists_near _

lemma Extensions.HasDerivAt.ntiny {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} {t : Hy ℝ} (h : HasDerivAt f d 0) (ht : Tiny t) :
    t⁻¹ • (f t - f 0) ⇝₀ d :=
  (Near.map ht (hasDerivAt_iff_tendsto_slope.mp h)).congr
    (.of_forall <| by intro i; rw [slope_def_module, sub_zero])

lemma Close.smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : Hy ℝ} {x y : Hy E} (h : Close t x y) (a : Hy ℝ) :
    Close (a*t) (a • x) (a • y) :=
  (((abs_same a).bound).mul h.bound).qto
    (.of_forall <| by intro i; rw [← smul_sub, norm_smul, Real.norm_eq_abs])

lemma tilted_tangent : Tan 0 tilted circle (deriv tilted 0) :=
  ⟨tilted_zero, (tilted_cd.differentiableAt (by simp)).hasDerivAt⟩

open Quartic in
lemma tilted_tip (s : Arc) : deriv tilted 0 s = tip s := by
  obtain ⟨t,ht⟩ := tiny_exists
  let f (r : ℝ) := tilted r s - trial r s
  let d := deriv tilted 0 s - tip s
  have hd : HasDerivAt f d 0 :=
    (tilted_tangent.map (evAt s)).deriv.sub (trial_tip s)
  have hp : path 0 = circle :=
    (Near.const _).unique (path_limit (.const 0))
  have hz : f 0 = 0 :=
    sub_eq_zero.mpr (congrArg (evAt s) (tilted_zero.trans hp.symm))
  have hc : Close (t^5) (f t - f 0) 0 :=
    ((tilted_close ht.tends).map (evAt s)).shift (.of_forall <| by
      intro i; rw [hz, sub_zero, sub_zero]; rfl)
  have hr : t⁻¹ * t^5 ⇝₀ 0 :=
    (ht.pow 4 (by decide)).tends.congr (ht.ne.mono fun e => by
      rw [pow_succ' _ 4, inv_mul_cancel_left₀ e])
  exact sub_eq_zero.mp ((hd.ntiny ht).unique ((hc.smul t⁻¹).near
    ((Near.const (0:Phase)).congr (.of_forall (smul_zero _).symm)) hr.qsmall))

end ADS.Ext.T.Newton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
