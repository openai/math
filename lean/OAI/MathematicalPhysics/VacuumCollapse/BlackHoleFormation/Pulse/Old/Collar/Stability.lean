module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Probe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam

/-!
# Shooting

The main stability argument for AP reconstruction. It gives convergence
of the solution of the raw conformal ODE after ramification; also eventual
reachability along each ray segment. We will upgrade to convergence on
ordinary derivatives in `Collar.Solve`. See `Stable.shot`, `Stable.reaches`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Cartan Kerr SmoothBranching.Coord Projective
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-!
## Change of parameter in ODE

Following integral curves with a time change, including across stationary
points of the parameterization.
-/
section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ × E → E} {I : Set ℝ} {y : ℝ → E} {t a : ℝ → ℝ}

lemma reparam (hI : IsPreconnected I)
    (h : ∀ s ∈ I,
      ContDiffAt ℝ 1 t s ∧ ContDiffAt ℝ 1 a s ∧
      ContDiffAt ℝ 1 v (t s, y s) ∧ HasDerivAt t (a s) s ∧
      HasDerivAt y (a s • v (t s, y s)) s)
    {s u : ℝ} (hs : s ∈ I) (hu : u ∈ I) :
    (odeC v).Lives (t s) (y s) (t u) ∧ (odeC v).flow (t s) (y s) (t u) = y u := by
  let P (x z : ℝ) := (odeC v).Lives (t x) (y x) (t z) ∧
    (odeC v).flow (t x) (y x) (t z) = y z
  have g := odeC_good v
  refine hI.induction₂ P ?localStep ?_ ?_ hs hu
  rotate_left
  · rintro x z w _ _ _ ⟨l, e⟩ ⟨l', e'⟩
    rw [← e] at l' e'
    have lw := g.lives_trans l l'
    exact ⟨lw, (g.flow_flow l lw).symm.trans e'⟩
  · rintro x z _ _ ⟨l, e⟩
    unfold P
    rw [← e]
    exact ⟨l.symm, g.flow_back l⟩
  case localStep =>
    let f (p : ℝ × E) := a p.1 • v (t p.1, p.2)
    have cd {x : ℝ} {z : E} (hx : x ∈ I) (hz : ContDiffAt ℝ 1 v (t x, z)) :
        ContDiffAt ℝ 1 f (x, z) :=
      ((h x hx).2.1.comp _ contDiffAt_fst).smul (hz.comp (x, z)
        (((h x hx).1.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
    intro x hx
    have life := g.lives_refl (s := t x) (x := y x) (h x hx).2.2.1
    have ev : ∀ᶠ b in 𝓝 x, (odeC v).Lives (t x) (y x) (t b) :=
      (h x hx).1.continuousAt ((g.isOpen_life _ _).mem_nhds life)
    have ev' := tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ ev
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ev']
      with z hz H
    have sub := hI.ordConnected.uIcc_subset hx hz
    have sol : (odeC f).Sol y (uIcc x z) := fun b hb =>
      ⟨cd (sub hb) (h b (sub hb)).2.2.1, (h b (sub hb)).2.2.2.2.hasDerivWithinAt⟩
    have other : (odeC f).Sol ((odeC v).flow (t x) (y x) ∘ t) (uIcc x z) := by
      intro b hb
      have l := H hb
      exact ⟨cd (sub hb) (g.finish l),
        ((g.hasDerivAt l).scomp b (h b (sub hb)).2.2.2.1).hasDerivWithinAt⟩
    exact ⟨H right_mem_uIcc, (odeC_good f).unique isPreconnected_uIcc other sol
      left_mem_uIcc ((odeC v).flow_self ..) right_mem_uIcc⟩

end

/-!
## Shooting on a ramified interval

To see smooth dependence in the ramified topology, use an auxiliary
ODE. Denote the new ray coordinate by w; x(Y) is the old depth. To
shoot from `w=0` up to `w=t^m`, use a clock s with `x(Y)=(t*s)^m`. Then
coefficients on the ray are accessed via a ramified parameterization.
Keep o such that `w=t^m*o`, solving
`o' = (m*s^(m−1)) / dx(K)`.
Stop when `o=1`.
-/
section

namespace Shooting

abbrev P := V 4 × ℝ
abbrev State := Phase × ℝ

/-- (t, s, U, o) -/
abbrev Space := ℝ × ℝ × State

def phase (q : Space) := q.2.2.1

def liftPt (q : Space) : P := ((phase q).1, q.1 * q.2.1)

/-- State with depth overridden, to access RHS coefficients via ramification
(even off the trajectory). -/
def shadow (m : ℕ) (q : Space) : Phase :=
  (power m (liftPt q), (phase q).2)

def den (q : Space) := fderiv ℝ x (phase q).1 (phase q).2.1

def rate (m : ℕ) (q : Space) := (m * q.2.1 ^ (m-1)) / den q

def speed (m : ℕ) (q : Space) := q.1 ^ m * rate m q

def rhs (m : ℕ) (c : Cap) (q : Space) : State :=
  (speed m q • G c (shadow m q), rate m q)

structure Safe (q : Space) : Prop where
  lt : x (phase q).1 < 2
  den : den q ≠ 0

structure Domain (m : ℕ) (c : Cap) (q : Space) : Prop extends Safe q where
  cd : ContDiffAt ℝ 1 (G c) (shadow m q)

abbrev eqn (m : ℕ) (c : Cap) (t : ℝ) :=
  ode {p | Domain m c (t, p)} fun p => rhs m c (t, p)

def path (m : ℕ) (c : Cap) (p : P) : ℝ → State :=
  (eqn m c p.2).flow 0 (init c p.1, 0)

def runs (m : ℕ) (c : Cap) (p : P) (s : ℝ) : Prop :=
  (eqn m c p.2).Lives 0 (init c p.1, 0) s

variable {q : Space} {m : ℕ} {j k : ℕ∞ω} {c : Cap}

lemma cd_phase : ContDiffAt ℝ j phase q :=
  contDiffAt_snd.snd.fst

lemma cd_lift : ContDiffAt ℝ j liftPt q :=
  cd_phase.fst.prodMk (contDiffAt_fst.mul contDiffAt_snd.fst)

lemma cd_shadow (h : Safe q) : ContDiffAt ℝ j (shadow m) q :=
  ((cd_power (p := liftPt q) m h.lt).comp q cd_lift).prodMk cd_phase.snd

lemma cd_den (h : Safe q) : ContDiffAt ℝ j den q :=
  (((contDiffAt_x h.lt).fderiv_right le_rfl).comp q cd_phase.fst).clm_apply cd_phase.snd.fst

lemma cd_rate (h : Safe q) : ContDiffAt ℝ j (rate m) q :=
  (contDiffAt_const.mul (contDiffAt_snd.fst.pow _)).div (cd_den h) h.den

lemma cd_speed (h : Safe q) : ContDiffAt ℝ j (speed m) q :=
  (contDiffAt_fst.pow m).mul (cd_rate h)

lemma ev_safe (h : Safe q) : ∀ᶠ q in 𝓝 q, Safe q := by
  filter_upwards [(cd_phase (j := 0)).fst.continuousAt.eventually (ev_lt h.lt),
    (cd_den (j := 0) h).continuousAt.eventually_ne h.den]
    with q l d using ⟨l, d⟩

lemma ev_domain (h : Domain m c q) : ∀ᶠ q in 𝓝 q, Domain m c q := by
  filter_upwards [ev_safe h.toSafe, (cd_shadow (m := m) (j := 0) h.toSafe).continuousAt.eventually
    (h.cd.eventually (by decide))] with q s d using ⟨s, d⟩

lemma cd_rhs (h : Domain m c q) : ContDiffAt ℝ 1 (rhs m c) q :=
  ((cd_speed h.toSafe).smul (h.cd.comp q (cd_shadow h.toSafe))).prodMk (cd_rate h.toSafe)

variable {t s : ℝ} {p : P}

lemma cd_slice {u : ℝ × State} (h : Domain m c (t, u)) :
    ContDiffAt ℝ 1 (fun u => rhs m c (t, u)) u :=
  (cd_rhs h).comp u (contDiffAt_const.prodMk contDiffAt_id)

lemma good (m : ℕ) (c : Cap) (t : ℝ) : (eqn m c t).Good := by
  refine ode_good_of_contDiffOn (isOpen_iff_mem_nhds.mpr fun u h => ?_)
    (fun u h => (cd_slice h).contDiffWithinAt)
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id) (ev_domain h)

def track (m : ℕ) (c : Cap) (p : P) (s : ℝ) : Space :=
  (p.2, s, path m c p s)

lemma deriv_path (h : runs m c p s) :
    HasDerivAt (path m c p) (rhs m c (track m c p s)) s :=
  (good m c p.2).hasDerivAt h

lemma domain_track (h : runs m c p s) : Domain m c (track m c p s) :=
  (good m c p.2).finish h

lemma cd_path (h : runs m c p s) : ContDiffAt ℝ 1 (path m c p) s :=
  (good m c p.2).contDiffAt_flow h le_rfl (by decide) fun u hu =>
    cd_slice ((good m c p.2).finish ((good m c p.2).uIcc_life h hu))

lemma path_zero : path m c p 0 = (init c p.1, 0) := Evolution.flow_self ..

lemma d_clock (m : ℕ) (t s : ℝ) :
    HasDerivAt (fun u => (t*u)^m) (t^m * (m*s^(m-1))) s := by
  simp only [mul_pow]
  exact (hasDerivAt_pow m s).const_mul _

lemma deriv_o (h : runs m c p s) :
    HasDerivAt (fun u => (path m c p u).2) (rate m (track m c p s)) s :=
  (hasFDerivAt_snd (𝕜 := ℝ) (p := path m c p s)).comp_hasDerivAt s (deriv_path h)

lemma deriv_phase (h : runs m c p s) :
    HasDerivAt (fun u => (path m c p u).1)
      (speed m (track m c p s) • G c (shadow m (track m c p s))) s :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := path m c p s)).comp_hasDerivAt s (deriv_path h)

lemma d_depth (h : runs m c p s) :
    HasDerivAt (fun u => x (path m c p u).1.1 - (p.2*u)^m) 0 s := by
  let q := track m c p s
  have dy : HasDerivAt (fun u => (path m c p u).1.1)
      (speed m q • (phase q).2.1) s :=
    hasFDerivAt_fst.comp_hasDerivAt (f := fun u => (path m c p u).1) s (deriv_phase h)
  have f := domain_track h
  have d : DifferentiableAt ℝ x (path m c p s).1.1 := differentiableAt_x f.lt
  refine ((d.hasFDerivAt.comp_hasDerivAt s dy).sub (d_clock ..)).congr_deriv ?_
  rw [map_smul, smul_eq_mul]
  change speed m q * den q - _ = 0
  rw [speed, rate, mul_assoc, div_mul_cancel₀ _ f.toSafe.den]
  exact sub_self _

lemma depth_eq (hm : 0 < m) (hp : x p.1 < 2) (h : runs m c p s) :
    x (path m c p s).1.1 = (p.2*s)^m := by
  have g := good m c p.2
  have e := (g.isOpen_life 0 (init c p.1, 0)).is_const_of_deriv_eq_zero
    (g.isPreconnected_life _ _)
    (fun _ hu => (d_depth (p := p) hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (d_depth (p := p) hu).deriv)
    h (g.uIcc_life h left_mem_uIcc)
  rw [path_zero, mul_zero, zero_pow hm.ne', sub_zero] at e
  exact sub_eq_zero.mp (e.trans (ray_x hp zero_lt_two))

lemma shadow_track (hm : 0 < m) (hp : x p.1 < 2) (h : runs m c p s) :
    shadow m (track m c p s) = (path m c p s).1 := by
  refine Prod.ext ?_ rfl
  change ray (path m c p s).1.1 ((p.2*s)^m) = _
  rw [← depth_eq hm hp h, ray_self]

/-- Endpoint corresponds to raw ODE. -/
lemma run_raw (hm : 0 < m) (hp : x p.1 < 2) (ht : p.2^m < 2)
    (h : runs m c p s) (e : (path m c p s).2 = 1) :
    lives c (power m p) ∧ raw c (power m p) = (path m c p s).1 := by
  have g := good m c p.2
  have hinit : init c (power m p) = init c p.1 := init_ray hp ht
  rw [lives, raw, x_power hp ht, hinit]
  have E := reparam (v := fun q => G c q.2)
    (y := fun u => (path m c p u).1) (t := fun u => p.2^m * (path m c p u).2)
    (a := fun u => speed m (track m c p u))
    (g.isPreconnected_life 0 (init c p.1, 0))
    ?_ (g.uIcc_life h left_mem_uIcc) h
  · rw [path_zero, mul_zero, e, mul_one] at E
    exact E
  intro u hu
  change runs m c p u at hu
  have d := domain_track hu
  have cd : ContDiffAt ℝ 1 (track m c p) u :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk (cd_path hu))
  refine ⟨contDiffAt_const.mul (cd_path hu).snd, (cd_speed d.toSafe).comp u cd, ?_,
    (deriv_o hu).const_mul _, ?_⟩
  · have cd := d.cd
    rw [shadow_track hm hp hu] at cd
    exact cd.comp (f := Prod.snd) (_, (path m c p u).1) contDiffAt_snd
  · have d := deriv_phase hu
    rw [shadow_track hm hp hu] at d
    exact d

-- Explicit reference solution.

variable {z : V 4}

def exactPath (m : ℕ) (z : V 4) (s : ℝ) : State :=
  (nominal (ray z (((anchor m z).2*s)^m)), s^m)

lemma span (hm : 0 < m) (hz : z ∈ side) (hs : s ∈ Icc 0 1) :
    ((anchor m z).2*s)^m ∈ Icc 0 (x z) := by
  rw [mul_pow, anchor_eq hm hz]
  exact ⟨mul_nonneg hz (pow_nonneg hs.1 _),
    mul_le_of_le_one_right hz (pow_le_one₀ hs.1 hs.2)⟩

variable [CurvatureAPI]

lemma exact_sol (hm : 0 < m) (h : Along (Center k c) z) (hk : 3 ≤ k) :
    (eqn m c (anchor m z).2).Sol (exactPath m z) (Icc 0 1) := by
  let t := (anchor m z).2
  intro s hs
  have hu := span hm h.1.1 hs
  let y := ray z ((t*s)^m)
  have a := h.earlier (seg_ray_mem hu)
  let q : Space := (t, s, exactPath m z s)
  have dn : den q = 1 := x_depthVec a.lt
  have sh : shadow m q = nominal y := by
    refine Prod.ext ?_ rfl
    change ray y ((t*s)^m) = y
    have e : x y = _ := ray_x h.lt (hu.2.trans_lt h.lt)
    rw [← e, ray_self]
  constructor
  · change Domain m c q
    refine ⟨⟨a.lt, dn.symm ▸ one_ne_zero⟩, ?_⟩
    rw [sh]
    exact cd_G a.self.metric zero_lt_one hk
  · change HasDerivWithinAt _ (rhs m c q) _ _
    rw [rhs, speed, rate, sh, dn, div_one]
    have d := nominal_deriv h.lt (hu.2.trans_lt h.lt) a ((by decide :
      (2 : ℕ∞ω) ≤ 3).trans hk)
    have D := HasDerivAt.scomp s (h := fun u => (t*u)^m) d (d_clock m t s)
    exact (D.prodMk (hasDerivAt_pow m s)).hasDerivWithinAt

lemma anchor_path (hm : 0 < m) (h : Along (Center k c) z) (hk : 3 ≤ k)
    (hs : s ∈ Icc 0 1) :
    runs m c (anchor m z) s ∧ path m c (anchor m z) s =
      (nominal (ray z (((anchor m z).2*s)^m)), s^m) := by
  have e : exactPath m z 0 = (init c (anchor m z).1, 0) := by
    rw [exactPath, mul_zero, zero_pow hm.ne']
    rw [← init_center h ((by decide : (1 : ℕ∞ω) ≤ 3).trans hk)]
    rfl
  rw [runs, path, ← e]
  have d := exact_sol hm h hk
  have g := good m c (anchor m z).2
  exact ⟨g.lives_of_sol isPreconnected_Icc d (left_mem_Icc.mpr zero_le_one) hs,
    g.eq_of_sol isPreconnected_Icc d (left_mem_Icc.mpr zero_le_one) hs⟩

lemma endpoint (hm : 0 < m) (h : Along (Center k c) z) (hk : 3 ≤ k) :
    runs m c (anchor m z) 1 ∧ path m c (anchor m z) 1 = (nominal z, 1) := by
  have a := anchor_path hm h hk (right_mem_Icc.mpr zero_le_one)
  rw [mul_one, anchor_eq hm h.1.1, ray_self, one_pow] at a
  exact a

end Shooting

end

@[expose] public section
open SmoothBranching.Extensions

/-!
## Stability for shooting

On a reference ray segment where we have convergence in a ramified
topology, the auxiliary RHS converges in the ordinary topology,
giving stable shooting.
-/
section

/-- Ramified convergence to an already centered solution along the reference segment. -/
structure Stable (m : ℕ) (k : ℕ∞ω) (r : Root Cap) (z : V 4) : Prop where
  pos : 0 < m
  even : Even m
  high : 3 ≤ k
  top : k ≠ ω
  centered : Along (Center k r.ref) z
  inputs : ∀ y ∈ seg z, ∀ᶠ p in r.l ×ˢ 𝓝[side] y, Admits k p.1 p.2
  conv : ∀ y ∈ seg z, Ram m k r.l pack (pack r.ref) y

variable {m : ℕ} {k : ℕ∞ω} {r : Root Cap} {z : V 4}

namespace Stable

variable (h : Stable m k r z)
include h

lemma good : x z ∈ Ico 0 2 := h.centered.1

lemma high₂ : 2 ≤ k := (by decide : (2 : ℕ∞ω) ≤ 3).trans h.high

lemma high₁ : 1 ≤ k := (by decide : (1 : ℕ∞ω) ≤ 3).trans h.high

lemma earlier {y : V 4} (hy : y ∈ seg z) : Stable m k r y :=
  {h with
   centered := h.centered.earlier hy
   inputs := fun _ a => h.inputs _ (seg_subset h.good.2 hy a)
   conv := fun _ a => h.conv _ (seg_subset h.good.2 hy a)}

/-- Evaluate on a probe admitting lift through the ramification. -/
lemma at_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Cap → A → V 4 × ℝ} {a : A} (hf : r.At k f a)
    (hl : x (f r.ref a).1 < 2) (ht : (f r.ref a).2^m < 2)
    (hy : power m (f r.ref a) ∈ seg z)
    (g : Cap → A → V 4)
    (e : ∀ᶠ p in r.l ×ˢ 𝓝 a, power m (f p.1 p.2) = g p.1 p.2) :
    Probe.Fields ⟨r, a, g⟩ k id ∧
      (∀ᶠ p in r.l ×ˢ 𝓝 a, Admits k p.1 (g p.1 p.2)) := by
  have t := (tendsto_power h.even hl ht).comp hf.tendsto
  have a := (tendsto_fst.prodMk (t.congr' e)).eventually (h.inputs _ hy)
  refine ⟨Probe.fields ?_ ?_, a⟩
  · exact a.mono fun _ a => a.metric.contDiffAt.of_le h.high₂
  exact r.changeAt (hf.andThen (h.conv _ hy _ hl ht rfl))
    (e.mono fun p => congrArg (pack p.1))

lemma at_init : r.At k init z := by
  let y (z : V 4) := ray z 0
  let f (z : V 4) := (z, (0 : ℝ))
  have ef (z : V 4) : power m (f z) = y z := by
    change ray z ((0 : ℝ)^m) = _
    rw [zero_pow h.pos.ne']
  have hy : y z ∈ seg z := seg_ray_mem (left_mem_Icc.mpr h.good.1)
  have F := (h.at_lift (f := fun _ => f) (a := z)
    (contDiffAt_id.prodMk contDiffAt_const).tendsCAt h.good.2
      ((zero_pow h.pos.ne').trans_lt zero_lt_two)
      ((ef z).symm ▸ hy) (fun _ => y) (.of_forall fun _ => ef _)).1
  have cy : ContDiffAt ℝ k y z := cd_ray contDiffAt_id contDiffAt_const h.good.2
  have a := (h.centered.earlier hy).self
  exact (cy.tendsCAt.prodMk (F.g.one.val.prodMk F.g.one.d)).post
    (cd_startOp a.metric.det_ne a.lt)

end Stable

-- G convergence once sampled metric fields are controlled.

lemma at_G {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {u : Cap → A → Phase} {a : A} (t : r.At k u a)
    (F : Probe.Fields ⟨r, a, fun c p => (u c p).1⟩ k id)
    (d : (r.ref.g (u r.ref a).1).det ≠ 0) (l : (u r.ref a).2.2.1 ≠ 0) :
    r.At k (fun c p => G c (u c p)) a :=
  (t.prodMk (((F.g.connection_one d).val).prodMk (F.g.schouten_val d))).post (cd_Gop l)

namespace Stable

open Shooting
variable (h : Stable m k r z)
include h

private lemma at_rhs_aux {q : Space} (hs : Safe q)
    (ht : (liftPt q).2^m < 2) (hy : (shadow m q).1 ∈ seg z)
    (lp : 0 < (shadow m q).2.2.1) :
    r.At k (rhs m) q ∧
      (∀ᶠ p in r.l ×ˢ 𝓝 q, Domain m p.1 p.2) := by
  obtain ⟨F, M⟩ := h.at_lift (a := q) cd_lift.tendsCAt hs.lt ht hy
    (fun _ q => (shadow m q).1) (.of_forall fun _ => rfl)
  have a := (h.centered.earlier hy).self
  have cd := cd_shadow (m := m) (j := k) hs
  have g := at_G cd.tendsCAt F a.metric.det_ne lp.ne'
  refine ⟨((cd_speed hs).tendsCAt.smul g).prodMk (cd_rate hs).tendsCAt, ?_⟩
  filter_upwards [M, tendsto_snd.eventually (ev_safe hs),
    tendsto_snd.eventually (cd.snd.snd.fst.continuousAt.eventually (lt_mem_nhds lp))]
    with p hM hs hl using ⟨hs, cd_G hM.metric hl h.high⟩

variable [CurvatureAPI]
local notation "a₀" => anchor m z

private lemma at_rhs {s : ℝ} (hs : s ∈ uIcc 0 1) :
    r.At k (rhs m) (track m r.ref a₀ s) ∧
      (∀ᶠ p in r.l ×ˢ 𝓝 (track m r.ref a₀ s), Domain m p.1 p.2) := by
  rw [uIcc_of_le zero_le_one] at hs
  obtain ⟨hr, e⟩ := anchor_path h.pos h.centered h.high hs
  have hu := span h.pos h.good.1 hs
  have g := shadow_track (p := a₀) h.pos h.good.2 hr
  refine h.at_rhs_aux (domain_track hr).toSafe (hu.2.trans_lt h.good.2) ?_ ?_
  · rw [g, e]; exact seg_ray_mem hu
  · rw [g, e]; exact zero_lt_one

private abbrev Data := ℝ × ℝ × State × ℝ

private def data (c : Cap) (p : P × ℝ) : Data :=
  (p.1.2, 0, (init c p.1.1, 0), p.2)

private def solve (m : ℕ) (c : Cap) (d : Data) :=
  (eqn m c d.1).flowMap d.2

private lemma at_path :
    r.At k (fun c (q : P × ℝ) => path m c q.1 q.2) (a₀, 1) ∧
      (∀ᶠ p in r.l ×ˢ 𝓝 (a₀, (1 : ℝ)), runs m p.1 p.2.1 p.2.2) := by
  have hr := (endpoint h.pos h.centered h.high).1
  let D c t := {p | Domain m c (t, p)}
  let w c t p := rhs m c (t, p)
  obtain ⟨F, L, _⟩ := tendsCAt_flowMap_param
    (l := r.l) (a := (a₀).2) (D := D r.ref) (v := w r.ref) (D' := D) (w := w)
    hr (.of_forall fun _ => Shooting.good ..)
    (.of_forall fun _ => Shooting.good ..) h.high₁ h.top
    (fun _ hs => (r.focus _).eventually (h.at_rhs hs).2)
    (fun _ hs => (h.at_rhs hs).2) (fun _ hs => (h.at_rhs hs).1)
  change r.At k (solve m) (data r.ref (a₀, 1)) at F
  have t : r.At k data (a₀, 1) :=
    tendsCAt_fst.snd.prodMk (contDiffAt_const.tendsCAt.prodMk
      (((tendsCAt_fst.fst.andThen h.at_init).prodMk contDiffAt_const.tendsCAt).prodMk
        tendsCAt_snd))
  exact ⟨t.andThen F, (tendsto_fst.prodMk t.tendsto).eventually L⟩

end Stable

end

/-!
## Stopping at o=1 and returning to raw rays
-/
section

lemma Root.implicit {ι A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (r : Root ι) {k : ℕ∞ω} {F : ι → A × B → C} {a : A} {b : B}
    (h : r.At k F (a, b)) (hk : 1 ≤ k) (he : F r.ref (a, b) = 0)
    (hd : (fderiv ℝ (fun y => F r.ref (a, y)) b).IsInvertible) :
    ∃ g : ι → A → B, r.At k g a ∧ g r.ref a = b ∧
      (∀ᶠ p in r.l ×ˢ 𝓝 a, F p.1 (p.2, g p.1 p.2) = 0) := by
  obtain ⟨g, g₀, t, e, ev, ev₀, u, _⟩ := h.exists_implicit hk he hd
  have v : Tendsto (fun x => (x, g₀ x)) (𝓝 a) (𝓝 (a, b)) := by
    rw [← e]; exact tendsto_id.prodMk_nhds t.contDiffAt.continuousAt
  have eg : g₀ =ᶠ[𝓝 a] g r.ref := by
    filter_upwards [ev₀, v.eventually ((r.focus _).eventually u)] with x e h using h e
  exact ⟨g, t.congr (.of_forall fun _ => rfl) eg, eg.eq_of_nhds.symm.trans e, ev⟩

abbrev Root.loc (r : Root Cap) (z : V 4) := r.l ×ˢ 𝓝[side] z

namespace Stable

open Shooting
variable [CurvatureAPI] {m : ℕ} {k : ℕ∞ω} {r : Root Cap} {z : V 4}
local notation "a₀" => anchor m z
local notation "s" => depthProbe r m z
variable (h : Stable m k r z)
include h

private lemma stop :
    ∃ g : Cap → P → ℝ, r.At k g a₀ ∧ g r.ref a₀ = 1 ∧
      (∀ᶠ p in r.l ×ˢ 𝓝 a₀,
        runs m p.1 p.2 (g p.1 p.2) ∧ (path m p.1 p.2 (g p.1 p.2)).2 = 1) := by
  obtain ⟨hr, e⟩ := endpoint h.pos h.centered h.high
  let F (c : Cap) (p : P × ℝ) := (path m c p.1 p.2).2 - 1
  have d : (fderiv ℝ (fun t => F r.ref (a₀, t)) 1).IsInvertible := by
    have hr' : rate m (track m r.ref a₀ 1) ≠ 0 :=
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr h.pos.ne') (pow_ne_zero _ one_ne_zero))
        (domain_track hr).toSafe.den
    have deriv := (deriv_o hr).sub_const 1
    unfold F
    rw [deriv.hasFDerivAt.fderiv]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ hr'), rfl⟩
  obtain ⟨t, H⟩ := h.at_path
  have f : r.At k F (a₀, 1) := t.snd.sub contDiffAt_const.tendsCAt
  obtain ⟨g, u, e, V⟩ := r.implicit f h.high₁ (by unfold F; dsimp; rw [e, sub_self]) d
  rw [← e] at H
  exact ⟨g, u, e, ((tendsto_fst.prodMk (tendsto_snd.prodMk_nhds u.tendsto)).eventually H).and
    (V.mono fun _ => sub_eq_zero.mp)⟩

lemma anchor_raw : raw r.ref (power m a₀) = nominal z := by
  rw [power_anchor h.pos h.good.1]
  exact raw_center h.centered h.high

lemma anchor_Y : Y r.ref (power m a₀) = z := congrArg Prod.fst h.anchor_raw

lemma anchor_L : L r.ref (power m a₀) = 1 := congrArg (fun q => q.2.2.1) h.anchor_raw

/-- Convergence after ramification of the raw ray solve and of input fields
sampled at the endpoint. Also the solve eventually succeeds at nearby points. -/
lemma shot :
    (s).Val k raw ∧ ((s).push Y).Fields k id ∧
      (∀ᶠ p in (s).loc,
        lives p.1 (power m p.2) ∧ Y p.1 (power m p.2) ∈ side) := by
  obtain ⟨g, u, e, H⟩ := h.stop
  have t := h.at_path.1
  rw [← e] at t
  let f (c : Cap) (p : P) := (path m c p (g c p)).1
  have cf : r.At k f a₀ := (tendsCAt_id.prodMk u).andThen t.fst
  have ht := (anchor_eq h.pos h.good.1).trans_lt h.good.2
  have V : ∀ᶠ p in (s).loc,
      lives p.1 (power m p.2) ∧ f p.1 p.2 = raw p.1 (power m p.2) ∧
        x (Y p.1 (power m p.2)) = (p.2.2 * g p.1 p.2)^m := by
    filter_upwards [H, tendsto_snd.eventually (ev_power h.good.2 ht)] with p H hp
    obtain ⟨l, e⟩ := run_raw h.pos hp.1 hp.2 H.1 H.2
    refine ⟨l, e.symm, ?_⟩
    rw [Y, e]
    exact depth_eq h.pos hp.1 H.1
  have v : (s).Val k raw := r.changeAt cf (V.mono fun _ h => h.2.1)
  refine ⟨v, ?_, V.mono fun _ q => ⟨q.1, (h.even.pow_nonneg _).trans_eq q.2.2.symm⟩⟩
  let lift (c : Cap) (p : P) := (Y c (power m p), p.2 * g c p)
  have cl : r.At k lift a₀ := v.fst.prodMk (tendsCAt_snd.mul u)
  have el : lift r.ref a₀ = a₀ := by
    dsimp only [lift]
    rw [h.anchor_Y, e, mul_one]; rfl
  refine (h.at_lift cl (by rw [el]; exact h.good.2) (by rw [el]; exact ht) ?_
    (fun c p => Y c (power m p)) ?_).1
  · rw [el, power_anchor h.pos h.good.1]
    exact seg_self_mem h.good.1
  filter_upwards [V] with p q
  change ray (Y p.1 (power m p.2)) ((p.2.2 * g p.1 p.2)^m) = _
  rw [← q.2.2, ray_self]

omit [CurvatureAPI] in
lemma sample :
    Tendsto (fun p => (p.1, power m p.2)) (s).loc (r.loc z) :=
  tendsto_fst.prodMk ((power_loc h.pos h.even h.good).comp tendsto_snd)

omit [CurvatureAPI] in
lemma locate {B : Cap × V 4 → Prop}
    (b : ∀ᶠ p in (s).loc, B (p.1, power m p.2)) : ∀ᶠ p in (r.loc z), B p := by
  have t : Tendsto (fun p => (p.1, anchor m p.2)) (r.loc z) (s).loc :=
    tendsto_fst.prodMk ((cont_anchor m).continuousAt.tendsto.comp
      (tendsto_snd.mono_right nhdsWithin_le_nhds))
  filter_upwards [t.eventually b, tendsto_snd.eventually eventually_mem_nhdsWithin]
    with p e hp
  simpa only [power_anchor h.pos hp] using e

omit [CurvatureAPI] in
lemma limit {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : Cap → V 4 → A} {j : ℕ∞ω} {a : A}
    (cf : (s).Val j f) (e : f r.ref (power m a₀) = a) :
    Tendsto (fun p => f p.1 p.2) (r.loc z) (𝓝 a) := by
  rw [← e, power_anchor h.pos h.good.1]
  exact anchor_limit h.pos h.good.1 cf

lemma ev_run : ∀ᶠ p in (r.loc z), lives p.1 p.2 ∧ 0 < L p.1 p.2 := by
  refine (h.locate (h.shot.2.2.mono fun _ q => q.1)).and ?_
  exact h.limit h.shot.1.snd.snd.fst h.anchor_L (lt_mem_nhds zero_lt_one)

lemma transports : Tendsto (fun p => Y p.1 p.2) (r.loc z) (𝓝[side] z) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.limit h.shot.1.fst h.anchor_Y,
    h.locate (h.shot.2.2.mono fun _ q => q.2)⟩

lemma reaches : ∀ᶠ p in r.loc z, Along (Reached k p.1) p.2 := by
  refine ev_along h.good ?_
  intro y hy
  have g := h.earlier hy
  filter_upwards [g.ev_run, (tendsto_fst.prodMk g.transports).eventually (h.inputs y hy)]
    with p e a using ⟨e.1, a, e.2⟩

end Stable

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar
