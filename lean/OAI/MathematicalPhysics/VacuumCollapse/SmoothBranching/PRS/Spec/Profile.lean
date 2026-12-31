module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.RunBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Solutions of the radial perturbation equations

Part of the scattering argument, PRS I.C and SB Rb. The radial variable
is y; z > 0 is the momentum variable. Fix angular cutoff m and complex
frequency lam (time convention: factor exp(−lam s)). For formulas see
`Equations`.

* `Profile`: fields, metric and gas. `Force`: forcings for these fields.
* `ReducedAt` and `FullAt`: equations for evolution (including Vlasov),
  and the full Ricci equation.
* `Trace`: horizon data; `w_match`: recovery from fewer data.

Here "reduced" just refers to using a subset of the equations. No
wave-coordinate reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo
open MeasureTheory

abbrev BandData (m : ℕ) := Packet (Gas m)

variable {m : ℕ}

abbrev Fields (E : Type) (m : ℕ) := (ℝ → E) × (ℝ → ℝ → Gas m)

/-- Radial ansatz for one mode. The metric variables are first order. -/
abbrev Profile (m : ℕ) := Fields (State m) m

/-- Forcing on the RHS in Ricci and Vlasov. -/
abbrev Force (m : ℕ) := Fields (Source m) m

/-- The energy support restriction on mode gas perturbations. -/
def Banded (q : ℝ) (f : ℝ → Gas m) : Prop :=
  ∀ z, 0 < z → |Radial.energy q z| ∉ Ioo 1.6 1.9 → f z = 0

namespace Fields

variable {E : Type}

/-- Metric variables. In `Force`, Ricci forcing. -/
def state (P : Fields E m) : ℝ → E := P.1

/-- Gas perturbation (or, in `Force`, Vlasov forcing). -/
def gas (P : Fields E m) : ℝ → ℝ → Gas m := P.2

@[simp] theorem state_mk (u : ℝ → E) (v : ℝ → ℝ → Gas m) : state (u,v) = u := rfl

@[simp] theorem gas_mk (u : ℝ → E) (v : ℝ → ℝ → Gas m) : gas (u,v) = v := rfl

@[simp] theorem state_zero [Zero E] : (0 : Fields E m).state = 0 := rfl

@[simp] theorem gas_zero [Zero E] : (0 : Fields E m).gas = 0 := rfl

@[simp] theorem state_add [Add E] (P Q : Fields E m) :
    (P+Q).state = P.state + Q.state := rfl

@[simp] theorem gas_add [Add E] (P Q : Fields E m) :
    (P+Q).gas = P.gas + Q.gas := rfl

/-- Fields agree at this radial location (for z positive). -/
structure IsAt (P : Fields E m) (y : ℝ) (Q : Fields E m) : Prop where
  state : P.state y = Q.state y
  gas : ∀ z, 0 < z → P.gas y z = Q.gas y z

theorem isAt_self (P : Fields E m) (y) : P.IsAt y P :=
  ⟨rfl, fun _ _ => rfl⟩

variable {P Q R : Fields E m} {y z : ℝ}

theorem IsAt.symm (e : P.IsAt y Q) : Q.IsAt y P :=
  ⟨e.state.symm, fun _ h => (e.gas _ h).symm⟩

theorem IsAt.trans (e : P.IsAt y Q) (f : Q.IsAt y R) : P.IsAt y R :=
  ⟨e.state.trans f.state, fun _ h => (e.gas _ h).trans (f.gas _ h)⟩

theorem state_congr (e : ∀ᶠ t in 𝓝 y, P.IsAt t Q) :
    P.state =ᶠ[𝓝 y] Q.state :=
  e.mono fun _ h => h.state

theorem gas_congr (e : ∀ᶠ t in 𝓝 y, P.IsAt t Q) (hz : 0 < z) :
    Function.uncurry P.gas =ᶠ[𝓝 (y,z)] Function.uncurry Q.gas := by
  filter_upwards [continuous_fst.continuousAt.eventually e,
    continuous_snd.continuousAt.eventually (lt_mem_nhds hz)] with t h k
  exact h.gas _ k

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regularity and support condition. -/
structure RegAt (P : Fields E m) (g : Radial) (n : ℕ) (y : ℝ) : Prop where
  state : ContDiffAt ℝ n P.state y
  gas : ∀ z, 0 < z → ContDiffAt ℝ n (Function.uncurry P.gas) (y,z)
  band : Banded (g.q y) (P.gas y)

theorem regAt_zero (g : Radial) (n : ℕ) (y : ℝ) :
    (0 : Fields E m).RegAt g n y :=
  ⟨contDiffAt_const, fun _ _ => contDiffAt_const, fun _ _ _ => rfl⟩

variable {g : Radial} {n k : ℕ}

theorem RegAt.gas_right (h : P.RegAt g n y) (hz : 0 < z) :
    ContDiffAt ℝ n (P.gas y) z :=
  (h.gas z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem RegAt.continuousOn (h : P.RegAt g n y) :
    ContinuousOn (P.gas y) (Ioi 0) :=
  fun _ hz => (h.gas_right hz).continuousAt.continuousWithinAt

theorem RegAt.add (h : P.RegAt g n y) (h' : Q.RegAt g n y) :
    (P+Q).RegAt g n y :=
  ⟨h.state.add h'.state, fun _ hz => (h.gas _ hz).add (h'.gas _ hz),
    fun _ hz e => by rw [gas_add, Pi.add_apply, Pi.add_apply, h.band _ hz e, h'.band _ hz e,
      add_zero]⟩

theorem RegAt.congr (h : P.RegAt g n y) (e : ∀ᶠ t in 𝓝 y, Q.IsAt t P) :
    Q.RegAt g n y :=
  ⟨h.state.congr_of_eventuallyEq (state_congr e),
    fun _ hz => (h.gas _ hz).congr_of_eventuallyEq (gas_congr e hz),
    fun _ hz he => (e.self_of_nhds.gas _ hz).trans (h.band _ hz he)⟩

theorem RegAt.mono (h : P.RegAt g n y) (le : k ≤ n) :
    P.RegAt g k y :=
  ⟨h.state.of_le (by exact_mod_cast le), fun _ hz =>
    (h.gas _ hz).of_le (by exact_mod_cast le), h.band⟩

end Fields

/-! ## Equations -/

def params (g : Radial) (y : ℝ) : Params :=
  (g.q y, g.k y, g.l y, (deriv g.l y : ℝ), (deriv g.k y : ℝ))

@[simp] theorem params_q (g : Radial) (y) : (params g y).q = g.q y := rfl

@[simp] theorem params_k (g : Radial) (y) : (params g y).k = g.k y := rfl

@[simp] theorem params_l (g : Radial) (y) : (params g y).l = g.l y := rfl

def ray (q z : ℝ) : Ray := (z, (z⁻¹ : ℝ), Radial.energy q z)

def particle (g : Radial) (y z : ℝ) : Particle :=
  (g.f y z, Pair.fy g y z, (z * Pair.fz g y z : ℝ))

def stress (g : Radial) (y : ℝ) (u : Polar m) (f : ℝ → Gas m) : Source m :=
  (g.R y ^ 2) • ∫ z in Ioi (0 : ℝ),
    z⁻¹ • stressInt (ray (g.q y) z) (g.f y z) (u, f z)

def total (g : Radial) (F : Force m) (P : Profile m) (y : ℝ) : Source m :=
  stress g y (P.state y).1 (P.gas y) + F.state y

def curvature (g : Radial) (lam : ℂ) (P : Profile m) (y : ℝ) : Source m :=
  ric lam (params g y) (P.state y, (deriv P.state y).2)

/-- Transport forcing produced by a profile (left hand side moved
to the forcing convention). -/
def vlasov (g : Radial) (lam : ℂ) (P : Profile m) (y z : ℝ) : Gas m :=
  fderiv ℝ (Function.uncurry P.gas) (y,z) (z^2 / 2 + g.q y, -g.k y * z) -
    ((1 + lam) • P.gas y z - z • spin (P.gas y z) +
      gasSource (g.l y) (ray (g.q y) z) (particle g y z) (P.state y))

/-- The evolution equations, at a radial location. Intended for
positive regularity indices. Vlasov forcing appears with a plus
sign on the RHS of the directional derivative equation. -/
structure Evolution (g : Radial) (lam : ℂ) (F : Force m) (P : Profile m) (y : ℝ) :
    Prop where
  du : (deriv P.state y).1 = du (g.l y) (P.state y)
  dw : (deriv P.state y).2.1 = evolveW lam (params g y) (P.state y, total g F P y)
  dd : (-(g.q y : ℂ)) • (deriv P.state y).2.2 =
    -alpha lam (params g y) • (P.state y).2.2 +
      drive (params g y) ((P.state y).1,(P.state y).2.1,(total g F P y).2.2)
  gas : ∀ z, 0 < z → vlasov g lam P y z = F.gas y z

/-- Regular through this location; also, off the horizon,
the evolution equations. Intended for `1 ≤ n`. -/
structure ReducedAt (g : Radial) (lam : ℂ) (n : ℕ)
    (F : Force m) (P : Profile m) (y : ℝ) : Prop where
  reg : P.RegAt g n y
  evo : g.q y ≠ 0 → Evolution g lam F P y

/-- Full linearized Ricci equation at y, used along with `ReducedAt`. -/
def FullAt (g : Radial) (lam : ℂ) (F : Force m) (P : Profile m) (y : ℝ) : Prop :=
  curvature g lam P y = total g F P y

/-- Left endpoint condition. -/
def Profile.Starts (P : Profile m) (s : State m) : Prop :=
  Tendsto P.state (𝓝[>] (-4)) (𝓝 s)

/-- Horizon data, in the strong regime. `l` is typically
`𝓝[<] c` or `𝓝[>] c`. We record two extra limits to ease matching
the two sides. -/
structure Trace (g : Radial) (c : ℝ) (l : Filter ℝ)
    (P : Profile m) (M : State m) (b : BandData m) : Prop where
  state : Tendsto P.state l (𝓝 M)
  tr : ∀ e ∈ Icc (1.6 : ℝ) 1.9,
    Tendsto (fun y => P.gas y (Pair.zTr (g.q y) e)) l (𝓝 (b e))
  stress : Tendsto (fun y => stress g y (P.state y).1 (P.gas y)) l
    (𝓝 (stress g c M.1 (fun z => b (z/2))))
  qdw : Tendsto (fun y => (g.q y : ℂ) • (deriv P.state y).2.1) l (𝓝 0)

/-- Control of the tail gas at the horizon. At q=0 the quotient
is understood to be zero. -/
def Sealed (g : Radial) (c : ℝ) (n : ℕ) (P : Profile m) : Prop :=
  ∀ e ∈ Icc (1.6 : ℝ) 1.9,
    ContDiffAt ℝ n (fun t : ℝ × ℝ =>
      (g.q t.1 ^ (8*(n+1)))⁻¹ • P.gas t.1 (Pair.zTail (g.q t.1) t.2)) (c,e)

/-! ## Regularity of the coefficients -/

variable {g : Radial} {p : Pair} {i : Bool} {lam : ℂ} {n : ℕ} {y z : ℝ}

/-- Background radial smoothness to a given order. -/
structure RadialAt (g : Radial) (n : ℕ) (y : ℝ) : Prop where
  q : ContDiffAt ℝ n g.q y
  k : ContDiffAt ℝ n g.k y
  R : ContDiffAt ℝ n g.R y
  l : ContDiffAt ℝ n g.l y
  f : ∀ z, ContDiffAt ℝ n (Function.uncurry g.f) (y,z)

theorem radialAt (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (h : (p.rad i).q y ≠ 0 ∨ p.Small i n) :
    RadialAt (p.rad i) n y := by
  have r : Radial.RegularAt n (fun _ : ℝ => p.rad i) 0 y :=
    h.elim ((hp.smooth.low n i y hy).regular) (fun hs => hp.smooth.high _ _ _ hs hy)
  have d : ContDiffAt ℝ n (fun t => ((0 : ℝ), t)) y :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ⟨r.q.comp y d, r.k.comp y d, r.R.comp y d, r.l.comp y d,
    fun z => (r.f z).comp (y,z) (contDiffAt_const.prodMk contDiffAt_id)⟩

theorem cplx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {r : ℕ∞ω} {f : E → ℝ}
    (h : ContDiffAt ℝ r f x) :
    ContDiffAt ℝ r (fun t => (f t : ℂ)) x :=
  Complex.ofRealCLM.contDiff.comp_contDiffAt x h

theorem contDiffAt_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {r : ℕ∞ω} {q z : E → ℝ}
    (hq : ContDiffAt ℝ r q x) (hz : ContDiffAt ℝ r z x) (hn : z x ≠ 0) :
    ContDiffAt ℝ r (fun t => ray (q t) (z t)) x :=
  (cplx hz).prodMk ((cplx (hz.inv hn)).prodMk (cplx (Radial.contDiffAt_energy hq hz hn)))

private theorem cd_deriv {r s : ℕ∞ω} {f : ℝ → ℝ} (h : ContDiffAt ℝ r f y) (le : s+1 ≤ r) :
    ContDiffAt ℝ s (deriv f) y :=
  (h.fderiv_right le).clm_apply contDiffAt_const

theorem RadialAt.params (h : RadialAt g (n+1) y) :
    ContDiffAt ℝ n (params g) y := by
  have le : (n : ℕ∞ω) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.le_succ _
  have le' : (n : ℕ∞ω) + 1 ≤ (n+1 : ℕ) := by rw [Nat.cast_add, Nat.cast_one]
  exact (cplx (h.q.of_le le)).prodMk ((cplx (h.k.of_le le)).prodMk
    ((cplx (h.l.of_le le)).prodMk ((cplx (cd_deriv h.l le')).prodMk
      (cplx (cd_deriv h.k le')))))

theorem RadialAt.particle (h : RadialAt g (n+1) y) (z : ℝ) :
    ContDiffAt ℝ n (Function.uncurry (particle g)) (y,z) := by
  have df := (h.f z).fderiv_right (m := n) (by rw [Nat.cast_add, Nat.cast_one])
  exact (cplx ((h.f z).of_le (by exact_mod_cast Nat.le_succ n))).prodMk
    ((cplx (df.clm_apply contDiffAt_const)).prodMk
      (cplx (contDiffAt_snd.mul (df.clm_apply contDiffAt_const))))

theorem continuousAt_params (hp : p.Valid) (hy : y < p.Y - p.c (!i)) :
    ContinuousAt (params (p.rad i)) y := by
  have f := hp.frozen i y hy
  have cl := (hp.dl i y hy).continuousAt
  have cD : ContinuousAt (p.rad i).D y :=
    (hp.smooth.D i y hy).comp (f := fun t : ℝ => ((0 : ℝ),t))
      (continuousAt_const.prodMk continuousAt_id)
  have cdl : ContinuousAt (deriv (p.rad i).l) y :=
    ((cl.pow 2).sub cD).congr ((gt_mem_nhds hy).mono fun t ht => (hp.dl i t ht).deriv.symm)
  have cdk := (cd_deriv (s := 1) (hp.k_two i y hy) (by decide)).continuousAt
  exact f.dq.continuousAt.ofReal.prodMk_nhds (f.dk.continuousAt.ofReal.prodMk_nhds
    (cl.ofReal.prodMk_nhds (cdl.ofReal.prodMk_nhds cdk.ofReal)))

/-! ## Support -/

theorem particle_f_zero (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (hf : (p.rad i).f y z = 0) :
    particle (p.rad i) y z = 0 := by
  have h : IsLocalMin (Function.uncurry (p.rad i).f) (y,z) :=
    (continuousAt_fst.eventually (gt_mem_nhds hy)).mono fun _ ht =>
      hf.trans_le ((hp.frozen i _ ht).f_nonneg _)
  simp [particle, hf, Pair.fy, Pair.fz, h.fderiv_eq_zero]

theorem f_zero (hp : p.Valid) (hy : y < p.Y - p.c (!i)) (hz : 0 < z)
    (he : |Radial.energy ((p.rad i).q y) z| ∉ Ioo 1.6 1.9) :
    (p.rad i).f y z = 0 := by
  have hs {e : ℝ} (i : Bool) (h : e ∈ p.Band i) : |e| ∈ Ioo 1.6 1.9 := by
    rw [abs_of_pos ((Real.sqrt_nonneg _).trans_lt h.1)]
    exact ⟨lt_trans (by rw [Real.lt_sqrt (by norm_num)]; norm_num) h.1,
      h.2.trans ((hp.ehi_bounds i).2.trans (by norm_num))⟩
  refine le_antisymm (le_of_not_gt fun h => he ?_) ((hp.frozen i y hy).f_nonneg z)
  rcases ((hp.gas i y hy z hz).mp h).2 with h|h
  · exact hs _ h
  · simpa only [abs_neg] using hs _ h

theorem particle_zero (hp : p.Valid) (hy : y < p.Y - p.c (!i)) (hz : 0 < z)
    (he : |Radial.energy ((p.rad i).q y) z| ∉ Ioo 1.6 1.9) :
    particle (p.rad i) y z = 0 :=
  particle_f_zero hp hy (f_zero hp hy hz he)

theorem z_upper {q : ℝ} (hz : 0 < z) (he : |Radial.energy q z| ≤ 2) :
    z ≤ 5 + q := by
  have h := (abs_le.mp he).2
  rarith [Radial.energy_mul q hz.ne', h * hz, sq_nonneg (z-3)]

theorem z_lower {q : ℝ} (hz : 0 < z) (he : |Radial.energy q z| ≤ 2) :
    min 1 (|q|/3) ≤ z := by
  rcases le_total 1 z with h|h
  · exact (min_le_left ..).trans h
  refine (min_le_right ..).trans ?_
  rw [div_le_iff₀ (by norm_num), abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  constructor
  · rarith [Radial.energy_mul q hz.ne', h₂ * hz, sq_nonneg z, hz]
  · rarith [Radial.energy_mul q hz.ne', h₁ * hz, h * hz, hz]

theorem z_clip (q : ℝ) :
    ∃ a > 0, ∃ b, ∀ z, 0 < z → |Radial.energy q z| ∈ Ioo 1.6 1.9 → z ∈ Icc a b := by
  by_cases h : q = 0
  · subst q
    refine ⟨1, zero_lt_one, 4, fun z hz he => ?_⟩
    have e : Radial.energy 0 z = z/2 := by rw [Radial.energy_eq_iff hz.ne']; ring
    rw [e, abs_of_pos (half_pos hz)] at he
    constructor
    · linarith only [he.1]
    · linarith only [he.2]
  refine ⟨min 1 (|q|/3), by positivity, 5+q, fun z hz he => ?_⟩
  have h₂ := he.2.le.trans (show (1.9 : ℝ) ≤ 2 by norm_num)
  exact ⟨z_lower hz h₂, z_upper hz h₂⟩

theorem integrable_stress (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (u : Polar m) {f : ℝ → Gas m} (hf : ContinuousOn f (Ioi 0)) :
    IntegrableOn (fun z => z⁻¹ • stressInt (ray ((p.rad i).q y) z)
      ((p.rad i).f y z) (u, f z)) (Ioi (0 : ℝ)) := by
  obtain ⟨a,ha,b,h⟩ := z_clip ((p.rad i).q y)
  apply IntegrableOn.of_forall_sdiff_eq_zero (s := Icc a b) _ measurableSet_Ioi
  · intro z hz
    rw [f_zero hp hy hz.1 (fun he => hz.2 (h z hz.1 he)), Complex.ofReal_zero,
      stressInt_zero, _root_.zero_apply, smul_zero]
  apply ContinuousOn.integrableOn_Icc
  suffices ContinuousOn
      (fun z => z⁻¹ • stressInt (ray ((p.rad i).q y) z)
        ((p.rad i).f y z) (u, f z)) (Ioi (0 : ℝ)) from
    this.mono fun _ hz => ha.trans_le hz.1
  refine (continuousOn_id.inv₀ (fun _ hz => (mem_Ioi.mp hz).ne')).smul
    (ContinuousOn.clm_apply ?_ (continuousOn_const.prodMk hf))
  refine contDiff_stressScale.continuous.comp_continuousOn
    (continuousOn_const.prodMk (ContinuousOn.prodMk ?_ ?_))
  · exact fun _ hz => (contDiffAt_ray (r := 1) contDiffAt_const contDiffAt_id
      (mem_Ioi.mp hz).ne').continuousAt.continuousWithinAt
  · exact fun _ hz => (cplx ((hp.f_two i y hy _ hz).comp _
      (contDiffAt_const.prodMk contDiffAt_id))).continuousAt.continuousWithinAt

/-! ## Locality and linearity -/

@[simp] theorem stress_zero (g : Radial) (y) :
    stress g y (0 : Polar m) 0 = 0 := by
  simp only [stress, Pi.zero_apply, ← Prod.zero_eq_mk, map_zero, smul_zero,
    integral_zero]

theorem stress_add (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (u v : Polar m) {f f' : ℝ → Gas m}
    (hf : ContinuousOn f (Ioi 0)) (hf' : ContinuousOn f' (Ioi 0)) :
    stress (p.rad i) y (u+v) (f+f') =
      stress (p.rad i) y u f + stress (p.rad i) y v f' := by
  unfold stress
  simp only [Pi.add_apply, ← Prod.mk_add_mk, map_add, smul_add]
  rw [integral_add (integrable_stress hp hy u hf) (integrable_stress hp hy v hf'), smul_add]

theorem stress_smul (g : Radial) (y) (c : ℂ) (u : Polar m) (f : ℝ → Gas m) :
    stress g y (c • u) (c • f) = c • stress g y u f := by
  simp only [stress, Pi.smul_apply, ← Prod.smul_mk, map_smul,
    smul_comm _ c, integral_smul]

theorem stress_real_smul (g : Radial) (y) (c : ℝ) (u : Polar m) (f : ℝ → Gas m) :
    stress g y (c • u) (c • f) = c • stress g y u f := by
  simpa only [Complex.coe_smul] using stress_smul g y c u f

theorem stress_congr (g : Radial) (y) (u : Polar m) {f f' : ℝ → Gas m}
    (e : ∀ z, 0 < z → f z = f' z) :
    stress g y u f = stress g y u f' := by
  unfold stress
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [e z hz])

theorem stress_vacuum (g : Radial) (y) (hv : ∀ z, g.f y z = 0)
    (u : Polar m) (f : ℝ → Gas m) : stress g y u f = 0 := by
  simp [stress, hv, stressInt_zero]

variable {F G : Force m} {P Q : Profile m}

theorem total_congr (g : Radial) (e : P.IsAt y Q) (h : F.IsAt y G) :
    total g F P y = total g G Q y := by
  rw [total, total, h.state, e.state, stress_congr _ _ _ e.gas]

theorem vlasov_congr (g : Radial) (lam : ℂ) (e : ∀ᶠ t in 𝓝 y, P.IsAt t Q) (hz : 0 < z) :
    vlasov g lam P y z = vlasov g lam Q y z := by
  have h := e.self_of_nhds
  simp only [vlasov, h.gas _ hz, h.state, (Fields.gas_congr e hz).fderiv_eq]

theorem curvature_congr (g : Radial) (lam : ℂ) (e : ∀ᶠ t in 𝓝 y, P.IsAt t Q) :
    curvature g lam P y = curvature g lam Q y := by
  rw [curvature, curvature, e.self_of_nhds.state, (Fields.state_congr e).deriv_eq]

theorem ReducedAt.congr (h : ReducedAt g lam n F P y)
    (e : ∀ᶠ t in 𝓝 y, Q.IsAt t P) (f : G.IsAt y F) :
    ReducedAt g lam n G Q y := by
  have a := e.self_of_nhds
  have d := (Fields.state_congr e).deriv_eq
  have t := total_congr g a f
  refine ⟨h.reg.congr e, fun hq => ?_⟩
  have H := h.evo hq
  constructor
  · rw [a.state, d, H.du]
  · rw [a.state, d, t, H.dw]
  · rw [a.state, d, t, H.dd]
  · intro z hz
    rw [vlasov_congr g lam e hz, H.gas z hz, f.gas z hz]

theorem ReducedAt.congr_force (h : ReducedAt g lam n F P y) (f : G.IsAt y F) :
    ReducedAt g lam n G P y :=
  h.congr (Eventually.of_forall (P.isAt_self ·)) f

theorem ReducedAt.mono {k : ℕ} (h : ReducedAt g lam n F P y) (le : k ≤ n) :
    ReducedAt g lam k F P y :=
  ⟨h.reg.mono le, h.evo⟩

theorem FullAt.congr (h : FullAt g lam F P y)
    (e : ∀ᶠ t in 𝓝 y, Q.IsAt t P) (f : G.IsAt y F) :
    FullAt g lam G Q y := by
  rw [FullAt, curvature_congr g lam e, total_congr g e.self_of_nhds f]
  exact h

@[simp] theorem total_zero (g : Radial) (y) :
    total g (0 : Force m) 0 y = 0 := by
  simp [total]

@[simp] theorem vlasov_zero (g : Radial) (lam : ℂ) (y z) :
    vlasov g lam (0 : Profile m) y z = 0 := by
  simp [vlasov, show Function.uncurry (0 : ℝ → ℝ → Gas m) = 0 from rfl]

@[simp] theorem curvature_zero (g : Radial) (lam : ℂ) (y) :
    curvature g lam (0 : Profile m) y = 0 := by
  simp [curvature, ← Prod.zero_eq_mk]

theorem reducedAt_zero (g : Radial) (lam : ℂ) (n : ℕ) (y) :
    ReducedAt g lam n (0 : Force m) 0 y := by
  refine ⟨Fields.regAt_zero .., fun _ => ?_⟩
  constructor <;> simp [← Prod.zero_eq_mk]

theorem fullAt_zero (g : Radial) (lam : ℂ) (y) :
    FullAt g lam (0 : Force m) 0 y := by
  simp [FullAt]

theorem Fields.RegAt.differentiableAt (h : P.RegAt g n y) (hn : 1 ≤ n) :
    DifferentiableAt ℝ P.state y :=
  h.state.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn)

theorem Fields.RegAt.deriv_add (h : P.RegAt g n y) (h' : Q.RegAt g n y) (hn : 1 ≤ n) :
    deriv (P+Q).state y = deriv P.state y + deriv Q.state y :=
  _root_.deriv_add (h.differentiableAt hn) (h'.differentiableAt hn)

theorem total_add (F G : Force m) (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (h : P.RegAt (p.rad i) n y) (h' : Q.RegAt (p.rad i) n y) :
    total (p.rad i) (F+G) (P+Q) y =
      total (p.rad i) F P y + total (p.rad i) G Q y := by
  simp only [total, Fields.state_add, Fields.gas_add, Pi.add_apply, Prod.fst_add,
    stress_add hp hy _ _ h.continuousOn h'.continuousOn]
  rw [add_add_add_comm]

theorem curvature_add (lam : ℂ) (h : P.RegAt g n y) (h' : Q.RegAt g n y) (hn : 1 ≤ n) :
    curvature g lam (P+Q) y = curvature g lam P y + curvature g lam Q y := by
  unfold curvature
  rw [h.deriv_add h' hn, ← map_add]
  rfl

theorem vlasov_add (lam : ℂ) (h : P.RegAt g n y) (h' : Q.RegAt g n y) (hn : 1 ≤ n)
    (hz : 0 < z) :
    vlasov g lam (P+Q) y z = vlasov g lam P y z + vlasov g lam Q y z := by
  unfold vlasov
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  rw [show Function.uncurry (P+Q).gas =
    Function.uncurry P.gas + Function.uncurry Q.gas from rfl,
    fderiv_add ((h.gas z hz).differentiableAt hn') ((h'.gas z hz).differentiableAt hn')]
  simp only [_root_.add_apply, Fields.state_add, Fields.gas_add, Pi.add_apply, smul_add, map_add]
  abel

theorem ReducedAt.add (hp : p.Valid) (hy : y < p.Y - p.c (!i))
    (h : ReducedAt (p.rad i) lam n F P y)
    (h' : ReducedAt (p.rad i) lam n G Q y) (hn : 1 ≤ n) :
    ReducedAt (p.rad i) lam n (F+G) (P+Q) y := by
  refine ⟨h.reg.add h'.reg, fun hq => ?_⟩
  have a := h.evo hq
  have b := h'.evo hq
  have d := h.reg.deriv_add h'.reg hn
  have t := total_add F G hp hy h.reg h'.reg
  constructor
  · rw [d, Prod.fst_add, a.du, b.du, ← map_add]
    rfl
  · rw [d, Prod.snd_add, Prod.fst_add, a.dw, b.dw, t, ← map_add]
    rfl
  · rw [d, Prod.snd_add, Prod.snd_add, smul_add, a.dd, b.dd, t, add_add_add_comm,
      ← smul_add, ← map_add]
    rfl
  · intro z hz
    rw [vlasov_add lam h.reg h'.reg hn hz, a.gas z hz, b.gas z hz]
    rfl

theorem Profile.Starts.add {u v : State m} (h : P.Starts u) (h' : Q.Starts v) :
    (P+Q).Starts (u+v) :=
  Tendsto.add h h'

theorem Profile.starts_zero (e : ∀ᶠ y in 𝓝[>] (-4), P.IsAt y 0) :
    P.Starts 0 :=
  tendsto_const_nhds.congr' (e.mono fun _ h => h.state.symm)

variable {l : Filter ℝ} {M M' : State m} {b b' : BandData m}

theorem Trace.add (hp : p.Valid) (hl : l ≤ 𝓝 (p.c i))
    (h : Trace (p.rad i) (p.c i) l P M b)
    (h' : Trace (p.rad i) (p.c i) l Q M' b')
    (r : ∀ᶠ y in l, P.RegAt (p.rad i) n y)
    (r' : ∀ᶠ y in l, Q.RegAt (p.rad i) n y) (hn : 1 ≤ n) :
    Trace (p.rad i) (p.c i) l (P+Q) (M+M') (b+b') := by
  refine ⟨h.state.add h'.state, fun e he => ?_, ?_, ?_⟩
  · rw [Packet.add_apply]
    exact (h.tr e he).add (h'.tr e he)
  · have ha (b : BandData m) : ContinuousOn (fun z => b (z/2)) (Ioi 0) :=
      (b.continuous.comp (continuous_id.div_const _)).continuousOn
    rw [Prod.fst_add, show (fun z => (b+b') (z/2)) =
      (fun z => b (z/2)) + (fun z => b' (z/2)) from funext fun _ => Packet.add_apply ..,
      stress_add hp (hp.c_lt i) _ _ (ha b) (ha b')]
    refine (h.stress.add h'.stress).congr' ?_
    filter_upwards [r,r',hl (gt_mem_nhds (hp.c_lt i))] with y h h' hy
    exact (stress_add hp hy _ _ h.continuousOn h'.continuousOn).symm
  · rw [← add_zero (0 : Data m)]
    refine (h.qdw.add h'.qdw).congr' ?_
    filter_upwards [r,r'] with y h h'
    rw [h.deriv_add h' hn, Prod.snd_add, Prod.fst_add, smul_add]

/-! ## Consequences -/

theorem Evolution.curvature_fst (h : Evolution g lam F P y) :
    (curvature g lam P y).1 = (total g F P y).1 :=
  (ric_fst_iff ..).mpr h.dw

theorem Evolution.curvature_tf (h : Evolution g lam F P y) :
    (curvature g lam P y).2.2 = (total g F P y).2.2 :=
  (ric_tf_iff ..).mpr h.dd

theorem FullAt.evolution (h : FullAt g lam F P y)
    (du : (deriv P.state y).1 = du (g.l y) (P.state y))
    (gas : ∀ z, 0 < z → vlasov g lam P y z = F.gas y z) :
    Evolution g lam F P y :=
  ⟨du, (ric_fst_iff ..).mp (congrArg Prod.fst h),
    (ric_tf_iff ..).mp (congrArg (fun t => t.2.2) h), gas⟩

theorem ReducedAt.fast (h : ReducedAt g lam n F P y)
    (hf : FullAt g lam F P y) (hn : 1 ≤ n) (hq : g.q y ≠ 0) :
    HasDerivAt (fun y => fast lam (P.state y))
      (rapid (params g y) (fast lam (P.state y), (P.state y).2.2, total g F P y)) y := by
  rw [← fast_eq_rapid hf, params_l, ← (h.evo hq).du]
  exact ((Spec.fast lam).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt y
    (h.reg.differentiableAt hn).hasDerivAt

/-- Another regular variable, used to control the center coefficients. -/
def knot (g : Radial) (lam : ℂ) (P : Profile m) (y : ℝ) : TF m :=
  lam • (P.state y).1.2 + (-(g.q y : ℂ)) • (P.state y).2.2

section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {f : ℝ → E × H} {v : E × H}

theorem deriv_fst (h : HasDerivAt f v y) :
    HasDerivAt (fun t => (f t).1) v.1 y :=
  (ContinuousLinearMap.fst ℝ E H).hasFDerivAt.comp_hasDerivAt y h

theorem deriv_snd (h : HasDerivAt f v y) :
    HasDerivAt (fun t => (f t).2) v.2 y :=
  (ContinuousLinearMap.snd ℝ E H).hasFDerivAt.comp_hasDerivAt y h

end

theorem ReducedAt.knot (h : ReducedAt g lam n F P y)
    (hy : g.FrozenAt y) (hn : 1 ≤ n) (hq : g.q y ≠ 0) :
    HasDerivAt (knot g lam P)
      ((-(g.l y : ℂ)) • knot g lam P y +
        drive (params g y) ((P.state y).1,(P.state y).2.1,(total g F P y).2.2) -
        (P.state y).2.2) y := by
  have hs := (h.reg.differentiableAt hn).hasDerivAt
  have dx : HasDerivAt (fun y => -(g.q y : ℂ)) (g.k y : ℂ) y := by
    simpa only [Complex.ofReal_neg, neg_neg] using! hy.dq.ofReal_comp.neg
  refine (((deriv_snd (deriv_fst hs)).const_smul lam).add
    (dx.smul (deriv_snd (deriv_snd hs)))).congr_deriv ?_
  rw [(h.evo hq).du, du_apply, (h.evo hq).dd]
  simp only [Spec.knot, alpha, params_q, params_l, params_k]
  module

/-! ## Matching -/

theorem FullAt.watch (h : FullAt g lam F P y) :
    watch lam (params g y)
      ((P.state y).1,(P.state y).2.1,(g.q y : ℂ) • (deriv P.state y).2.1) =
      (total g F P y).2.1 := by
  rw [← h]
  exact (ric_watch ..).symm

/-- Passing to the horizon requires no control on d. -/
theorem limit_watch (hp : p.Valid) [l.NeBot] (hl : l ≤ 𝓝 (p.c i))
    {u : Polar m} {w t : Data m}
    (h : ∀ᶠ y in l, FullAt (p.rad i) lam F P y)
    (hu : Tendsto (fun y => (P.state y).1) l (𝓝 u))
    (hw : Tendsto (fun y => (P.state y).2.1) l (𝓝 w))
    (ht : Tendsto (fun y => (total (p.rad i) F P y).2.1) l (𝓝 t))
    (hq : Tendsto (fun y => ((p.rad i).q y : ℂ) • (deriv P.state y).2.1) l (𝓝 0)) :
    watch lam (params (p.rad i) (p.c i)) (u,w,0) = t := by
  have hc : Continuous
      (fun r : Params × Polar m × Data m × Data m => watch lam r.1 r.2) :=
    (contDiff_watch.continuous.comp (continuous_const.prodMk continuous_fst)).clm_apply
      continuous_snd
  have h₁ := (continuousAt_params hp (hp.c_lt i)).mono_left hl
  have h₂ := (hc.tendsto _).comp (h₁.prodMk_nhds (hu.prodMk_nhds (hw.prodMk_nhds hq)))
  exact tendsto_nhds_unique (h₂.congr' (h.mono fun _ E => E.watch)) ht

theorem watch_zero (hp : p.Valid) (hRe : 0 ≤ lam.re) (w : Data m)
    (h : watch lam (params (p.rad i) (p.c i)) (0,w,0) = 0) :
    w = 0 := by
  refine watch_inj hRe ?_ ?_ w h
  · rw [params_k, Complex.ofReal_re]
    exact neg_le.mp (hp.κ_le i)
  · simp [hp.q_c]

theorem Trace.watch (hp : p.Valid) [l.NeBot] (hl : l ≤ 𝓝 (p.c i))
    (tr : Trace (p.rad i) (p.c i) l P M b)
    (h : ∀ᶠ y in l, FullAt (p.rad i) lam F P y)
    (hc : ContinuousAt F.state (p.c i)) :
    watch lam (params (p.rad i) (p.c i)) (M.1,M.2.1,0) =
      (Spec.stress (p.rad i) (p.c i) M.1 (fun z => b (z/2)) + F.state (p.c i)).2.1 :=
  limit_watch hp hl h tr.state.fst_nhds tr.state.snd_nhds.fst_nhds
    (tr.stress.add (hc.mono_left hl)).snd_nhds.fst_nhds tr.qdw

/-- Matching w across the horizon, given traces that match just
in the polar metric variable and transverse gas. -/
theorem w_match (hp : p.Valid) (hRe : 0 ≤ lam.re) (hc : ContinuousAt F.state (p.c i))
    (tr : Trace (p.rad i) (p.c i) (𝓝[<] (p.c i)) P M b)
    (tr' : Trace (p.rad i) (p.c i) (𝓝[>] (p.c i)) Q M' b)
    (h : ∀ᶠ y in 𝓝[<] (p.c i), FullAt (p.rad i) lam F P y)
    (h' : ∀ᶠ y in 𝓝[>] (p.c i), FullAt (p.rad i) lam F Q y)
    (e : M.1 = M'.1) :
    M.2.1 = M'.2.1 := by
  apply sub_eq_zero.mp
  apply watch_zero (i := i) hp hRe
  rw [← sub_self M.1, ← sub_self (0 : Data m), ← Prod.mk_sub_mk, ← Prod.mk_sub_mk,
    map_sub, tr.watch hp nhdsWithin_le_nhds h hc, e,
    tr'.watch hp nhdsWithin_le_nhds h' hc, sub_self, sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
