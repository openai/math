module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn.Gear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Volterra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Phase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Propagation through turns (PRS I.C)

Work in potential `x > 0` on the primary. The potential plays the
role of time for the metric equations. It's unsuitable as time
for the gas equation (turns!), so integrate that in `z`, from
the turn for each energy. We obtain the gas from the turn packet and
the path of metric variables at larger potential values. Substituting
this into the stress gives a closed equation on paths.

See "Continuation up to the horizon" (I.C.2; here stopping at an
arbitrary positive potential), the ordinary interval part of "The
Fredholm property" (I.C.3), and the last paragraph of "Analytic
dependence away from the horizon" (I.C.5).

* `Model.gas`, `Model.push`: gas and metric RHS as functions of a state path.
* `Strip.action`: the RHS is a bounded linear map:

      (state path, turn packet) ⟶ state path.

  In particular we can use this with `Volterra.solve`.
* `Trip`: the resulting evolution system solved on the whole primary.
* `Strip.path`, `Edge.box`: solution operator and snapshot operator;
  analytic dependence on parameters.
* `Side.sends`, `Side.return_link`: converting to/from classical profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open Sphere Set Filter Function MeasureTheory
open scoped ContDiff Topology FastInstances FastInstances.Normed Tempo

-- Also focus real/complex tower search on normed spaces.

local instance (priority := 1100) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] :
    IsScalarTower ℝ ℂ E := by infer_instance

section Propagation

variable {m : ℕ}
variable {P X : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {U : Set P} {n : ℕ} {x : X}

section Nice
open SmoothBranching.Extensions
variable {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

/-- A regular parametrized function; parameters complex, spatial argument real. -/
structure Nice (U : Set P) (n : ℕ) (x : X) (f : P → X → E) : Prop where
  cd : ∀ p ∈ U, ContDiffAt ℝ n (uncurry f) (p, x)
  diff : ∀ p ∈ U, DifferentiableAt ℂ (fun a => f a x) p

theorem nice_space {f : X → E} (h : ContDiffAt ℝ n f x) :
    Nice U n x (fun _ => f) :=
  ⟨fun p _ => h.comp (p, x) contDiffAt_snd, fun _ _ => differentiableAt_const _⟩

theorem nice_const {e : E} : Nice U n x (fun _ _ => e) :=
  nice_space contDiffAt_const

namespace Nice
variable {f g : P → X → E} {p : P}

theorem fixed (h : Nice U n x f) (hp : p ∈ U) : ContDiffAt ℝ n (f p) x :=
  (h.cd p hp).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem mono {k : ℕ} (h : Nice U n x f) (le : k ≤ n) : Nice U k x f :=
  ⟨fun _ hp => (h.cd _ hp).of_le (by exact_mod_cast le), h.diff⟩

theorem comp {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {t : Y → X} (y : Y)
    (ht : ContDiffAt ℝ n t y) (h : Nice U n (t y) f) :
    Nice U n y (fun p z => f p (t z)) :=
  ⟨fun p hp => (h.cd p hp).comp (p, y)
    (contDiffAt_fst.prodMk (ht.comp (p, y) contDiffAt_snd)), h.diff⟩

theorem prodMk {g : P → X → F} (h : Nice U n x f) (k : Nice U n x g) :
    Nice U n x (fun p z => (f p z, g p z)) :=
  ⟨fun _ hp => (h.cd _ hp).prodMk (k.cd _ hp),
    fun _ hp => (h.diff _ hp).prodMk (k.diff _ hp)⟩

theorem fst {f : P → X → E × F} (h : Nice U n x f) :
    Nice U n x (fun p z => (f p z).1) :=
  ⟨fun _ hp => (h.cd _ hp).fst,
    fun _ hp => (h.diff _ hp).fst⟩

theorem snd {f : P → X → E × F} (h : Nice U n x f) :
    Nice U n x (fun p z => (f p z).2) :=
  ⟨fun _ hp => (h.cd _ hp).snd,
    fun _ hp => (h.diff _ hp).snd⟩

theorem add (h : Nice U n x f) (k : Nice U n x g) :
    Nice U n x (fun p z => f p z + g p z) :=
  ⟨fun _ hp => (h.cd _ hp).add (k.cd _ hp),
    fun _ hp => (h.diff _ hp).add (k.diff _ hp)⟩

theorem sub (h : Nice U n x f) (k : Nice U n x g) :
    Nice U n x (fun p z => f p z - g p z) :=
  ⟨fun _ hp => (h.cd _ hp).sub (k.cd _ hp),
    fun _ hp => (h.diff _ hp).sub (k.diff _ hp)⟩

theorem neg (h : Nice U n x f) :
    Nice U n x (fun p z => -f p z) :=
  ⟨fun _ hp => (h.cd _ hp).neg,
    fun _ hp => (h.diff _ hp).neg⟩

theorem inv {f : P → X → ℂ} (h : Nice U n x f) (hn : ∀ p ∈ U, f p x ≠ 0) :
    Nice U n x (fun p z => (f p z)⁻¹) :=
  ⟨fun _ hp => (h.cd _ hp).inv (hn _ hp),
    fun _ hp => (h.diff _ hp).inv (hn _ hp)⟩

theorem mul {f g : P → X → ℂ} (h : Nice U n x f) (k : Nice U n x g) :
    Nice U n x (fun p z => f p z * g p z) :=
  ⟨fun _ hp => (h.cd _ hp).mul (k.cd _ hp),
    fun _ hp => (h.diff _ hp).mul (k.diff _ hp)⟩

theorem smul {f : P → X → ℂ} (h : Nice U n x f) (k : Nice U n x g) :
    Nice U n x (fun p z => f p z • g p z) :=
  ⟨fun _ hp => (h.cd _ hp).smul (k.cd _ hp),
    fun _ hp => (h.diff _ hp).smul (k.diff _ hp)⟩

theorem map {g : E → F} (h : Nice U n x f) (k : ContDiff ℂ ω g) :
    Nice U n x (fun p z => g (f p z)) :=
  ⟨fun _ hp => ((k.restrict_scalars ℝ).of_le le_top).comp_contDiffAt _ (h.cd _ hp),
    fun _ hp => (k.differentiable (by decide) _).comp _ (h.diff _ hp)⟩

theorem apply {g : P → X → E →L[ℂ] F}
    (k : Nice U n x g) (h : Nice U n x f) :
    Nice U n x (fun p z => g p z (f p z)) :=
  (k.prodMk h).map (contDiff_fst.clm_apply contDiff_snd)

end Nice

theorem nice_integral [CompleteSpace E] (hu : IsOpen U)
    {a b : X → ℝ} {f : P → X × ℝ → E}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (h : ∀ t ∈ uIcc (a x) (b x), Nice U n (x,t) f) :
    Nice U n x (fun p y => ∫ t in a y..b y, f p (y,t)) := by
  constructor
  · intro p hp
    exact (ha.comp (p,x) contDiffAt_snd).integral (hb.comp (p,x) contDiffAt_snd)
      (fun t ht => ((h t ht).cd p hp).comp ((p,x),t)
        (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)))
      (by simp)
  · refine fun p hp => (Holo.interval hu ?_ ?_).differentiableAt (hu.mem_nhds hp)
    · rintro ⟨p,t⟩ ⟨hp,ht⟩
      have g : ContDiffAt ℝ n (fun v : P × ℝ => (v.1,x,v.2)) (p,t) :=
        contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
      exact ((((h t ht).cd p hp).comp (p,t) g)).continuousAt.continuousWithinAt
    · exact fun t ht _ hp => ((h t ht).diff _ hp).differentiableWithinAt

theorem nice_zero (hu : IsOpen U) {s : Set X} (hs : s ∈ 𝓝 x) {f : P → X → E}
    (h : ContinuousOn (uncurry f) (U ×ˢ s))
    (hd : DifferentiableOn ℂ (fun p => f p x) U) :
    Nice U 0 x f :=
  ⟨fun _ hp => contDiffAt_zero.mpr ⟨_, prod_mem_nhds (hu.mem_nhds hp) hs, h⟩,
    fun _ hp => hd.differentiableAt (hu.mem_nhds hp)⟩

end Nice

/-! ## Characteristics -/

abbrev fuel (x z : ℝ) : ℝ := Radial.energy (-x) z

def ride (e z : ℝ) : ℝ := e*z - z^2/2

theorem cd_ride {e z : X → ℝ} {r : ℕ∞ω}
    (he : ContDiffAt ℝ r e x) (hz : ContDiffAt ℝ r z x) :
    ContDiffAt ℝ r (fun t => ride (e t) (z t)) x :=
  (he.mul hz).sub ((hz.pow _).div_const _)

structure Legs (e z : ℝ) : Prop where
  pos : 0 < z
  span : 0 < ride e z

section
variable {q z e t : ℝ}
theorem ride_fuel (hz : 0 < z) : ride (fuel q z) z = q := by
  unfold ride
  rw [← (Radial.energy_eq_iff hz.ne').mp (show Radial.energy (-q) z = fuel q z from rfl)]
  ring

theorem fuel_legs (hq : 0 < q) (hz : 0 < z) : Legs (fuel q z) z :=
  ⟨hz, (ride_fuel hz).symm ▸ hq⟩

theorem turn_legs (he : 0 < e) : Legs e e :=
  ⟨he, by unfold ride; nlinarith⟩

theorem ride_le (ht : t ∈ uIcc e z) : ride e z ≤ ride e t := by
  unfold ride
  rcases mem_uIcc.mp ht with ⟨h,k⟩ | ⟨h,k⟩
  · nlinarith
  · nlinarith

namespace Legs
variable (l : Legs e z)
include l

theorem fuel_eq : fuel (ride e z) z = e :=
  (Radial.energy_eq_iff l.pos.ne').mpr (by unfold ride; ring)

theorem lt : z < 2*e := by
  apply lt_of_mul_lt_mul_right _ l.pos.le
  have h := l.span
  unfold ride at h
  linear_combination 2 * h

theorem epos : 0 < e := by linarith only [l.lt,l.pos]

theorem path (ht : t ∈ uIcc e z) : Legs e t :=
  ⟨(lt_min l.epos l.pos).trans_le ht.1, l.span.trans_le (ride_le ht)⟩

theorem bound (he : e < 2.5) : ride e z < 4 := by
  unfold ride
  nlinarith only [l.epos, he, sq_nonneg (e-z)]

theorem eventually : ∀ᶠ t in 𝓝 z, Legs e t := by
  have h := (cd_ride (x := z) (r := 0) (e := fun _ => e)
    contDiffAt_const contDiffAt_id).continuousAt
  filter_upwards [lt_mem_nhds l.pos, h.eventually (lt_mem_nhds l.span)] with t ht hr
  exact ⟨ht,hr⟩

end Legs
end

/-! ## Model equations -/

/-- Coefficients needed on the punctured primary, in potential coordinates. -/
structure Model where
  lam : ℂ
  par : ℝ → Params
  radius : ℝ → ℂ
  dot : ℝ → ℝ → Particle

structure Sound (M : Model) : Prop where
  k : ∀ x, 0 < x → (M.par x).k ≠ 0
  dot : ∀ x, 0 < x → ∀ z, 0 < z → fuel x z ∉ Ioo 1.6 1.9 → M.dot x z = 0

structure Ready (U : Set P) (n : ℕ) (V : P → Model) : Prop where
  open_ : IsOpen U
  sound : ∀ p ∈ U, Sound (V p)
  lam : Nice U n (0 : ℝ) (fun p _ => (V p).lam)
  par : ∀ x, 0 < x → Nice U n x (fun p => (V p).par)
  radius : ∀ x, 0 < x → Nice U n x (fun p => (V p).radius)
  dot : ∀ x, 0 < x → ∀ z, 0 < z → Nice U n (x,z) (fun p => uncurry (V p).dot)

abbrev Fit (M : Model) (n : ℕ) : Prop := Ready (univ : Set ℂ) n (fun _ => M)

namespace Model
variable (M : Model)

def time (x z : ℝ) : ℂ := (-(M.par x).k * z)⁻¹

def pitch (x z : ℝ) : ℂ × ℂ :=
  (M.time x z * (1 + M.lam), M.time x z * (-z))

def emit (x z : ℝ) (s : State m) : Gas m :=
  M.time x z • gasSource (M.par x).l (ray (-x) z) (M.dot x z) s

def phase (e z : ℝ) : ℂ × ℂ :=
  ∫ t in e..z, M.pitch (ride e t) t

/-- The gas propagator from the turn, and its inverse. -/
def lift (e z : ℝ) : Gas m →L[ℂ] Gas m :=
  gear spin (M.phase e z).1 (M.phase e z).2

def back (e z : ℝ) : Gas m →L[ℂ] Gas m :=
  gear spin (-(M.phase e z).1) (-(M.phase e z).2)

@[simp] theorem lift_back (e z) (v : Gas m) : M.lift e z (M.back e z v) = v :=
  gear_cancel ..

@[simp] theorem back_lift (e z) (v : Gas m) : M.back e z (M.lift e z v) = v := by
  simpa only [back,lift,neg_neg] using
    gear_cancel spin (-(M.phase e z).1) (-(M.phase e z).2) v

def drip (u : ℝ → State m) (e z : ℝ) : Gas m :=
  M.back e z (M.emit (ride e z) z (u (ride e z)))

def gain (u : ℝ → State m) (e z : ℝ) : Gas m :=
  ∫ t in e..z, M.drip u e t

/-- The gas reconstructed from a path `u` and turn packet `b`. -/
def gas (u : ℝ → State m) (b : BandData m) (x z : ℝ) : Gas m :=
  let e := fuel x z
  M.lift e z (b e + M.gain u e z)

theorem gas_ride (u : ℝ → State m) (b : BandData m) {e z : ℝ} (l : Legs e z) :
    M.back e z (M.gas u b (ride e z) z) = b e + M.gain u e z := by
  simp only [gas, l.fuel_eq, back_lift]

@[simp] theorem back_self (e : ℝ) (v : Gas m) : M.back e e v = v := by
  simp [back,phase,gear_zero]

theorem gas_turn (u : ℝ → State m) (b : BandData m) {e : ℝ} (he : 0 < e) :
    M.gas u b (ride e e) e = b e := by
  simpa [gain] using M.gas_ride u b (turn_legs he)

def low (x : ℝ) := x / (x + 2)

def kernel (u : ℝ → State m) (b : BandData m) (x z : ℝ) : Source m :=
  (z : ℂ)⁻¹ • stressInt (ray (-x) z) (M.dot x z).1 ((u x).1, M.gas u b x z)

def load (u : ℝ → State m) (b : BandData m) (x : ℝ) : Source m :=
  (M.radius x * M.radius x) • ∫ z in low x..4, M.kernel u b x z

/-- Metric state evolution in potential. -/
def speed (x : ℝ) (s : State m) (S : Source m) : State m :=
  let p := M.par x
  p.k⁻¹ • (du p.l s, evolveW M.lam p (s,S),
    (x : ℂ)⁻¹ • (-alpha M.lam p • s.2.2 + drive p (s.1,s.2.1,S.2.2)))

def push (u : ℝ → State m) (b : BandData m) (x : ℝ) : State m :=
  M.speed x (u x) (M.load u b x)

theorem speed_add (x) (s : State m) (S T : Source m) :
    M.speed x s (S+T) = M.speed x s S + M.speed x 0 T := by
  unfold speed
  dsimp only
  rw [← smul_add]
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, zero_add, Prod.snd_add,
    Prod.mk_add_mk, ← smul_add, add_assoc, ← map_add, add_zero]

@[simp] theorem speed_zero (x) : M.speed x (0 : State m) 0 = 0 := by
  simp [speed, ← Prod.zero_eq_mk]

theorem speed_smul (c : ℂ) (x) (s : State m) (S : Source m) :
    M.speed x (c • s) (c • S) = c • M.speed x s S := by
  unfold speed
  dsimp only
  rw [smul_comm c]
  simp only [Prod.smul_fst, Prod.smul_snd, ← Prod.smul_mk, map_smul,
    smul_comm _ c, ← smul_add]

theorem gas_smul (c : ℂ) (u : ℝ → State m) (b : BandData m) (x z : ℝ) :
    M.gas (c • u) (c • b) x z = c • M.gas u b x z := by
  simp only [gas, gain, drip, emit, Pi.smul_apply, Packet.smul_apply, map_smul,
    smul_comm _ c, intervalIntegral.integral_smul, ← smul_add]

theorem push_smul (c : ℂ) (u : ℝ → State m) (b : BandData m) (x : ℝ) :
    M.push (c • u) (c • b) x = c • M.push u b x := by
  simp only [push, load, kernel, Pi.smul_apply, gas_smul,
    Prod.smul_fst, ← Prod.smul_mk, map_smul, smul_comm _ c,
    intervalIntegral.integral_smul, speed_smul]

@[simp] theorem gas_zero (x z) : M.gas (0 : ℝ → State m) 0 x z = 0 := by
  simpa using M.gas_smul (m := m) 0 0 0 x z

@[simp] theorem push_zero (x) : M.push (0 : ℝ → State m) 0 x = 0 := by
  simpa using M.push_smul (m := m) 0 0 0 x

theorem gain_eq_zero (u : ℝ → State m) {e z : ℝ}
    (h : ∀ t ∈ uIcc e z, M.dot (ride e t) t = 0 ∨ u (ride e t) = 0) :
    M.gain u e z = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ => 0) ?_).trans (by simp)
  intro t ht
  rcases h t ht with h|h <;> simp [drip,emit,h,gasSource_zero]

@[simp] theorem gain_zero (e z) : M.gain (0 : ℝ → State m) e z = 0 :=
  M.gain_eq_zero _ fun _ _ => Or.inr rfl

theorem low_pos {x : ℝ} (hx : 0 < x) : 0 < low x := by unfold low; positivity

theorem low_le {x : ℝ} (hx : 0 < x) : low x ≤ 4 := by
  unfold low
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem interval_pos {x z : ℝ} (hx : 0 < x) (hz : z ∈ uIcc (low x) 4) : 0 < z :=
  (lt_min (low_pos hx) (by norm_num)).trans_le hz.1

end Model

open Model

namespace Sound
variable {M : Model} (s : Sound M) {q z : ℝ}
include s

theorem off (u : ℝ → State m) (b : BandData m)
    (hq : 0 < q) (hz : 0 < z) (he : fuel q z ∉ Ioo 1.6 1.9) :
    M.gas u b q z = 0 := by
  simp only [gas, Packet.vanish _ he, zero_add]
  rw [gain_eq_zero, map_zero]
  intro t ht
  have l := (fuel_legs hq hz).path ht
  exact Or.inl (s.dot _ l.span _ l.pos (by rw [l.fuel_eq]; exact he))

theorem gas_causal {u v : ℝ → State m} (b : BandData m)
    (hq : 0 < q) (h : EqOn u v (uIcc 4 q)) (hz : 0 < z) :
    M.gas u b q z = M.gas v b q z := by
  by_cases he : fuel q z ∈ Ioo 1.6 1.9
  · have hg : M.gain u (fuel q z) z = M.gain v (fuel q z) z := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only [drip]
      rw [h]
      have lo := ride_le ht
      rw [ride_fuel hz] at lo
      exact mem_uIcc.mpr (.inr ⟨lo, ((fuel_legs hq hz).path ht).bound
        (he.2.trans (by norm_num)) |>.le⟩)
    simp only [gas, hg]
  · rw [s.off _ _ hq hz he, s.off _ _ hq hz he]

theorem causal {u v : ℝ → State m} (b : BandData m)
    (hq : 0 < q) (h : EqOn u v (uIcc 4 q)) :
    M.push u b q = M.push v b q := by
  unfold push load
  rw [h right_mem_uIcc]
  refine congrArg _ (congrArg _ (intervalIntegral.integral_congr ?_))
  intro t ht
  rw [kernel, kernel, h right_mem_uIcc, s.gas_causal _ hq h (interval_pos hq ht)]

end Sound

/-! ## Regularity -/

namespace Ready
variable {V : P → Model} (r : Ready U n V) {p : P}
include r

theorem mono {k : ℕ} (le : k ≤ n) : Ready U k V :=
  ⟨r.open_, r.sound, r.lam.mono le,
    fun _ hx => (r.par _ hx).mono le, fun _ hx => (r.radius _ hx).mono le,
    fun _ hx _ hz => (r.dot _ hx _ hz).mono le⟩

theorem fixed (hp : p ∈ U) : Fit (V p) n :=
  ⟨isOpen_univ, fun _ _ => r.sound _ hp, nice_const,
    fun _ hx => nice_space ((r.par _ hx).fixed hp),
    fun _ hx => nice_space ((r.radius _ hx).fixed hp),
    fun _ hx _ hz => nice_space ((r.dot _ hx _ hz).fixed hp)⟩

theorem lam' : Nice U n x (fun p _ => (V p).lam) :=
  r.lam.comp x contDiffAt_const

variable {q e z : ℝ}

theorem speed (hq : 0 < q) {u : P → ℝ → State m} {T : P → ℝ → Source m}
    (hu : Nice U n q u) (ht : Nice U n q T) :
    Nice U n q (fun p x => (V p).speed x (u p x) (T p x)) := by
  have d := r.par _ hq
  have k := d.snd.fst
  have l := d.snd.snd.fst
  have a := (((r.lam'.add k).add (nice_const (e := 1))).sub (d.fst.mul l)).neg
  have f : Nice U n q (fun _ x => (x : ℂ)⁻¹) :=
    nice_space ((cplx contDiffAt_id).inv (by exact_mod_cast hq.ne'))
  exact (k.inv (fun _ hp => (r.sound _ hp).k _ hq)).smul
    (((l.map contDiff_du).apply hu).prodMk
      ((((r.lam'.prodMk d).map contDiff_evolveW).apply (hu.prodMk ht)).prodMk
        (f.smul ((a.smul hu.snd.snd).add
          ((d.map contDiff_drive).apply (hu.fst.prodMk (hu.snd.fst.prodMk ht.snd.snd)))))))

theorem time (hq : 0 < q) (hz : 0 < z) :
    Nice U n (q,z) (fun p => uncurry (V p).time) :=
  ((((r.par _ hq).comp (q,z) contDiffAt_fst).snd.fst.neg).mul
    (nice_space (cplx contDiffAt_snd))).inv fun _ hp =>
      mul_ne_zero (neg_ne_zero.mpr ((r.sound _ hp).k _ hq)) (by exact_mod_cast hz.ne')

theorem pitch (hq : 0 < q) (hz : 0 < z) :
    Nice U n (q,z) (fun p => uncurry (V p).pitch) :=
  ((r.time hq hz).mul (nice_const.add r.lam')).prodMk
    ((r.time hq hz).mul (nice_space (cplx contDiffAt_snd)).neg)

theorem phase (l : Legs e z) :
    Nice U n (e,z) (fun p => uncurry (V p).phase) :=
  nice_integral r.open_ contDiffAt_fst contDiffAt_snd (fun t ht =>
    (r.pitch (l.path ht).span (l.path ht).pos).comp ((e,z),t)
      ((cd_ride contDiffAt_fst.fst contDiffAt_snd).prodMk contDiffAt_snd))

theorem lift (l : Legs e z) :
    Nice U n (e,z) (fun p => uncurry (Model.lift (m := m) (V p))) :=
  (r.phase l).map (gear_contDiff spin)

theorem back (l : Legs e z) :
    Nice U n (e,z) (fun p => uncurry (Model.back (m := m) (V p))) :=
  (r.phase l).neg.map (gear_contDiff spin)

variable {u : P → ℝ → State m} (hu : ∀ x, 0 < x → Nice U n x u)
include hu

theorem emit (hq : 0 < q) (hz : 0 < z) :
    Nice U n (q,z) (fun p t => (V p).emit t.1 t.2 (u p t.1)) := by
  have a := ((r.par _ hq).comp (q,z) contDiffAt_fst).snd.snd.fst
  exact (r.time hq hz).smul (((nice_const.prodMk (a.prodMk ((nice_space
    (contDiffAt_ray contDiffAt_fst.neg contDiffAt_snd hz.ne')).prodMk
    (r.dot _ hq _ hz)))).map contDiff_gasScale).apply ((hu _ hq).comp (q,z) contDiffAt_fst))

theorem drip (l : Legs e z) :
    Nice U n (e,z) (fun p => uncurry ((V p).drip (u p))) :=
  (r.back l).apply ((r.emit hu l.span l.pos).comp (e,z)
    ((cd_ride contDiffAt_fst contDiffAt_snd).prodMk contDiffAt_snd))

theorem gain (l : Legs e z) :
    Nice U n (e,z) (fun p => uncurry ((V p).gain (u p))) :=
  nice_integral r.open_ contDiffAt_fst contDiffAt_snd (fun t ht =>
    (r.drip hu (l.path ht)).comp ((e,z),t) (contDiffAt_fst.fst.prodMk contDiffAt_snd))

variable {b : P → BandData m} (hb : ∀ e, Nice U n e (fun p => (b p : ℝ → Gas m)))
include hb

theorem gas (hq : 0 < q) (hz : 0 < z) :
    Nice U n (q,z) (fun p => uncurry ((V p).gas (u p) (b p))) := by
  have l := fuel_legs hq hz
  have d : ContDiffAt ℝ n (uncurry fuel) (q,z) :=
    Radial.contDiffAt_energy contDiffAt_fst.neg contDiffAt_snd hz.ne'
  exact ((r.lift l).comp (q,z) (d.prodMk contDiffAt_snd)).apply
    (((hb _).comp (q,z) d).add ((r.gain hu l).comp (q,z) (d.prodMk contDiffAt_snd)))

theorem kernel (hq : 0 < q) (hz : 0 < z) :
    Nice U n (q,z) (fun p => uncurry ((V p).kernel (u p) (b p))) := by
  have a : Nice U n (q,z) (fun _ t => (t.2 : ℂ)⁻¹) :=
    nice_space ((cplx contDiffAt_snd).inv (by exact_mod_cast hz.ne'))
  exact a.smul (((nice_const.prodMk ((nice_space
    (contDiffAt_ray contDiffAt_fst.neg contDiffAt_snd hz.ne')).prodMk
    (r.dot _ hq _ hz).fst)).map contDiff_stressScale).apply
    (((hu _ hq).comp (q,z) contDiffAt_fst).fst.prodMk (r.gas hu hb hq hz)))

theorem load (hq : 0 < q) :
    Nice U n q (fun p => (V p).load (u p) (b p)) := by
  have d : ContDiffAt ℝ n low q :=
    contDiffAt_id.div (contDiffAt_id.add contDiffAt_const) (by positivity)
  exact ((r.radius _ hq).mul (r.radius _ hq)).smul (nice_integral r.open_ d contDiffAt_const
    (fun t ht => r.kernel hu hb hq (interval_pos hq ht)))

theorem push (hq : 0 < q) :
    Nice U n q (fun p => (V p).push (u p) (b p)) :=
  r.speed hq (hu _ hq) (r.load hu hb hq)

end Ready

/-- Regular on positive arguments. -/
def Across {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (u : ℝ → E) :=
  ∀ x, 0 < x → ContDiffAt ℝ n u x

namespace Across
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E}

theorem mono {k : ℕ} (h : Across n u) (le : k ≤ n) : Across k u :=
  fun _ hx => (h _ hx).of_le (by exact_mod_cast le)

theorem of_cont (h : ContinuousOn u (Ioi 0)) : Across 0 u :=
  fun _ hx => contDiffAt_zero.mpr ⟨_, Ioi_mem_nhds hx, h⟩

theorem nice [NormedSpace ℂ E] (h : Across n u) :
    ∀ x, 0 < x → Nice (univ : Set ℂ) n x (fun _ => u) :=
  fun _ hx => nice_space (h _ hx)

end Across

namespace Fit
variable {M : Model} {q e z : ℝ} {u : ℝ → State m} {b : BandData m}

theorem ok (h : Fit M n) : Sound M := h.sound 0 trivial

theorem gas_cd (h : Fit M n) (hu : Across n u) (hb : ContDiff ℝ n b)
    (hq : 0 < q) (hz : 0 < z) :
    ContDiffAt ℝ n (uncurry (M.gas u b)) (q,z) :=
  (h.gas hu.nice (fun _ => nice_space hb.contDiffAt) hq hz).fixed (mem_univ 0)

theorem push_cd (h : Fit M n) (hu : Across n u) (hb : ContDiff ℝ n b) :
    Across n (M.push u b) :=
  fun _ hq => (h.push hu.nice (fun _ => nice_space hb.contDiffAt) hq).fixed (mem_univ 0)

/-! ## Characteristic equation -/

theorem der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (l : Legs e z) (hf : ∀ t, Legs e t → ContinuousAt f t) :
    HasDerivAt (fun z => ∫ t in e..z, f t) (f z) z := by
  have ho : IsOpen {t | Legs e t} := isOpen_iff_mem_nhds.mpr fun _ h => Legs.eventually h
  exact intervalIntegral.integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable (fun _ ht => (hf _ (l.path ht)).continuousWithinAt))
    (ContinuousAt.stronglyMeasurableAtFilter ho hf z l) (hf _ l)

theorem phase_der (h : Fit M n) (l : Legs e z) :
    HasDerivAt (M.phase e) (M.pitch (ride e z) z) z :=
  der l (fun t lt => (((h.pitch lt.span lt.pos).fixed (mem_univ 0)).comp t
    (f := fun t => (ride e t,t))
    ((cd_ride contDiffAt_const contDiffAt_id).prodMk contDiffAt_id)).continuousAt)

theorem gain_der (h : Fit M n) (hu : Across n u) (l : Legs e z) :
    HasDerivAt (M.gain u e) (M.drip u e z) z :=
  der l (fun t lt => (((h.drip hu.nice lt).fixed (mem_univ 0)).comp t
    (contDiffAt_const.prodMk contDiffAt_id)).continuousAt)

/-- Differentiating after applying the inverse gas propagator reduces the
characteristic equation to an explicit integral. -/
theorem back_der (h : Fit M n) (l : Legs e z) {f : ℝ → Gas m} {d : Gas m}
    (df : HasDerivAt f d z) :
    HasDerivAt (fun t => M.back e t (f t)) (M.drip u e z) z ↔
      d = (M.pitch (ride e z) z).1 • f z + (M.pitch (ride e z) z).2 • spin (f z)
        + M.emit (ride e z) z (u (ride e z)) := by
  have ph := h.phase_der l
  have f₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z ph
  have f₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z ph
  have g : HasDerivAt (fun t => M.back e t (f t)) (M.back e z
      (d - (M.pitch (ride e z) z).1 • f z - (M.pitch (ride e z) z).2 • spin (f z))) z :=
    hasDerivWithinAt_univ.mp (gear_deriv_neg spin f₁.hasDerivWithinAt
      f₂.hasDerivWithinAt df.hasDerivWithinAt)
  rw [← sub_eq_iff_eq_add', ← sub_sub]
  constructor
  · intro hf
    simpa [drip] using congrArg (M.lift e z) (g.unique hf)
  · intro he
    rw [he] at g
    exact g

end Fit

/-! ## Evolving the state

On a compact segment of the primary, use the causal Volterra solver on
paths. The initial potential is 4 (center end). We allow both increasing
and decreasing `x` from there for convenience. Outside that segment we
can use path values given by constant extension; the formula for `push`
doesn't care. -/

variable {M : Model} {V : P → Model}

/-- Extracting an operator on a Banach space: it suffices to check
differentiability and homogeneity. -/
theorem linearize {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}
    (h : DifferentiableAt ℂ f 0) (hom : ∀ (c : ℂ) y, f (c • y) = c • f y) (y : E) :
    fderiv ℂ f 0 y = f y := by
  have d : HasDerivAt (fun c : ℂ => c • y) y 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const y
  have D : HasFDerivAt f (fderiv ℂ f 0) ((0 : ℂ) • y) := by
    rw [zero_smul]
    exact h.hasFDerivAt
  refine (D.comp_hasDerivAt _ d).unique ?_
  simpa only [Function.comp_def, hom, one_smul] using
    (hasDerivAt_id' (0 : ℂ)).smul_const (f y)

structure Strip where
  lo : ℝ
  hi : ℝ
  start : (4 : ℝ) ∈ Icc lo hi
  pos : 0 < lo

namespace Strip
variable (J : Strip)

open Volterra

abbrev K := Icc J.lo J.hi

abbrev Trail (m : ℕ) := C(J.K, State m)
abbrev Input (m : ℕ) := J.Trail m × BandData m

def tab (f : ℝ → State m) : J.Trail m := ContinuousMap.mkD (fun x => f x) 0

theorem tab_eval {f : ℝ → State m} (hf : ContinuousOn f J.K) (x : J.K) :
    J.tab f x = f x := by
  rw [tab, ContinuousMap.mkD_of_continuous (show Continuous (fun x : J.K => f x)
    from hf.domRestrict)]
  rfl

def spool (M : Model) (a : J.Input m) : J.Trail m :=
  J.tab (M.push (atTime a.1) a.2)

def action (M : Model) : J.Input m →L[ℂ] J.Trail m :=
  fderiv ℂ (J.spool M) 0

theorem positive {x : ℝ} (hx : x ∈ J.K) : 0 < x :=
  J.pos.trans_le hx.1

theorem spool_eval (h : Fit M 0) (a : J.Input m) (x : J.K) :
    J.spool M a x = M.push (atTime a.1) a.2 x := by
  have c := h.push_cd (.of_cont (continuous_atTime a.1).continuousOn)
    (contDiff_zero.mpr a.2.continuous)
  exact J.tab_eval (fun _ hx => (c _ (J.positive hx)).continuousAt.continuousWithinAt) x

theorem diff_tabulate {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {s : Set ℝ} [CompactSpace s] (hu : IsOpen U)
    {f : P → ℝ → E} (hf : ∀ x ∈ s, Nice U 0 x f) :
    DifferentiableOn ℂ (fun p => ContinuousMap.mkD (fun x : s => f p x) 0) U := by
  apply Holo.mkD hu
  · rintro ⟨p,x⟩ ⟨hp,-⟩
    exact (((hf x x.property).cd _ hp).continuousAt.comp
      (f := fun r : P × s => (r.1,(r.2:ℝ)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
      ).continuousWithinAt
  · exact fun x _ hp => ((hf x x.2).diff _ hp).differentiableWithinAt

theorem nice_time {a : P → J.Trail m} (hu : IsOpen U) (ha : DifferentiableOn ℂ a U)
    (x : ℝ) :
    Nice U 0 x (fun p => atTime (a p)) := by
  have le := J.start.1.trans J.start.2
  simp only [show ∀ p, atTime (a p) = fun x => a p (projIcc _ _ le x)
    from fun _ => funext (atTime_eq _ le)]
  apply nice_zero hu (s := univ) univ_mem
  · exact (ha.continuousOn.comp continuousOn_fst (fun _ h => h.1)).eval
      (continuous_projIcc.comp continuous_snd).continuousOn
  · exact (ContinuousMap.evalCLM ℂ (projIcc _ _ le x)).differentiable.comp_differentiableOn ha

theorem nice_packet {b : P → BandData m} (hu : IsOpen U) (hb : DifferentiableOn ℂ b U)
    (e : ℝ) :
    Nice U 0 e (fun p => (b p : ℝ → Gas m)) := by
  apply nice_zero hu (s := univ) univ_mem
  · exact Packet.continuous_eval.comp_continuousOn
      ((hb.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
  · simp only [← Packet.eval_apply]
    exact (Packet.eval e).differentiable.comp_differentiableOn hb

theorem diff_spool (r : Ready U 0 V)
    {a : P → J.Input m} (ha : DifferentiableOn ℂ a U) :
    DifferentiableOn ℂ (fun p => J.spool (V p) (a p)) U :=
  diff_tabulate r.open_ fun _ hx => r.push
    (fun _ _ => J.nice_time r.open_ ha.fst _)
    (nice_packet r.open_ ha.snd) (J.positive hx)

theorem smul_time (c : ℂ) (a : J.Trail m) :
    atTime (c • a) = c • atTime a := by
  funext x
  simp only [Pi.smul_apply, atTime_eq _ (J.start.1.trans J.start.2)]
  rfl

theorem any_parameter (h : Fit M n) :
    Ready (univ : Set P) n (fun _ => M) :=
  ⟨isOpen_univ, fun _ _ => h.ok, nice_const,
    fun _ hx => nice_space ((h.par _ hx).fixed (mem_univ 0)),
    fun _ hx => nice_space ((h.radius _ hx).fixed (mem_univ 0)),
    fun _ hx _ hz => nice_space ((h.dot _ hx _ hz).fixed (mem_univ 0))⟩

theorem action_apply (h : Fit M 0) (a : J.Input m) :
    J.action M a = J.spool M a := by
  apply linearize
  · exact (J.diff_spool (any_parameter h) differentiableOn_id).differentiableAt univ_mem
  · intro c a
    refine ContinuousMap.ext fun x => ?_
    rw [J.spool_eval h, ContinuousMap.smul_apply, J.spool_eval h,
      Prod.smul_fst, Prod.smul_snd, smul_time, push_smul]

theorem action_eval (h : Fit M 0) (a : J.Input m) (x : J.K) :
    J.action M a x = M.push (atTime a.1) a.2 x := by
  rw [J.action_apply h, J.spool_eval h]

theorem diff_action (r : Ready U 0 V) :
    DifferentiableOn ℂ (fun p => J.action (m := m) (V p)) U :=
  Holo.of_clm_banach r.open_ (fun _ =>
    (J.diff_spool r (differentiableOn_const _)).congr (fun _ hp => J.action_apply (r.fixed hp) _))

def self (M : Model) : J.Trail m →L[ℂ] J.Trail m :=
  (J.action M).comp (ContinuousLinearMap.inl ..)

theorem self_causal (h : Fit M 0) :
    Causal 4 (J.self (m := m) M) := by
  intro a b x he
  change J.action M (a,0) x = J.action M (b,0) x
  rw [J.action_eval h,J.action_eval h]
  apply h.ok.causal _ (J.positive x.2)
  intro t ht
  have ht' := uIcc_subset_Icc J.start x.2 ht
  simpa only [atTime_mem _ ht'] using he ⟨_,ht'⟩ ht

def resolvent (M : Model) : State m × J.Trail m →L[ℂ] J.Trail m :=
  solve J.start (J.self M)

theorem diff_resolvent (r : Ready U 0 V) :
    DifferentiableOn ℂ (fun p => J.resolvent (m := m) (V p)) U :=
  fun p hp =>
    (differentiableAt_solve J.start (J.self_causal (r.fixed hp))).comp_differentiableWithinAt p
      ((J.diff_action r p hp).clm_comp (differentiableWithinAt_const _))

/-- State solution on a strip. -/
def run (M : Model) (s : State m) (b : BandData m) (f : J.Trail m) : J.Trail m :=
  J.resolvent M (s,J.action M (0,b) + f)

/-- Solving on a strip. Extension outside the strip doesn't matter,
even though the function `push` takes the whole extension as input. -/
structure Trek (M : Model) (s : State m) (b : BandData m) (f u : ℝ → State m) : Prop where
  cont : ContinuousOn u J.K
  start : u 4 = s
  eqn : ∀ x ∈ interior J.K, HasDerivAt u (M.push u b x + f x) x

variable {s : State m} {b : BandData m} {f u v : ℝ → State m}

theorem self_eval (h : Fit M 0) (a g : J.Trail m) (b : BandData m)
    {x} (hx : x ∈ J.K) :
    atTime (J.self M a + (J.action M (0,b) + g)) x =
      M.push (atTime a) b x + g ⟨x,hx⟩ := by
  rw [atTime_mem _ hx, ← add_assoc, self, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
    ContinuousMap.add_apply, J.action_eval h]

theorem exists_trek (h : Fit M 0) (s : State m) (b : BandData m) (hf : ContinuousOn f J.K) :
    ∃ u, J.Trek M s b f u := by
  let a := J.run M s b (J.tab f)
  obtain ⟨e,d⟩ := (solves_iff J.start (J.self_causal h)
    s (J.action M (0,b) + J.tab f) a).mp rfl
  refine ⟨atTime a, (continuous_atTime a).continuousOn, e, fun x hx => ?_⟩
  have dx := (d x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  rwa [J.self_eval h _ _ _ (interior_subset hx), J.tab_eval hf] at dx

theorem ftc (g : J.Trail m) (cu : ContinuousOn u J.K)
    (du : ∀ x ∈ interior J.K, HasDerivAt u (atTime g x) x)
    {x} (hx : x ∈ J.K) :
    (∫ t in 4..x, atTime g t) = u x - u 4 := by
  have D {a b} (hab : a ≤ b) (ha : a ∈ J.K) (hb : b ∈ J.K) :
      (∫ t in a..b, atTime g t) = u b - u a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (cu.mono (Icc_subset_Icc ha.1 hb.2)) (fun t ht => du t ?_)
      ((continuous_atTime g).intervalIntegrable _ _)
    rw [interior_Icc]
    exact ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩
  rcases le_total 4 x with h|h
  · exact D h J.start hx
  · rw [intervalIntegral.integral_symm, D h hx J.start, neg_sub]

theorem Trek.tabulate {J} (t : Trek J M s b f u) (h : Fit M 0)
    (g : J.Trail m) (hg : ∀ x : J.K, g x = f x) :
    J.tab u = J.run M s b g := by
  refine (eq_solve_iff J.start (J.self_causal h) s (J.action M (0,b) + g) _).mpr ?_
  let v := J.self M (J.tab u) + (J.action M (0,b) + g)
  have dv (x) (hx : x ∈ interior J.K) : HasDerivAt u (atTime v x) x := by
    unfold v
    have hx' := interior_subset hx
    have eq : EqOn (atTime (J.tab u)) u (uIcc 4 x) := by
      intro y hy
      rw [atTime_mem _ (uIcc_subset_Icc J.start hx' hy), J.tab_eval t.cont]
    rw [J.self_eval h _ _ _ hx', hg, h.ok.causal b (J.positive hx') eq]
    exact t.eqn x hx
  refine ContinuousMap.ext fun x => ?_
  rw [J.tab_eval t.cont, ContinuousMap.add_apply, prim_apply, J.ftc v t.cont dv x.2,
    ContinuousMap.const_apply, t.start, add_sub_cancel]

theorem Trek.eval {J} (t : Trek J M s b f u) (h : Fit M 0)
    (g : J.Trail m) (hg : ∀ x : J.K, g x = f x)
    {x} (hx : x ∈ J.K) :
    u x = atTime (J.run M s b g) x := by
  rw [← t.tabulate h g hg, atTime_mem _ hx, J.tab_eval t.cont]

theorem Trek.zero {J} (t : Trek J M 0 0 f u) (h : Fit M 0) (hf : ∀ x ∈ J.K, f x = 0)
    {x} (hx : x ∈ J.K) :
    u x = 0 := by
  rw [t.eval h 0 (fun x => (hf x x.2).symm) hx, run, atTime_mem _ hx]
  simp [← Prod.zero_eq_mk]

theorem Trek.mono {I J} (t : Trek J M s b f u) (sub : I.K ⊆ J.K) :
    Trek I M s b f u :=
  ⟨t.cont.mono sub, t.start, fun x hx => t.eqn x (interior_mono sub hx)⟩

/-- Strip with endpoints at the center end and `x`. -/
def short {x : ℝ} (hx : 0 < x) : Strip :=
  ⟨min 4 x,max 4 x,left_mem_uIcc,lt_min (by norm_num) hx⟩

end Strip

open Strip Volterra

/-- A state path solving on all positive potentials. -/
structure Trip (M : Model) (s : State m) (b : BandData m) (f u : ℝ → State m) : Prop where
  start : u 4 = s
  eqn : ∀ x, 0 < x → HasDerivAt u (M.push u b x + f x) x

theorem exists_trip (h : Fit M 0) (s : State m) (b : BandData m)
    {f : ℝ → State m} (hf : Across 0 f) :
    ∃ u, Trip M s b f u := by
  have cf (J : Strip) : ContinuousOn f J.K := fun _ hx =>
    (hf _ (J.positive hx)).continuousAt.continuousWithinAt
  let u x := if hx : 0 < x then
      atTime ((short hx).run M s b ((short hx).tab f)) x else 0
  have loc (x : ℝ) (hx : 0 < x) :
      u 4 = s ∧ HasDerivAt u (M.push u b x + f x) x := by
    obtain ⟨l,hl,hlt⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 4) hx)
    obtain ⟨r,hgt⟩ := exists_gt (max 4 x)
    let J : Strip := ⟨l,r,⟨(lt_min_iff.mp hlt).1.le,(max_lt_iff.mp hgt).1.le⟩,hl⟩
    have ht : x ∈ interior J.K := by
      rw [interior_Icc]
      exact ⟨(lt_min_iff.mp hlt).2,(max_lt_iff.mp hgt).2⟩
    obtain ⟨v,t⟩ := J.exists_trek h s b (cf J)
    have e : EqOn u v J.K := by
      intro y hy
      let I := short (J.positive hy)
      have sub : I.K ⊆ J.K := uIcc_subset_Icc J.start hy
      exact (dite_eq_left (J.positive hy)).trans
        ((t.mono sub).eval h _ (I.tab_eval (cf I)) right_mem_uIcc).symm
    refine ⟨(e J.start).trans t.start, ?_⟩
    rw [h.ok.causal b hx (e.mono (uIcc_subset_Icc J.start (interior_subset ht)))]
    exact (t.eqn x ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp ht) e)
  exact ⟨u,(loc 1 zero_lt_one).1,fun x hx => (loc x hx).2⟩

namespace Trip
variable {s : State m} {b : BandData m} {f u : ℝ → State m}

theorem trek (t : Trip M s b f u) (J : Strip) : J.Trek M s b f u :=
  ⟨fun _ hx => (t.eqn _ (J.positive hx)).continuousAt.continuousWithinAt, t.start,
    fun x hx => t.eqn x (J.positive (interior_subset hx))⟩

theorem base (t : Trip M s b f u) : Across 0 u :=
  Across.of_cont (fun _ hx => (t.eqn _ hx).continuousAt.continuousWithinAt)

theorem step (t : Trip M s b f u) (h : Fit M n) (hb : ContDiff ℝ n b)
    (hf : Across n f) (hu : Across n u) :
    Across (n+1) u := by
  suffices d : ContDiffOn ℝ (n+1) u (Ioi 0) by
    intro x hx
    rw [Nat.cast_add, Nat.cast_one]
    exact d.contDiffAt (Ioi_mem_nhds hx)
  have cd : ContDiffOn ℝ n (fun x => M.push u b x + f x) (Ioi 0) :=
    fun _ hx => ((h.push_cd hu hb _ hx).add (hf _ hx)).contDiffWithinAt
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun _ hx => (t.eqn _ hx).differentiableAt.differentiableWithinAt,
      by simp, cd.congr (fun _ hx => (t.eqn _ hx).deriv)⟩

theorem reg (t : Trip M s b f u) (h : Fit M n) (hb : ContDiff ℝ n b)
    (hf : Across n f) : Across n u := by
  induction n with
  | zero => exact t.base
  | succ n ih =>
    have h' := h.mono (Nat.le_succ _)
    have hf' := hf.mono (Nat.le_succ _)
    have hb' : ContDiff ℝ n b := hb.of_le (by exact_mod_cast Nat.le_succ n)
    exact t.step h' hb' hf' (ih h' hb' hf')

end Trip

namespace Strip
variable (J : Strip)

open Metric

theorem compact_prim {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [ProperSpace E] :
    IsCompactOperator (prim (E := E) J.start) := by
  let L := prim (E := E) J.start
  let h := (ContinuousMap.isometryEquivBoundedOfCompact J.K E).toHomeomorph
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    L.toLinearMap one_pos).mpr (h.isCompact_image.mp ?_)
  rw [h.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : E) ‖L‖) _ ?_ ?_
  · rintro _ x ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [mem_closedBall_zero_iff] at hu ⊢
    exact ((L u).norm_coe_le_norm x).trans ((L.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hu))
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [ball_mem_nhds x hε] with y hy
    rintro ⟨_,_,⟨u,hu,rfl⟩,rfl⟩
    have bound (t) (ht : t ∈ J.K) : ‖atTime u t‖ ≤ 1 := by
      rw [atTime_mem _ ht]
      exact (u.norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp hu)
    have le := (convex_Icc J.lo J.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun _ ht => prim_deriv J.start u ht) bound x.2 y.2
    rw [one_mul, ← dist_eq_norm, ← dist_eq_norm, atTime_coe, atTime_coe] at le
    rw [dist_comm]
    exact le.trans_lt hy

open ContinuousLinearMap in
/-- The homogeneous path operator, from the center end and turn packet. -/
def path (M : Model) : State m × BandData m →L[ℂ] J.Trail m :=
  (J.resolvent M).comp
    ((fst ..).prod ((J.action M).comp ((inr ..).comp (snd ..))))

theorem path_apply (M : Model) (s : State m) (b : BandData m) :
    J.path M (s,b) = J.run M s b 0 := by rw [run, add_zero]; rfl

theorem diff_path (r : Ready U 0 V) :
    DifferentiableOn ℂ (fun p => J.path (m := m) (V p)) U := by
  refine Holo.of_clm_banach r.open_ (fun ⟨s,b⟩ => ?_)
  exact (J.diff_resolvent r).clm_apply
    ((differentiableOn_const s).prodMk ((J.diff_action r).clm_apply (differentiableOn_const (0,b))))

theorem Trek.path_eq {s : State m} {b : BandData m} {u : ℝ → State m} {J : Strip}
    (t : J.Trek M s b 0 u) (h : Fit M 0) :
    EqOn u (atTime (J.path M (s,b))) J.K := by
  intro x hx
  rw [path_apply]
  exact t.eval h 0 (fun _ => rfl) hx

theorem compact_turn (h : Fit M 0) :
    IsCompactOperator (fun b : BandData m => J.path M (0,b)) := by
  let L : BandData m →L[ℂ] J.Trail m :=
    (J.self M).comp ((J.path M).comp (ContinuousLinearMap.inr ..)) +
      (J.action M).comp (ContinuousLinearMap.inr ..)
  have e (b : BandData m) : J.path M (0,b) = prim J.start (L b) := by
    have w := (eq_solve_iff J.start (J.self_causal h) 0
      (J.action M (0,b)) (J.path M (0,b))).mp rfl
    rw [ContinuousMap.const_zero, zero_add] at w
    exact w
  rw [funext e]
  let : ProperSpace (State m) := FiniteDimensional.proper ℂ _
  exact (compact_prim J).comp_clm L

end Strip
end Propagation

/-!
## The state and packets between turns and horizon

Extract a snapshot at a fixed potential. Instead of the horizon,
this snapshot already catches the structure needed for analytic
continuation. In particular consider the turn-to-transverse block:
* direct transport is bijective;
* the rest is compact since it factors through the state path;
* smooth output implies smooth input by a regularity bootstrap.
-/

open Model Strip Volterra Run

variable {m n : ℕ}

/-- Potential at which both packets run clear of turns. -/
structure Edge where
  r : ℝ
  mem : r ∈ Ioo 0 1

namespace Edge
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ P]
variable {U : Set P} {M : Model} {V : P → Model}
variable (a : Edge) (w : Wing)

abbrev span : Strip := short a.mem.1

theorem member : a.r ∈ a.span.K := right_mem_uIcc

abbrev z (e : ℝ) := w.z (-a.r) e

variable {e : ℝ}

theorem chart (he : 1.5 < e) : w.Chart (-a.r) e :=
  ⟨neg_lt_neg a.mem.2, he, fun _ => neg_ne_zero.mpr a.mem.1.ne'⟩

theorem fuel_z (he : 1.5 < e) : fuel a.r (a.z w e) = e := by
  have c := a.chart w he
  exact (abs_of_pos (fuel_legs a.mem.1 c.pos).epos).symm.trans c.abs_eng

theorem legs (he : 1.5 < e) : Legs e (a.z w e) := by
  have l := fuel_legs a.mem.1 (a.chart w he).pos
  rwa [a.fuel_z w he] at l

theorem cd_z (he : 1.5 < e) : ContDiffAt ℝ n (a.z w) e :=
  (a.chart w he).cd_z contDiffAt_const contDiffAt_id

def raw (M : Model) (v : a.span.Input m) (e : ℝ) : Gas m :=
  M.gas (atTime v.1) v.2 a.r (a.z w e)

def read (M : Model) (v : a.span.Input m) : BandData m :=
  Packet.mk (a.raw w M v)

def panel (M : Model) : a.span.Input m →L[ℂ] BandData m :=
  fderiv ℂ (a.read w M) 0

theorem nice_raw (r : Ready U 0 V) {v : P → a.span.Input m}
    (d : DifferentiableOn ℂ v U) (he : 1.5 < e) :
    Nice U 0 e (fun p => a.raw w (V p) (v p)) := by
  have hz : ContDiffAt ℝ (0:ℕ) (fun t => (a.r, a.z w t)) e :=
    contDiffAt_const.prodMk (a.cd_z w he)
  have h := (r.gas (fun _ _ => nice_time _ r.open_ d.fst _)
    (nice_packet r.open_ d.snd) a.mem.1 (a.chart w he).pos).comp e hz
  exact h

theorem diff_read (r : Ready U 0 V) {v : P → a.span.Input m}
    (d : DifferentiableOn ℂ v U) :
    DifferentiableOn ℂ (fun p => a.read w (V p) (v p)) U := by
  simp only [read, Packet.mk_eq]
  exact Packet.project.differentiable.comp_differentiableOn
    (diff_tabulate r.open_ (fun _ he => a.nice_raw w r d (wide he)))

theorem on_wide {f : ℝ → Gas m}
    (hc : ∀ t, 1.5 < t → ContinuousAt f t)
    (hv : ∀ t, 1.5 < t → t ∉ Ioo 1.6 1.9 → f t = 0)
    (he : 1.5 < e) :
    Packet.mk f e = f e := by
  by_cases he' : e ∈ Ioo 1.6 1.9
  · exact Packet.mk_on (fun t ht => (hc t (wide ht)).continuousWithinAt)
      (hv _ (by norm_num) (by simp)) (hv _ (by norm_num) (by simp))
      (Ioo_subset_Icc_self he')
  · rw [Packet.vanish _ he', hv _ he he']

theorem read_eval (h : Fit M 0) (v : a.span.Input m) (he : 1.5 < e) :
    a.read w M v e = a.raw w M v e := by
  apply on_wide _ _ he
  · exact fun _ ht => ((a.nice_raw w h (differentiableOn_const v) ht).fixed
      (mem_univ 0)).continuousAt
  · exact fun _ ht hno => h.ok.off _ _ a.mem.1 (a.chart w ht).pos
      (by rw [a.fuel_z w ht]; exact hno)

theorem panel_apply (h : Fit M 0) (v : a.span.Input m) :
    a.panel w M v = a.read w M v := by
  apply linearize
  · exact (a.diff_read w (any_parameter h) differentiableOn_id).differentiableAt univ_mem
  · intro c v
    refine Packet.ext_band (fun e he => ?_)
    rw [a.read_eval w h _ (wide he), Packet.smul_apply, a.read_eval w h _ (wide he),
      raw, raw, Prod.smul_fst, Prod.smul_snd, smul_time, gas_smul]

theorem diff_panel (r : Ready U 0 V) :
    DifferentiableOn ℂ (fun p => a.panel w (m := m) (V p)) U :=
  Holo.of_clm_banach r.open_ fun _ =>
    (a.diff_read w r (differentiableOn_const _)).congr
      (fun _ hp => a.panel_apply w (r.fixed hp) _)

/-- The state path together with the turn packet itself as input for the panel. -/
def data (M : Model) : State m × BandData m →L[ℂ] a.span.Input m :=
  (a.span.path M).prod (ContinuousLinearMap.snd ..)

open Run.Wing

def box (M : Model) : Box m :=
  ((ContinuousMap.evalCLM ℂ (⟨a.r,a.member⟩ : a.span.K)).comp (a.span.path M)).prod
    (((a.panel tr M).prod (a.panel ta M)).comp (a.data M))

theorem diff_box (r : Ready U 0 V) :
    DifferentiableOn ℂ (fun p => a.box (m := m) (V p)) U := by
  refine Holo.of_clm_banach r.open_ fun v => ?_
  have d := (a.span.diff_path r).clm_apply (differentiableOn_const v)
  have f : DifferentiableOn ℂ (fun p => a.data (V p) v) U := d.prodMk (differentiableOn_const _)
  exact ((ContinuousMap.evalCLM ℂ (⟨a.r,a.member⟩ : a.span.K)).differentiable.comp_differentiableOn
    d).prodMk (((a.diff_panel tr r).clm_apply f).prodMk ((a.diff_panel ta r).clm_apply f))

variable {s : State m} {b : BandData m} {u : ℝ → State m}

theorem state (h : Fit M 0) (t : a.span.Trek M s b 0 u) :
    u a.r = (a.box M (s,b)).1 :=
  (t.path_eq h a.member).trans (atTime_mem _ a.member)

theorem packet (h : Fit M 0) (t : a.span.Trek M s b 0 u) :
    Packet.mk (fun e => M.gas u b a.r (a.z w e)) =
      a.panel w M (a.data M (s,b)) := by
  rw [a.panel_apply w h]
  refine Packet.mk_congr (fun e he => ?_)
  exact h.ok.gas_causal b a.mem.1 (t.path_eq h) (a.chart w (wide he)).pos

theorem packet_eval (h : Fit M 0) (t : a.span.Trek M s b 0 u) (he : 1.5 < e) :
    a.panel w M (a.data M (s,b)) e = M.gas u b a.r (a.z w e) := by
  rw [a.panel_apply w h, a.read_eval w h _ he]
  exact (h.ok.gas_causal b a.mem.1 (t.path_eq h) (a.chart w he).pos).symm

/-! ## Direct transport -/

def direct (M : Model) : BandData m →L[ℂ] BandData m :=
  (a.panel w M).comp (ContinuousLinearMap.inr ..)

theorem direct_eval (h : Fit M 0) (b : BandData m) (he : 1.5 < e) :
    a.direct w M b e = M.lift e (a.z w e) (b e) := by
  change a.panel w M (0,b) e = _
  rw [a.panel_apply w h, a.read_eval w h _ he]
  have eq : atTime (0 : a.span.Trail m) = 0 := by
    funext x
    rw [atTime_eq _ (a.span.start.1.trans a.span.start.2)]
    rfl
  simp only [raw, eq, gas, a.fuel_z w he, gain_zero, add_zero]

theorem cd_back (h : Fit M n) {b : BandData m} (hb : ContDiff ℝ n b)
    (he : 1.5 < e) :
    ContDiffAt ℝ n (fun t => M.back t (a.z w t) (b t)) e := by
  have d := ((h.back (m := m) (a.legs w he)).comp e
    (contDiffAt_id.prodMk (a.cd_z w he))).apply (nice_space hb.contDiffAt)
  exact d.fixed (mem_univ 0)

theorem bijective (h : Fit M 0) :
    Bijective (a.direct w (m := m) M) := by
  constructor
  · intro b c eq
    refine Packet.ext_band (fun e he => ?_)
    have e₁ := a.direct_eval w h b (wide he)
    rw [eq, a.direct_eval w h _ (wide he)] at e₁
    simpa using congrArg (M.back e (a.z w e)) e₁.symm
  intro c
  let f (e : ℝ) := M.back e (a.z w e) (c e)
  refine ⟨Packet.mk f, Packet.ext_band (fun e he => ?_)⟩
  have hc (t) (ht : 1.5 < t) : ContinuousAt f t :=
    (a.cd_back w h (contDiff_zero.mpr c.continuous) ht).continuousAt
  have hv (t) (_ht : 1.5 < t) (hn : t ∉ Ioo 1.6 1.9) : f t = 0 := by
    unfold f; rw [Packet.vanish _ hn, map_zero]
  rw [a.direct_eval w h _ (wide he), on_wide hc hv (wide he)]
  exact lift_back ..

theorem fred (h : Fit M 0) :
    ∃ B : BandData m →L[ℂ] BandData m, Bijective B ∧
      IsCompactOperator (block (m := m) (a.box M) - B) := by
  refine ⟨_, a.bijective tr h, ?_⟩
  have eq : ⇑(block (m := m) (a.box M) - a.direct tr (m := m) M) =
      fun b => a.panel tr M (a.span.path M (0,b),0) := by
    funext b
    change a.panel tr M (a.span.path M (0,b),b) - a.panel tr M (0,b) = _
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, sub_self]
  rw [eq]
  exact (a.span.compact_turn h).clm_comp ((a.panel tr M).comp (ContinuousLinearMap.inl ..))

theorem vacuum (h : Fit M 0) (hv : ∀ x, 0 < x → ∀ z, 0 < z → M.dot x z = 0) :
    Bijective (block (m := m) (a.box M)) := by
  have eq : block (m := m) (a.box M) = a.direct tr M := by
    refine ContinuousLinearMap.ext (fun b => Packet.ext_band (fun e he => ?_))
    change a.panel tr M (a.span.path M (0,b),b) e = _
    rw [a.panel_apply tr h, a.read_eval tr h _ (wide he), a.direct_eval tr h _ (wide he)]
    simp only [raw, gas, a.fuel_z tr (wide he)]
    rw [gain_eq_zero, add_zero]
    intro t ht
    have l := (a.legs tr (wide he)).path ht
    exact Or.inl (hv _ l.span _ l.pos)
  rw [eq]
  exact a.bijective tr h

/-! ## Regularity bootstrap -/

theorem recover (h : Fit M n) (t : Trip M s b 0 u) (hu : Across n u)
    (hd : ContDiff ℝ n (a.box M (s,b)).2.1) :
    ContDiff ℝ n b := by
  refine contDiff_iff_contDiffAt.mpr (fun e => ?_)
  by_cases he : 1.5 < e
  · have gain := ((h.gain hu.nice (a.legs tr he)).comp e
      (contDiffAt_id.prodMk (a.cd_z tr he))).fixed (mem_univ 0)
    refine ((a.cd_back tr h hd he).sub gain).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds he] with j hj
    change b j = M.back j _ (a.panel tr M (a.data M (s,b)) j) - _
    rw [a.packet_eval tr (h.mono (Nat.zero_le _)) (t.trek _) hj]
    simp only [gas, a.fuel_z tr hj, back_lift, uncurry_apply_pair, id_eq, add_sub_cancel_right]
  · have he' : e < 1.6 := (le_of_not_gt he).trans_lt (by norm_num)
    refine contDiffAt_const.congr_of_eventuallyEq
      (show (b : ℝ → _) =ᶠ[𝓝 e] fun _ => 0 from ?_)
    filter_upwards [gt_mem_nhds he'] with j hj
    exact b.vanish (fun h => hj.asymm h.1)

theorem regular (h : Fit M n) (hd : ContDiff ℝ n (a.box M (s,b)).2.1) :
    ContDiff ℝ n b := by
  induction n with
  | zero => exact contDiff_zero.mpr b.continuous
  | succ n ih =>
    have hn := h.mono (Nat.le_succ _)
    have hb := ih hn (hd.of_le (by exact_mod_cast Nat.le_succ n))
    obtain ⟨u,t⟩ := exists_trip (hn.mono (Nat.zero_le _)) s b (f := 0) (fun _ _ => contDiffAt_const)
    have hf : Across n (0 : ℝ → State m) := fun _ _ => contDiffAt_const
    exact a.recover h t (t.step hn hb hf (t.reg hn hb hf)) hd

end Edge

/-! ## Returning to real backgrounds -/

def reset (x : ℝ) := if 0 < x then x else 1

theorem reset_pos (x) : 0 < reset x := by unfold reset; split <;> [assumption; positivity]
theorem reset_eq {x} (hx : 0 < x) : reset x = x := ite_eq_left hx

theorem cd_reset {x} (hx : 0 < x) : ContDiffAt ℝ n reset x :=
  contDiffAt_id.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun _ ht => reset_eq ht)

/-- Bundle the parameters for one primary. -/
structure Side where
  p : Pair
  i : Bool
  lam : ℂ
  hp : p.Valid

namespace Side
variable (d : Side) {x y z : ℝ}

abbrev g := d.p.rad d.i
abbrev c := d.p.c d.i

def X (y) := -d.g.q y
def Y (x) := d.p.yOf d.i (reset x)

theorem c_left : -4 < d.c := lt_trans (by norm_num) (d.hp.c_lower _)
theorem X_pos (hy : y < d.c) : 0 < d.X y := neg_pos.mpr (d.hp.q_neg _ _ hy)
theorem X_four : d.X (-4) = 4 := by
  unfold X
  rw [(d.hp.core _ _ (by norm_num)).q]
  norm_num

theorem Y_lt (x) : d.Y x < d.c := d.hp.yOf_lt _ (reset_pos x)
theorem Y_lt' (x) : d.Y x < d.p.Y - d.p.c (!d.i) := (d.Y_lt x).trans (d.hp.c_lt _)
theorem q_reset (x) : d.g.q (d.Y x) = -reset x := d.hp.q_yOf _ (reset_pos x).le
theorem q (hx : 0 < x) : d.g.q (d.Y x) = -x := by rw [d.q_reset, reset_eq hx]

theorem XY (hx : 0 < x) : d.X (d.Y x) = x := by rw [X,d.q hx,neg_neg]
theorem YX (hy : y < d.c) : d.Y (d.X y) = y := by
  rw [Y, reset_eq (d.X_pos hy)]
  exact d.hp.yOf_neg_q (d.hp.mem_flank hy.le)
theorem Y_four : d.Y 4 = -4 := by simpa only [d.X_four] using d.YX d.c_left

theorem X_anti : StrictAntiOn d.X (Iio d.c) :=
  (d.hp.strictMonoOn_q d.i).neg.mono (fun _ hx => d.hp.mem_flank (mem_Iio.mp hx).le)

theorem Y_anti : StrictAntiOn d.Y (Ioi 0) := by
  intro x hx y hy hxy
  apply lt_of_not_ge
  intro h
  have a := d.X_anti.antitoneOn (d.Y_lt x) (d.Y_lt y) h
  rw [d.XY hx, d.XY hy] at a
  exact hxy.not_ge a

theorem X_mem (hy : y ∈ Ioo (-4) d.c) : d.X y ∈ Ioo 0 4 :=
  ⟨d.X_pos hy.2, (d.X_anti d.c_left hy.2 hy.1).trans_eq d.X_four⟩

theorem Y_mem (hx : x ∈ Ioo 0 4) : d.Y x ∈ Ioo (-4) d.c :=
  ⟨d.Y_four.symm.trans_lt (d.Y_anti hx.1 (by norm_num) hx.2), d.Y_lt x⟩

theorem radial (hy : y < d.c) : RadialAt d.g n y :=
  radialAt d.hp (hy.trans (d.hp.c_lt _)) (.inl (d.hp.q_neg _ _ hy).ne)

theorem cd_X (hy : y < d.c) : ContDiffAt ℝ n d.X y := (d.radial hy).q.neg

theorem cd_Y (hx : 0 < x) : ContDiffAt ℝ n d.Y x :=
  (contDiffAt_infty.mp (d.hp.smooth.yOf (Eventually.of_forall fun _ => d.hp)
    d.i (reset_pos x)) n).comp x (f := fun t => ((0:ℝ), reset t))
      (contDiffAt_const.prodMk (cd_reset hx))

theorem der_Y (hx : 0 < x) : HasDerivAt d.Y (d.g.k (d.Y x))⁻¹ x := by
  rw [Y, reset_eq hx]
  exact (d.hp.deriv_yOf _ hx.le).congr_of_eventuallyEq
    ((lt_mem_nhds hx).mono fun t ht => congrArg _ (reset_eq ht))

theorem tendsto_Y : Tendsto d.Y (𝓝[<] 4) (𝓝[>] (-4)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [d.Y_four] using
      (d.der_Y (x := 4) (by norm_num)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 4))
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 4 by norm_num)] with t ht
    exact (d.Y_mem ht).1

theorem k_ne (x) : d.g.k (d.Y x) ≠ 0 :=
  (d.hp.k_neg _ _ (d.Y_lt x).le).ne

def model : Model where
  lam := d.lam
  par x := params d.g (d.Y x)
  radius x := d.g.R (d.Y x)
  dot x := particle d.g (d.Y x)

theorem sound : Sound d.model where
  k x _ := Complex.ofReal_ne_zero.mpr (d.k_ne x)
  dot x hx z hz h := particle_zero d.hp (d.Y_lt' x) hz (by
    rw [d.q hx, abs_of_pos (fuel_legs hx hz).epos]
    exact h)

theorem vacuum (hv : ¬d.p.Live) (x : ℝ) (_hx : 0 < x) (z : ℝ) (_hz : 0 < z) :
    d.model.dot x z = 0 :=
  particle_f_zero d.hp (d.Y_lt' x) (((d.hp.vacuum hv d.i).2.2 _ (d.Y_lt' x)).f _)

theorem fit (n : ℕ) : Fit d.model n := by
  refine ⟨isOpen_univ, fun _ _ => d.sound, nice_const,
    fun _ hx => nice_space ?_, fun _ hx => nice_space ?_, fun x hx z _ => nice_space ?_⟩
  · exact (d.radial (d.Y_lt _)).params.comp _ (d.cd_Y hx)
  · exact cplx ((d.radial (d.Y_lt _)).R.comp _ (d.cd_Y hx))
  · exact ((d.radial (d.Y_lt x)).particle z).comp (x,z)
      (f := fun p => (d.Y p.1, p.2))
      (((d.cd_Y hx).comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd)

/-- Identify a profile with the model reconstruction on the primary. -/
structure Link (P : Profile m) (b : BandData m) (u : ℝ → State m) : Prop where
  state : ∀ x ∈ Ioo 0 4, P.state (d.Y x) = u x
  gas : ∀ x ∈ Ioo 0 4, ∀ z, 0 < z → P.gas (d.Y x) z = d.model.gas u b x z

variable {P : Profile m} {F : Force m} {u : ℝ → State m} {b : BandData m}

theorem clip (hx : 0 < x) (hz : 0 < z) (he : fuel x z < 2) :
    z ∈ Ioc (low x) 4 := by
  have e := (Radial.energy_eq_iff hz.ne').mp
    (show Radial.energy (-x) z = fuel x z from rfl)
  have l := mul_lt_mul_of_pos_right he hz
  constructor
  · rw [low, div_lt_iff₀ (by positivity)]
    nlinarith only [hx,hz,l,e, sq_nonneg z]
  · nlinarith only [hx,l,e,sq_nonneg (z-4)]

theorem load_eq (l : d.Link P b u) (hx : x ∈ Ioo 0 4) :
    stress d.g (d.Y x) (P.state (d.Y x)).1 (P.gas (d.Y x)) = d.model.load u b x := by
  have hi : (∫ z in Ioi (0:ℝ), d.model.kernel u b x z) =
      ∫ z in Ioc (low x) 4, d.model.kernel u b x z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hz => (low_pos hx.1).trans hz.1) ?_
    rintro z ⟨hz,hn⟩
    rw [kernel,d.sound.dot x hx.1 z hz (fun he => hn (clip hx.1 hz
      (he.2.trans (by norm_num))))]
    simp [stressInt_zero]
  rw [stress, load, intervalIntegral.integral_of_le (low_le hx.1), ← hi,
    pow_two, ← Complex.coe_smul, Complex.ofReal_mul]
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro z hz
  dsimp only
  rw [kernel, d.q hx.1, l.state x hx, l.gas x hx z hz,
    ← Complex.coe_smul, Complex.ofReal_inv]
  rfl

theorem evo_iff (l : d.Link P b u) (hx : x ∈ Ioo 0 4)
    (hd : DifferentiableAt ℝ P.state (d.Y x)) :
    Evolution d.g d.lam F P (d.Y x) ↔
      HasDerivAt u (d.model.push u b x + d.model.speed x 0 (F.state (d.Y x))) x ∧
      ∀ z, 0 < z → vlasov d.g d.lam P (d.Y x) z = F.gas (d.Y x) z := by
  have du : HasDerivAt u ((d.model.par x).k⁻¹ • deriv P.state (d.Y x)) x := by
    change HasDerivAt u ((d.g.k (d.Y x) : ℂ)⁻¹ • _) x
    rw [← Complex.ofReal_inv, Complex.coe_smul]
    exact (hd.hasDerivAt.scomp x (d.der_Y hx.1)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy => (l.state _ hy).symm)
  have iff (v) : HasDerivAt u v x ↔
      (d.model.par x).k⁻¹ • deriv P.state (d.Y x) = v :=
    ⟨du.unique, fun he => he ▸ du⟩
  have sx : d.model.load u b x + F.state (d.Y x) = total d.g F P (d.Y x) := by
    rw [total, d.load_eq l hx]
  have qx : (x:ℂ) = -(d.g.q (d.Y x) : ℂ) := by rw [d.q hx.1, Complex.ofReal_neg, neg_neg]
  rw [iff, push, ← speed_add, sx, ← l.state x hx, speed]
  rw [smul_right_inj (inv_ne_zero (d.sound.k _ hx.1)), Prod.ext_iff]
  rw [Prod.ext_iff (x := (deriv P.state (d.Y x)).2)]
  dsimp only
  rw [eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr hx.1.ne'), qx]
  exact ⟨fun h => ⟨⟨h.du,h.dw,h.dd⟩,h.gas⟩, fun ⟨⟨u,w,d⟩,g⟩ => ⟨u,w,d,g⟩⟩

def along (P : Profile m) (e z : ℝ) : Gas m :=
  d.model.back e z (P.gas (d.Y (ride e z)) z)

theorem transport_iff {e} (l : Legs e z)
    (hd : DifferentiableAt ℝ (uncurry P.gas) (d.Y (ride e z),z))
    (hs : P.state (d.Y (ride e z)) = u (ride e z)) :
    HasDerivAt (d.along P e) (d.model.drip u e z) z ↔
      vlasov d.g d.lam P (d.Y (ride e z)) z = 0 := by
  have dr : HasDerivAt (ride e) (e-z) z := by
    refine (((hasDerivAt_id' z).const_mul e).sub
      (((hasDerivAt_id' z).pow 2).div_const 2)).congr_deriv ?_
    ring
  let x := ride e z
  let y := d.Y x
  let T := (-d.g.k y * z)⁻¹
  let w := (z^2 / 2 + d.g.q y, -d.g.k y * z)
  have dt := ((d.der_Y l.span).comp z dr).prodMk (hasDerivAt_id' z)
  have v : ((d.g.k y)⁻¹ * (e-z),1) = T • w := by
    have q : d.g.q y = -(e*z-z^2/2) := d.q l.span
    have hk : d.g.k y ≠ 0 := d.k_ne _
    have hz := l.pos.ne'
    simp only [T,w,Prod.smul_mk, smul_eq_mul, q]
    congr 1 <;> field_simp
    ring
  have time : d.model.time (ride e z) z = (T : ℂ) := by
    simp only [T, Model.time, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_neg]
    rfl
  have nt : (T : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (d.k_ne _)) l.pos.ne'))
  have df : HasDerivAt (fun t => P.gas (d.Y (ride e t)) t)
      ((T : ℂ) • fderiv ℝ (uncurry P.gas) (d.Y (ride e z),z) w) z := by
    rw [Complex.coe_smul, ← map_smul, ← v]
    exact hd.hasFDerivAt.comp_hasDerivAt z (f := fun t => (d.Y (ride e t), t)) dt
  unfold along
  rw [(d.fit 0).back_der l df, pitch, emit]
  dsimp only
  rw [mul_smul, mul_smul, time, ← smul_add, ← smul_add, smul_right_inj nt,
    neg_smul, Complex.coe_smul, ← sub_eq_add_neg,
    vlasov, sub_eq_zero, hs, ← d.q l.span]
  rfl

theorem snapshot (l : d.Link P b u)
    {s : State m} (a : Edge) (t : a.span.Trek d.model s b 0 u) :
    snap d.p d.i P a.r = a.box d.model (s,b) := by
  have ha : a.r ∈ Ioo 0 4 := ⟨a.mem.1, a.mem.2.trans (by norm_num)⟩
  have eq : d.p.yOf d.i a.r = d.Y a.r := by rw [Y, reset_eq a.mem.1]
  have packet (w : Wing) :
      Packet.mk (fun e => P.gas (d.Y a.r) (a.z w e)) =
        a.panel w d.model (a.data d.model (s,b)) := by
    rw [← a.packet w (d.fit 0) t]
    exact Packet.mk_congr (fun e he => l.gas _ ha _ (a.chart w (wide he)).pos)
  rw [snap, eq]
  rw [l.state _ ha, a.state (d.fit 0) t, d.q a.mem.1]
  exact Prod.ext rfl (Prod.ext (packet .tr) (packet .ta))

theorem zero_at (l : d.Link P 0 u) (hx : x ∈ Ioo 0 4)
    (hu : EqOn u 0 (uIcc 4 x)) :
    P.IsAt (d.Y x) 0 where
  state := (l.state _ hx).trans (hu right_mem_uIcc)
  gas z hz := by
    rw [l.gas _ hx _ hz, d.sound.gas_causal _ hx.1 hu hz, gas_zero]
    rfl

theorem turn_mem {e} (he : e ∈ Run.K) :
    Legs e e ∧ ride e e ∈ Ioo 0 4 := by
  have l := turn_legs ((by norm_num : (0:ℝ) < 1.6).trans_le he.1)
  exact ⟨l,l.span,l.bound (he.2.trans_lt (by norm_num))⟩

theorem vanish (l : d.Link P b u) {s : State m} (hs : P.Starts s)
    (hz : ∀ y ∈ Ioo (-4) d.c, P.IsAt y 0) :
    s = 0 ∧ b = 0 := by
  constructor
  · exact tendsto_nhds_unique hs (tendsto_const_nhds.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT d.c_left) fun _ hy => (hz _ hy).state.symm))
  · refine Packet.ext_band (fun e he => ?_)
    obtain ⟨le,hx⟩ := turn_mem he
    rw [← gas_turn d.model u b le.pos, ← l.gas _ hx _ le.pos,
      (hz _ (d.Y_mem hx)).gas _ le.pos, Packet.zero_apply]
    rfl

/-! ## From trips to profiles -/

def send (u : ℝ → State m) (b : BandData m) : Profile m :=
  (fun y => u (d.X y), fun y => d.model.gas u b (d.X y))

theorem link_send (u : ℝ → State m) (b : BandData m) :
    d.Link (d.send u b) b u where
  state _ hx := congrArg _ (d.XY hx.1)
  gas _ hx z _ := congrArg (fun t => d.model.gas u b t z) (d.XY hx.1)

theorem send_starts (hu : Across 0 u) (b : BandData m) :
    (d.send u b).Starts (u 4) := by
  have tx : Tendsto d.X (𝓝[>] (-4)) (𝓝 4) := by
    simpa only [ContinuousWithinAt,d.X_four] using
      (d.cd_X (n := 1) d.c_left).continuousAt.continuousWithinAt (s := Ioi (-4))
  exact (hu 4 (by norm_num)).continuousAt.tendsto.comp tx

theorem send_reg (hu : Across n u) (hb : ContDiff ℝ n b) (hy : y < d.c) :
    (d.send u b).RegAt d.g n y where
  state := (hu _ (d.X_pos hy)).comp y (d.cd_X hy)
  gas z hz := ((d.fit n).gas_cd hu hb (d.X_pos hy) hz).comp (y,z)
    (f := fun p => (d.X p.1,p.2)) (((d.cd_X hy).comp (y,z) contDiffAt_fst).prodMk contDiffAt_snd)
  band z hz he := d.sound.off _ _ (d.X_pos hy) hz (by
    rw [← abs_of_pos (fuel_legs (d.X_pos hy) hz).epos, fuel, X, neg_neg]
    exact he)

theorem send_vlasov (hn : 1 ≤ n) (hu : Across n u) (hb : ContDiff ℝ n b)
    {e} (l : Legs e z) :
    vlasov d.g d.lam (d.send u b) (d.Y (ride e z)) z = 0 := by
  have hd := (d.send_reg hu hb (d.Y_lt (ride e z))).gas z l.pos
  apply (d.transport_iff (u := u) l
    (hd.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn))
    (congrArg _ (d.XY l.span))).mp
  refine (((d.fit n).gain_der hu l).const_add (b e)).congr_of_eventuallyEq ?_
  filter_upwards [l.eventually] with t ht
  change d.model.back _ _ (d.model.gas u b (d.X (d.Y (ride e t))) t) = _
  rw [d.XY ht.span, gas_ride _ _ _ ht]

theorem sends (hn : 1 ≤ n) (hb : ContDiff ℝ n b)
    {s : State m} {f : ℝ → State m}
    (t : Trip d.model s b f u) (hf : Across n f)
    (force : ∀ x ∈ Ioo 0 4, f x = d.model.speed x 0 (F.state (d.Y x)))
    (dry : ∀ y ∈ Ioo (-4) d.c, ∀ z, 0 < z → F.gas y z = 0)
    (hy : y ∈ Ioo (-4) d.c) :
    ReducedAt d.g d.lam n F (d.send u b) y := by
  have hu := t.reg (d.fit n) hb hf
  rw [← d.YX hy.2]
  have r := d.send_reg hu hb (d.Y_lt (d.X y))
  have hx := d.X_mem hy
  refine ⟨r, fun _ => (d.evo_iff (d.link_send _ _) hx (r.differentiableAt hn)).mpr ⟨?_,?_⟩⟩
  · rw [← force _ hx]
    exact t.eqn _ hx.1
  · intro z hz
    rw [dry _ (d.Y_mem hx) _ hz]
    simpa only [ride_fuel hz] using d.send_vlasov hn hu hb (fuel_legs hx.1 hz)

/-- Ricci forcing, extended by zero past the center end. -/
def ext (F : Force m) (x : ℝ) := if x < 4 then F.state (d.Y x) else 0

theorem cd_ext (reg : ∀ y ∈ Ioo (-4) d.c, F.RegAt d.g n y)
    (zero : ∀ᶠ y in 𝓝[>] (-4), F.IsAt y 0) : Across n (d.ext F) := by
  intro x hx
  rcases lt_trichotomy x 4 with h|h|h
  · exact ((reg _ (d.Y_mem ⟨hx,h⟩)).state.comp x (d.cd_Y hx)).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ ht => ite_eq_left ht)
  · subst x
    obtain ⟨lo,hlo,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (d.tendsto_Y.eventually zero)
    refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0) ?_
    filter_upwards [lt_mem_nhds hlo] with t ht
    rw [ext]
    split
    · exact (h ⟨ht, by assumption⟩).state
    · rfl
  · exact contDiffAt_const.congr_of_eventuallyEq (f := fun _ => 0)
      ((lt_mem_nhds h).mono fun _ ht => ite_eq_right ht.not_gt)

def extra (F : Force m) (x : ℝ) := d.model.speed x 0 (d.ext F x)

theorem zero_strip (l : d.Link P 0 u) {f : ℝ → State m}
    (hx : x ∈ Ioo 0 4) (t : (short hx.1).Trek d.model 0 0 f u)
    (hf : ∀ y ∈ (short hx.1).K, f y = 0) :
    P.IsAt (d.Y x) 0 :=
  d.zero_at l hx (fun _ hy => t.zero (d.fit 0) hf hy)

theorem send_zero (t : Trip d.model 0 0 (d.extra F) u)
    (hy : y ∈ Ioo (-4) d.c) (hz : ∀ j ∈ Ioc (-4) y, F.state j = 0) :
    (d.send u 0).IsAt y 0 := by
  have hx := d.X_mem hy
  rw [← d.YX hy.2]
  refine d.zero_strip (d.link_send u 0) hx (t.trek _) ?_
  intro x hx'
  change x ∈ uIcc 4 (d.X y) at hx'
  rw [uIcc_of_ge hx.2.le] at hx'
  unfold extra
  have eq : d.ext F x = 0 := by
    rw [ext]
    split
    · rename_i h
      have h₀ := hx.1.trans_le hx'.1
      exact hz _ ⟨(d.Y_mem ⟨h₀,h⟩).1,
        (d.Y_anti.antitoneOn hx.1 h₀ hx'.1).trans_eq (d.YX hy.2)⟩
    · rfl
  rw [eq, speed_zero]

theorem forced (hn : 1 ≤ n) (reg : ∀ y ∈ Ioo (-4) d.c, F.RegAt d.g n y)
    (zero : ∀ᶠ y in 𝓝[>] (-4), F.IsAt y 0)
    (dry : ∀ y ∈ Ioo (-4) d.c, ∀ z, 0 < z → F.gas y z = 0) :
    ∃ P, (∀ y ∈ Ioo (-4) d.c, ReducedAt d.g d.lam n F P y) ∧
      (∀ᶠ y in 𝓝[>] (-4), P.IsAt y 0) ∧
      ∀ y ∈ Ioo (-4) d.c, (∀ t ∈ Ioc (-4) y, F.state t = 0) → P.IsAt y 0 := by
  have c : Across n (d.extra F) := fun x hx =>
    ((d.fit n).speed hx nice_const ((d.cd_ext reg zero).nice x hx)).fixed (mem_univ 0)
  obtain ⟨u,t⟩ := exists_trip (d.fit 0) 0 0 (c.mono (Nat.zero_le _))
  refine ⟨d.send u 0, fun _ hy => d.sends hn ?_ t c ?_ dry hy, ?_, fun _ hy => d.send_zero t hy⟩
  · simp only [show ((0 : BandData m) : ℝ → Gas m) = fun _ => 0 from
      funext Packet.zero_apply]
    exact contDiff_const
  · intro x hx
    rw [extra, ext, ite_eq_left hx.2]
  · obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp zero
    filter_upwards [Ioo_mem_nhdsGT d.c_left, Ioo_mem_nhdsGT hr] with y hy hyr
    exact d.send_zero t hy (fun _ hj => (h ⟨hj.1,hj.2.trans_lt hyr.2⟩).state)

/-! ## Converse

Given a homogeneous solution, read the turn values. These and the
starting metric state reproduce the solution. In particular the
snapshots miss no classical profiles. -/

def returnGas (P : Profile m) : BandData m :=
  Packet.mk fun e => P.gas (d.Y (ride e e)) e

def returnState (P : Profile m) (s : State m) (x : ℝ) : State m :=
  if x < 4 then P.state (d.Y x) else s

section Return
variable {s : State m}
variable (red : ∀ y ∈ Ioo (-4) d.c, ReducedAt d.g d.lam 1 0 P y)
variable (hs : P.Starts s)
include red

theorem returnGas_eval {e} (he : e ∈ Run.K) :
    d.returnGas P e = P.gas (d.Y (ride e e)) e := by
  have v (e : ℝ) (he : e ∈ Run.K) (he' : e ∉ Ioo 1.6 1.9) :
      P.gas (d.Y (ride e e)) e = 0 := by
    obtain ⟨l,hx⟩ := turn_mem he
    refine (red _ (d.Y_mem hx)).reg.band e l.pos ?_
    rw [d.q hx.1, show Radial.energy (-(ride e e)) e = e from l.fuel_eq, abs_of_pos l.pos]
    exact he'
  apply Packet.mk_on (f := fun e => P.gas (d.Y (ride e e)) e) _
    (v _ (by constructor <;> norm_num) (by simp))
    (v _ (by constructor <;> norm_num) (by simp)) he
  intro t ht
  obtain ⟨l,hx⟩ := turn_mem ht
  exact (((red _ (d.Y_mem hx)).reg.gas t l.pos).comp t
    (f := fun t => (d.Y (ride t t), t))
    (((d.cd_Y hx.1).comp t (f := fun t => ride t t)
      (cd_ride contDiffAt_id contDiffAt_id)).prodMk
      contDiffAt_id)).continuousAt.continuousWithinAt

theorem return_evo (hx : x ∈ Ioo 0 4) :
    Evolution d.g d.lam 0 P (d.Y x) :=
  (red _ (d.Y_mem hx)).evo (d.hp.q_neg _ _ (d.Y_lt _)).ne

include hs

theorem return_cont : Across 0 (d.returnState P s) := by
  apply Across.of_cont
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rcases lt_trichotomy x 4 with h|h|h
  · exact (((red _ (d.Y_mem ⟨hx,h⟩)).reg.state).comp x
      (d.cd_Y hx)).continuousAt.congr
        ((gt_mem_nhds h).mono fun _ ht => (ite_eq_left ht).symm)
  · subst x
    rw [continuousAt_iff_continuous_left'_right', ContinuousWithinAt, ContinuousWithinAt,
      show d.returnState P s 4 = s from ite_eq_right (lt_irrefl _)]
    exact ⟨((show Tendsto P.state _ _ from hs).comp d.tendsto_Y).congr'
      (eventually_of_mem self_mem_nhdsWithin fun _ ht => (ite_eq_left ht).symm),
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
        fun _ ht => (ite_eq_right (mem_Ioi.mp ht).not_gt).symm)⟩
  · exact continuousAt_const.congr ((lt_mem_nhds h).mono fun _ ht => (ite_eq_right ht.not_gt).symm)

theorem return_along {e} (he : e ∈ Run.K) (l : Legs e z) :
    d.along P e z =
      d.returnGas P e + d.model.gain (d.returnState P s) e z := by
  refine Volterra.eqOn_of_deriv (convex_uIcc e z) left_mem_uIcc
    (f := d.model.drip (d.returnState P s) e)
    (y := d.along P e) (z := fun t => d.returnGas P e + d.model.gain (d.returnState P s) e t)
    ?_ ?_ ?_ right_mem_uIcc
  · intro t ht
    have lt := l.path ht
    have hx := lt.bound (he.2.trans_lt (by norm_num))
    apply HasDerivAt.hasDerivWithinAt
    apply (d.transport_iff lt
      (((red _ (d.Y_mem ⟨lt.span,hx⟩)).reg.gas _ lt.pos).differentiableAt (by simp))
      (show _ = d.returnState P s _ from (ite_eq_left hx).symm)).mpr
    simpa using (d.return_evo red ⟨lt.span,hx⟩).gas t lt.pos
  · exact fun t ht =>
      (((d.fit 0).gain_der (d.return_cont red hs) (l.path ht)).const_add _).hasDerivWithinAt
  · simp only [along, back_self, d.returnGas_eval red he, gain,
      intervalIntegral.integral_same, add_zero]

theorem return_link : d.Link P (d.returnGas P) (d.returnState P s) := by
  refine ⟨fun _ hx => (ite_eq_left hx.2).symm, fun x hx z hz => ?_⟩
  by_cases he : fuel x z ∈ Ioo 1.6 1.9
  · dsimp only [gas]
    rw [← d.return_along red hs (Ioo_subset_Icc_self he) (fuel_legs hx.1 hz),
      along, ride_fuel hz, lift_back]
  · rw [d.sound.off _ _ hx.1 hz he]
    exact (red _ (d.Y_mem hx)).reg.band z hz (by
      rw [d.q hx.1, abs_of_pos (fuel_legs hx.1 hz).epos]
      exact he)

theorem return_trek (hx : x ∈ Ioo 0 4) :
    (short hx.1).Trek d.model s (d.returnGas P) 0 (d.returnState P s) := by
  refine ⟨fun _ ht =>
    (d.return_cont red hs _ ((short hx.1).positive ht)).continuousAt.continuousWithinAt,
    ite_eq_right (lt_irrefl _), fun t ht => ?_⟩
  change t ∈ interior (uIcc 4 x) at ht
  rw [uIcc_of_ge hx.2.le, interior_Icc] at ht
  have ht' : t ∈ Ioo 0 4 := ⟨hx.1.trans ht.1, ht.2⟩
  have e := ((d.evo_iff (d.return_link red hs) ht'
    ((red _ (d.Y_mem ht')).reg.differentiableAt le_rfl)).mp
      (d.return_evo red ht')).1
  simpa only [Fields.state_zero, Pi.zero_apply, speed_zero] using e

end Return

/-! ## Snapshot API -/

def reader (r : ℝ) : Box m :=
  if hr : r ∈ Ioo 0 1 then Edge.box ⟨r,hr⟩ d.model else 0

theorem reader_eq {r : ℝ} (hr : r ∈ Ioo 0 1) :
    d.reader (m := m) r = Edge.box ⟨r,hr⟩ d.model := dite_eq_left hr

theorem carries : Carries d.p d.i d.lam (d.reader (m := m)) where
  captures P s hs red := by
    have l := d.return_link red hs
    refine ⟨d.returnGas P, fun r hr => ?_, ?_⟩
    · rw [d.reader_eq hr]
      exact d.snapshot l ⟨r,hr⟩ (d.return_trek red hs
        (x := r) ⟨hr.1, hr.2.trans (by norm_num)⟩)
    · rintro rfl hz y hy
      have t := d.return_trek red hs (d.X_mem hy)
      rw [hz] at l t
      rw [← d.YX hy.2]
      exact d.zero_strip l (d.X_mem hy) t (fun _ _ => rfl)
  realizes n hn s b hb := by
    obtain ⟨u,t⟩ := exists_trip (d.fit 0) s b (f := 0) (fun _ _ => contDiffAt_const)
    have hs : (d.send u b).Starts s := t.start ▸ d.send_starts t.base b
    have l := d.link_send u b
    refine ⟨_, hs, ?_, fun r hr => ?_, d.vanish l hs⟩
    · intro y hy
      apply d.sends hn hb t (fun _ _ => contDiffAt_const) _ (fun _ _ _ _ => rfl) hy
      exact fun _ _ => (speed_zero ..).symm
    · rw [d.reader_eq hr]
      exact d.snapshot l ⟨r,hr⟩ (t.trek _)
  regular r hr n s b := by
    rw [d.reader_eq hr]
    exact Edge.regular _ (d.fit _)
  fred r hr := by
    rw [d.reader_eq hr]
    exact Edge.fred _ (d.fit _)
  vacuum hv r hr := by
    rw [d.reader_eq hr]
    exact Edge.vacuum _ (d.fit _) (d.vacuum hv)

end Side

/-! ## Analytic arcs -/

open Pair.Arc

def replica (E : Ext) (w : ℂ × ℂ) : Model where
  lam := w.2
  par x := (↑(-reset x), E.k w.1 (reset x), E.l w.1 (reset x),
    E.dl w.1 (reset x), E.dk w.1 (reset x))
  radius x := E.R w.1 (reset x)
  dot x z := (E.f w.1 (reset x) z, E.fy w.1 (reset x) z, E.zfz w.1 (reset x) z)

variable {E : Ext} {A : Set ℂ} {ρ ε : ℝ}

theorem replica_eq {d : Side} {a : ℝ} (h : E.Realizes d.i d.p a) :
    replica E (a,d.lam) = d.model := by
  unfold replica Side.model
  congr 1
  · funext x
    have hx := reset_pos x
    rw [h.k _ hx, h.l _ hx, h.dk _ hx, h.dl _ hx, ← d.q_reset x]
    rfl
  · funext x
    exact h.R _ (reset_pos x)
  · funext x z
    have hx := reset_pos x
    rw [h.f _ hx, h.fy _ hx, h.zfz _ hx]
    rfl

theorem replica_sound (h : E.Good A ρ ε) {w : ℂ × ℂ} (hw : w.1 ∈ A) :
    Sound (replica E w) where
  k x _ := h.k_ne _ hw _ (reset_pos x)
  dot x hx z _ he := by
    obtain ⟨hf,hy,hz⟩ := h.support _ hw x hx z fun h' =>
      he ⟨lt_trans (by norm_num) h'.2.1, lt_trans h'.2.2 (by norm_num)⟩
    simp only [replica, reset_eq hx, hf, hy, hz]
    rfl

theorem nice_arc {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ha : IsOpen A) {f : ℂ → X → ℂ} {x : X} {s : Set X} (hs : s ∈ 𝓝 x)
    (hc : ∀ y ∈ s, ∀ a ∈ A, ContinuousAt (uncurry f) (a,y))
    (hd : ∀ a ∈ A, DifferentiableAt ℂ (fun t => f t x) a) :
    Nice (A ×ˢ (univ : Set ℂ)) 0 x (fun w => f w.1) := by
  apply nice_zero (ha.prod isOpen_univ) hs
  · rintro ⟨w,y⟩ ⟨⟨hw,_⟩,hy⟩
    exact ((hc _ hy _ hw).comp (f := fun v : (ℂ × ℂ) × X => (v.1.1,v.2))
      (continuousAt_fst.fst.prodMk continuousAt_snd)).continuousWithinAt
  · exact fun w hw => ((hd _ hw.1).comp w differentiableAt_fst).differentiableWithinAt

theorem replica_ready (ha : IsOpen A) (h : E.Good A ρ ε) :
    Ready (A ×ˢ univ) 0 (replica E) := by
  have N {f} (hf : Hol A f) {x} (hx : 0 < x) :
      Nice (A ×ˢ (univ : Set ℂ)) 0 x (fun w t => f w.1 (reset t)) :=
    (nice_arc ha (Ioi_mem_nhds (reset_pos x)) hf.cont (hf.diff _ (reset_pos x))).comp x
      (cd_reset hx)
  have Z {f} (hf : HolZ A f) {x} (hx : 0 < x) (z : ℝ) :
      Nice (A ×ˢ (univ : Set ℂ)) 0 (x,z)
        (fun w t => f w.1 (reset t.1) t.2) := by
    have d := nice_arc (f := fun a => uncurry (f a)) (x := (reset x,z)) ha
      (prod_mem_nhds (Ioi_mem_nhds (reset_pos x)) univ_mem)
      (fun y hy => hf.cont _ hy.1 _) (hf.diff _ (reset_pos x) _)
    have e := d.comp (x,z) (((cd_reset hx).comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd)
    exact e
  refine ⟨ha.prod isOpen_univ, fun _ hw => replica_sound h hw.1,
    ⟨fun _ _ => contDiffAt_fst.snd, fun _ _ => differentiableAt_snd⟩,
    fun _ hx => ?_, fun _ hx => N h.R hx, fun _ hx z _ => ?_⟩
  · exact (nice_space (cplx (cd_reset hx).neg)).prodMk
      ((N h.k hx).prodMk ((N h.l hx).prodMk ((N h.dl hx).prodMk (N h.dk hx))))
  · exact (Z h.f hx z).prodMk ((Z h.fy hx z).prodMk (Z h.zfz hx z))

public theorem makeTurn : API where
  kernel m := by
    classical
    let L : Bundle m := fun p i z =>
      if hp : p.Valid then Side.reader ⟨p,i,z,hp⟩ else 0
    refine ⟨L, fun p hp i z => ?_, fun r hr E A _ _ ha h => ?_⟩
    · simp only [L, dite_eq_left hp]
      exact Side.carries ⟨p,i,z,hp⟩
    · let b : Edge := ⟨r,hr⟩
      refine ⟨_, b.diff_box (replica_ready ha h), fun a _ p hp i he lam => ?_⟩
      simp only [L, dite_eq_left hp, Side.reader_eq _ hr]
      exact congrArg (b.box (m := m)) (replica_eq (d := ⟨p,i,lam,hp⟩) he)
  forced {p} hp i lam {_ _} hn _ := Side.forced ⟨p,i,lam,hp⟩ hn

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Spec.Turn.makeTurn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn
