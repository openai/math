module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Orbit

/-!
Profile fields for the gliders.
The width, just like the glider, has a pivot in the unperturbed model;
and it continues to a periodic solution by a reversible half-shot.
We use the vacuum expression for the oscillator coefficient here,
but do *not* assume vacuum or claim that it agrees with the
`k` computed from the `C` of the center equation.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Cruise

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Function Sailor
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "Z" => V 2
local notation "M" => Mat 4 4

open SmoothBranching.Extensions

variable (c : Cruise)
local notation "π" => Real.pi
local notation "h₀" => c.home
local notation "a₀" => c.port c.home

/-! ## Definitions -/

section

variable (a : Current)

local notation "ε" => c.h.ε

def covec (s) := conormal ε a.g (c.z a s) (c.spike a s)
def normal (s) := liftVel a.g (c.z a s) (c.covec a s)
def cert (s) := norm2 a.g (c.z a s) (perp ε (c.spike a s))

def Y := screen ε (c.ℓ a) (c.mark a)
def rad (s) := area2 a.g (c.z a s) (c.Y a)
def A (s) := √(c.rad a s)
def B (s) := bend a.g (c.z a s) (c.Y a) (c.normal a s) (c.vel a s)

def pitchD (s) := deriv (fun p => c.keel (setPitch a p) s) a.p
def ξ (s) := -(c.covec a s ⬝ᵥ c.pitchD a s)

def C (s) :=
  c.B a s ^ 2 / c.A a s ^ 2 +
    (deriv (deriv (c.ξ a)) s - c.B a s / c.A a s ^ 2) / c.ξ a s

def osc (s) :=
  deriv (deriv (c.A a)) s / c.A a s + c.B a s ^ 2 / (2 * c.A a s ^ 2)

end

/-! ## Model reduction -/

def plane (x : Helm) := c.h.f.model c.h.V x.1.1 (c.energy x.2)

namespace Echo

variable {c} {x : Helm} (h : c.Echo x)
local notation "o" => c.depth x
local notation "a" => c.port x
local notation "g₀" => pp ∘ c.potential x

include h

lemma peak (s) : c.spike a s = Kvel g₀ (c.energy x.2) (c.wake x s) := by rw [spike, h.run]; rfl

lemma cert_pos (s) : 0 < c.cert a s := by
  rw [cert, h.peak, h.place]
  change 0 < norm2 g₀ (c.wake x s).1 _
  rw [norm2_pp_perp c.sign]
  exact dot_pos (h.solves.w_ne s)

lemma covec_eq (s) : c.covec a s = raft (0, c.h.ε • (o).normal s) := by
  rw [covec, h.peak, h.place]
  exact conormal_pp c.sign s

lemma normal_eq (s) : c.normal a s = raft (0, c.h.ε • (o).normal s) := by
  rw [normal, h.covec_eq]; exact lift_pp_mer ..

lemma rad_eq (s) : c.rad a s = (o).A s ^ 2 := by
  rw [rad, h.place, Y, h.length_eq]
  exact area2_pp c.sign h.solves h.vd s

lemma rad_pos (s) : 0 < c.rad a s :=
  (h.rad_eq s).symm ▸ pow_pos (A_pp_pos h.solves s) 2

lemma A_pos (s) : 0 < c.A a s := Real.sqrt_pos.mpr (h.rad_pos s)

lemma A_eq : c.A a = (o).A := by
  funext s; rw [A, h.rad_eq, Real.sqrt_sq (A_pp_pos h.solves s).le]

lemma B_eq : c.B a = (o).B (c.potential x) := by
  funext s
  rw [B, Y, normal, covec, vel, h.peak, h.length_eq, h.place]
  exact bend_pp c.sign h.solves (h.vd s)

lemma osc_eq : c.osc a = (o).k (c.potential x) := by
  funext s
  rw [osc, h.A_eq, h.B_eq, Test.Orbit.k, Test.Orbit.C, div_mul_eq_div_div_swap]
  ring

end Echo

/-! ## Regularity -/

lemma certEye (s) : c.Splash 1 c.cert s :=
  (c.course s).normSq ((c.spikeEye s).perpAt _)

lemma covecEye (s) : c.Splash 1 c.covec s :=
  (c.course s).covector _ (c.spikeEye s) (c.echo0.cert_pos s)

lemma normalEye (s) : c.Splash 1 c.normal s :=
  (c.course s).vel (c.covecEye s)

lemma YEye : c.Gauge 1 c.Y :=
  c.lengthEye.screenAt c.energyEye c.center_length.ne' _

lemma radEye (s) : c.Splash 1 c.rad s :=
  (c.course s).area (c.YEye.splash s)

lemma AEye (s) : c.Splash 1 c.A s :=
  (c.radEye s).sqrt (c.echo0.rad_pos s).ne'

lemma BEye (s) : c.Splash 1 c.B s :=
  (c.course s).bendAt (c.YEye.splash s) (c.normalEye s) (c.velEye s)

lemma room {j} (hj : j ≤ 98) : j < c.eye.n := by simp only [eye]; omega

lemma oscEye (s) : c.Splash 3 c.osc s := by
  have ha := c.AEye s
  have hp := c.echo0.A_pos s
  have h₂ := (ha.dt (c.room (by decide))).dt (c.room (by decide))
  have hb := ((c.BEye s).pow 2).div ((Gaze.const 2).mul (ha.pow 2)) (mul_pos
    (by norm_num) (pow_pos hp _)).ne'
  exact (h₂.div (ha.lift (by decide)) hp.ne').add (hb.lift (by decide))

lemma pitchEye (s) : c.Splash 2 c.pitchD s := by
  have i := Gaze.id (s := c.eye) (d := 1) (x := ((h₀, s), h₀.2))
  have h := ((c.keelEye s).atop ((i.fst.fst.fst.prod i.snd).prod i.fst.snd) rfl).dt
    (c.room (by decide))
  have j := Gaze.id (s := c.eye) (d := 2) (x := (h₀, s))
  have hd := h.atop (j.prod j.fst.snd) rfl
  unfold Splash pitchD
  exact hd

lemma xiEye (s) : c.Splash 2 c.ξ s :=
  (((c.covecEye s).lift (show 1 ≤ 2 by decide)).dot (c.pitchEye s)).neg

/-! ## Pitch derivative and reversal -/

structure Rock (a : Current) : Prop extends c.Slides a where
  pitch (s) : HasDerivAt (fun p => c.keel (setPitch a p) s) (c.pitchD a s) a.p
  tilts : ∀ᶠ p in 𝓝 a.p, c.Slides (setPitch a p)

lemma rocks : c.Near c.Rock := by
  have ht := c.slides.thick
  have hd : c.Near (fun a => ∀ s, DifferentiableAt ℝ (fun p => c.keel (setPitch a p) s) a.p) := by
    apply allTimes
    · exact ht.mono fun _ h s => propext
        (EventuallyEq.differentiableAt_iff (h.mono fun _ h => h.per_keel s))
    · intro s
      filter_upwards [(c.keelEye s).ev_one] with y hy
      exact hy.differentiableAt_one.comp (f := fun p => ((y.2.1.1, p), y.2.2)) _
        (((differentiableAt_const _).prodMk differentiableAt_id).prodMk (differentiableAt_const _))
  filter_upwards [c.slides, hd, ht] with y h hd ht
  exact ⟨h, fun s => (hd s).hasDerivAt, ht⟩

lemma per_deriv {f : ℝ → ℝ} {t} (h : Periodic f t) : Periodic (deriv f) t := by
  intro s
  rw [← deriv_comp_add_const, show (fun x => f (x+t)) = f from funext h]

lemma odd_deriv {f : ℝ → ℝ} (h : Function.Even f) (s : ℝ) : deriv f (-s) = -deriv f s := by
  rw [← neg_eq_iff_eq_neg, ← deriv_comp_neg, show (fun x => f (-x)) = f from funext h]

lemma even_dd {f : ℝ → ℝ} (h : Function.Even f) :
    Function.Even (deriv (deriv f)) := by
  intro s
  rw [← neg_inj, ← deriv_comp_neg, show (fun x => deriv f (-x)) = -deriv f from
    funext (odd_deriv h), deriv.neg]

namespace Rock

variable {c} {a : Current} (h : c.Rock a)
include h

lemma per_cert : Periodic (c.cert a) (2*π) := by
  intro s; rw [cert, h.per_z s, h.per_spike s]; rfl

lemma per_covec : Periodic (c.covec a) (2*π) := by
  intro s; rw [covec, h.per_z s, h.per_spike s]; rfl

lemma rev_covec (s) : c.covec a (-s) = Jrev (c.covec a s) := by
  rw [covec, h.rev_z, h.rev_spike]
  exact conormal_flip _ _ _ _ h.even

lemma per_normal : Periodic (c.normal a) (2*π) := by
  intro s; rw [normal, h.per_z s, h.per_covec s]; rfl

lemma rev_normal (s) : c.normal a (-s) = Jrev (c.normal a s) := by
  rw [normal, h.rev_z, h.rev_covec, lift_flip h.even]; rfl

lemma per_rad : Periodic (c.rad a) (2*π) := by intro s; rw [rad, h.per_z s]; rfl
lemma per_A : Periodic (c.A a) (2*π) := h.per_rad.comp _
lemma even_A : Function.Even (c.A a) := by
  intro s; rw [A, rad, h.rev_z, Y, area2_flip _ _ h.even (screen_flip ..)]; rfl

lemma per_B : Periodic (c.B a) (2*π) := by
  intro s; rw [B, h.per_z s, h.per_normal s, h.per_vel s]; rfl

lemma even_B : Function.Even (c.B a) := by
  intro s
  rw [B, h.rev_z, h.rev_normal, h.rev_vel]
  exact bend_flip _ _ h.even (screen_flip ..) _ _

lemma per_xi : Periodic (c.ξ a) (2*π) := by
  intro s
  have hp : c.pitchD a (s+2*π) = c.pitchD a s :=
    EventuallyEq.deriv_eq (h.tilts.mono fun _ hp => hp.per_keel s)
  rw [ξ, h.per_covec s, hp]; rfl

lemma even_xi : Function.Even (c.ξ a) := by
  intro s
  have hp := (h.pitch (-s)).unique
    ((Jrev.hasFDerivAt.comp_hasDerivAt _ (h.pitch s)).congr_of_eventuallyEq
      (h.tilts.mono fun _ hp => hp.rev_keel s))
  rw [ξ, h.rev_covec, hp, dot_Jrev]; rfl

lemma per_C : Periodic (c.C a) (2*π) := by
  intro s
  rw [C, h.per_A s, h.per_B s, h.per_xi s, per_deriv (per_deriv h.per_xi) s]
  rfl

lemma even_C : Function.Even (c.C a) := by
  intro s; rw [C, h.even_A s, h.even_B s, h.even_xi s, even_dd h.even_xi s]; rfl

lemma per_osc : Periodic (c.osc a) (2*π) := by
  intro s; rw [osc, h.per_A s, h.per_B s, per_deriv (per_deriv h.per_A) s]; rfl

lemma even_osc : Function.Even (c.osc a) := by
  intro s; rw [osc, h.even_A s, h.even_B s, even_dd h.even_A s]; rfl

end Rock

/-! ## Recovering the ξ field -/

lemma energize (p) : c.energy (c.energy p) = p := by
  rw [energy, energy, ← mul_assoc, ← sq, neg_sq, c.sign, one_mul]

lemma recall_xi : ∀ᶠ x in 𝓝 h₀, c.ξ (c.port x) = (c.plane x).ξ := by
  filter_upwards [c.echo.eventually_nhds, c.rocks.base] with x he hr
  funext s
  let e := c.energy x.2
  have hp : c.energy e = x.2 := c.energize x.2
  have hd : HasDerivAt c.energy (-c.h.ε) e := by
    have h := (hasDerivAt_id' e).const_mul (-c.h.ε)
    rw [mul_one] at h
    exact h
  have ht := hd.continuousAt.tendsto
  rw [hp] at ht
  have hz : c.h.f.dz x.1.1 e s = -c.h.ε • stern (c.pitchD (c.port x) s) := by
    have ya : HasDerivAt (fun p => c.z (c.port (x.1, p)) s)
        (stern (c.pitchD (c.port x) s)) (c.energy e) := by
      rw [hp]
      simp_rw [← keel_z]
      exact stern.hasFDerivAt.comp_hasDerivAt _ (hr.pitch s)
    refine ((ya.scomp _ hd).congr_of_eventuallyEq ?_).deriv
    filter_upwards [(tendsto_const_nhds.prodMk_nhds ht).eventually he] with u hu
    rw [comp_apply, hu.place, depth]
    simp only [energize]
  change c.ξ _ _ = c.h.f.dz x.1.1 e s ⬝ᵥ (c.depth x).normal s
  rw [ξ, he.self_of_nhds.covec_eq, hz, dot_raft, zero_dotProduct, zero_add, smul_dotProduct,
    smul_dotProduct, neg_smul, dotProduct_comm]

lemma xi_center (s) : 0 < c.ξ a₀ s := by
  rw [c.recall_xi.self_of_nhds, plane, c.energy_home]
  exact c.hh.runs.jcond.ξ_pos s

lemma CEye (s) : c.Splash 4 c.C s := by
  have hb := (c.BEye s).lift (show 1 ≤ 4 by decide)
  have ha := ((c.AEye s).lift (show 1 ≤ 4 by decide)).pow 2
  have nz := pow_ne_zero 2 (c.echo0.A_pos s).ne'
  have hx := c.xiEye s
  have h₂ := (hx.dt (c.room (by decide))).dt (c.room (by decide))
  exact ((hb.pow 2).div ha nz).add ((h₂.sub (hb.div ha nz)).div
    (hx.lift (by decide)) (c.xi_center s).ne')

/-! ## Continuing the width -/

abbrev Pair := ℝ × ℝ

def restore (o x : ℝ) := 1 / x ^ 3 - o * x

def spring (a : Current) (y : ℝ × Pair) : Pair :=
  (y.2.2, restore (c.osc a y.1) y.2.1)

def wave (a : Current) (b : ℝ) : ℝ → Pair :=
  (odeC (c.spring a)).flow 0 (b, 0)

def lifetime (a : Current) (b : ℝ) := (odeC (c.spring a)).Lives 0 (b, 0)

lemma wave_zero (a : Current) (b : ℝ) : c.wave a b 0 = (b, 0) := Evolution.flow_self ..

def slope (a : Current) (b : ℝ) := (c.wave a b π).2

def ripple (x : Helm) (s : ℝ) := ((c.depth x).ρ s, deriv (c.depth x).ρ s)

def height (x : Helm) := (c.depth x).ρ 0

structure Sound (x : Helm) : Prop extends c.Echo x where
  cd : ContDiff ℝ 1 (c.osc (c.port x))

lemma sound : ∀ᶠ x in 𝓝 h₀, c.Sound x := by
  filter_upwards [c.echo, (timeCd c.oscEye (c.rocks.mono fun _ h => h.per_osc)
    (c.eye.one _)).base] with x h hc
  exact ⟨h, hc⟩

lemma sound0 : c.Sound h₀ := c.sound.self_of_nhds

namespace Sound

variable {c} {x : Helm} (h : c.Sound x)

include h

lemma widthCd (s) : ContDiffAt ℝ 2 (c.depth x).ρ s :=
  ((h.rho s).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).comp s
    (f := fun s => (x, s)) (contDiffAt_const.prodMk contDiffAt_id)

lemma sol : (odeC (c.spring (c.port x))).Sol (c.ripple x) univ := by
  intro s _
  constructor
  · show ContDiffAt ℝ 1 (c.spring (c.port x)) (s, c.ripple x s)
    unfold spring restore
    exact contDiffAt_id.snd.snd.prodMk ((contDiffAt_const.div
      (contDiffAt_id.snd.fst.pow 3) (by exact pow_ne_zero _ (h.solves.ρ_pos s).ne')).sub
      ((h.cd.comp_contDiffAt _ contDiffAt_id.fst).mul contDiffAt_id.snd.fst))
  · rw [spring, restore, h.osc_eq]
    have hc := h.widthCd s
    have hd : ContDiffAt ℝ 1 (deriv (c.depth x).ρ) s :=
      (hc.fderiv_right (by decide)).clm_apply contDiffAt_const
    dsimp only [ripple]
    rw [← h.solves.width s, add_sub_cancel_right]
    exact ((hc.differentiableAt (by decide)).hasDerivAt.prodMk
      hd.differentiableAt_one.hasDerivAt).hasDerivWithinAt

lemma start : c.ripple x 0 = (c.height x, 0) := by
  have e := odd_deriv h.solves.ρ_even 0
  rw [neg_zero] at e
  exact Prod.ext rfl (neg_eq_self.mp e.symm)

lemma survives (s) : c.lifetime (c.port x) (c.height x) s := by
  rw [lifetime, ← h.start]
  exact (odeC_good _).lives_of_sol isPreconnected_univ h.sol trivial trivial

lemma wave_eq (s) : c.wave (c.port x) (c.height x) s = c.ripple x s := by
  rw [wave, ← h.start]
  exact (odeC_good _).eq_of_sol isPreconnected_univ h.sol trivial trivial

lemma zero : c.slope (c.port x) (c.height x) = 0 := by
  rw [slope, h.wave_eq]
  apply neg_eq_self.mp
  show -deriv (c.depth x).ρ π = deriv (c.depth x).ρ π
  rw [← odd_deriv h.solves.ρ_even,
    ← per_deriv h.solves.ρ_periodic (-π), show -π+2*π=π by ring]

end Sound

local notation "b₀" => c.height h₀

open Gaze (locale transfer)

lemma waveEye (s : ℝ) :
    Gaze c.eye 3
      (fun μ (y : (Helm × ℝ) × ℝ) => c.wave (cabin μ y.1.1) y.1.2 y.2) ((h₀, b₀), s) ∧
    ∀ᶠ z in locale c.eye ((h₀, b₀), s), c.lifetime (cabin z.1 z.2.1.1) z.2.1.2 z.2.2 := by
  apply Gaze.flow (s := c.eye) (d := 3) (x := ((h₀, b₀), s))
    (v := fun μ y => c.spring (cabin μ y.1.1))
    (Gaze.id.fst.snd.prod (.const 0)) Gaze.id.snd (c.sound0.survives s)
  intro t _
  let w := c.wave a₀ b₀ t
  have hp : w.1 ≠ 0 := by
    unfold w; rw [c.sound0.wave_eq]; exact (c.sound0.solves.ρ_pos t).ne'
  have i := Gaze.id (s := c.eye) (d := 3) (x := (((h₀, b₀), s), t, w))
  have hx := i.snd.snd.fst
  have ho := (c.oscEye t).atop (i.fst.fst.fst.prod i.snd.fst) rfl
  exact i.snd.snd.snd.prod (((Gaze.const 1).div (hx.pow 3) (pow_ne_zero _ hp)).sub (ho.mul hx))

lemma slopeEye : Gaze c.eye 3
    (fun μ (y : Helm × ℝ) => c.slope (cabin μ y.1) y.2) (h₀, b₀) :=
  ((c.waveEye π).1.atop ((Gaze.id (x := (h₀, b₀))).prod (.const π)) rfl).snd

lemma restore_deriv {x : ℝ → ℝ} {s y : ℝ} (h : HasDerivAt x y s) (hne : x s ≠ 0) (o : ℝ) :
    HasDerivAt (fun t => restore o (x t)) (-(o + 3 / x s ^ 4) * y) s := by
  convert (((hasDerivAt_const s (1:ℝ)).div (h.pow 3) (pow_ne_zero _ hne)).sub
    (h.const_mul o)) using 1 <;> try rfl
  norm_num
  field_simp
  ring

private lemma slope_inv : (fderiv ℝ (c.slope a₀) b₀).IsInvertible := by
  apply test_inverse (c.slopeEye.diff.comp (f := fun b => (h₀, b)) b₀
    ((differentiableAt_const _).prodMk differentiableAt_id))
  intro β q hb hq hz
  have hc (s) : ContDiffAt ℝ 2 (uncurry (c.wave a₀)) (b₀, s) :=
    ((c.waveEye s).1.cd.of_le (c.two _ (by decide))).comp
      (f := fun y : ℝ × ℝ => ((h₀, y.1), y.2)) (b₀, s)
      ((contDiffAt_const.prodMk contDiffAt_id.fst).prodMk contDiffAt_id.snd)
  let w := variation (uncurry (c.wave a₀)) b₀ q
  have d (s) : HasDerivAt (fun t => c.wave a₀ (β t) s) (w s) 0 :=
    variation_eq (hc s) hb hq
  let k := (c.depth h₀).k (c.potential h₀)
  have ode (s) : HasDerivAt w
      ((w s).2, -(k s + 3 / (c.depth h₀).ρ s ^ 4) * (w s).1) s := by
    have hl : ∀ᶠ t in 𝓝 0, c.lifetime a₀ (β t) s :=
      ((tendsto_const_nhds.prodMk_nhds
        (show Tendsto β (𝓝 0) (𝓝 b₀) from hb ▸ hq.continuousAt)).prodMk_nhds
        tendsto_const_nhds).eventually (transfer (c.waveEye s).2)
    apply variation_deriv (hc s) hb hq (v := fun t => c.spring a₀ (s, c.wave a₀ (β t) s))
      (hl.mono fun _ h => (odeC_good _).hasDerivAt h)
    have hp : (c.wave a₀ (β 0) s).1 ≠ 0 := by
      rw [hb, c.sound0.wave_eq]; exact (c.sound0.solves.ρ_pos s).ne'
    unfold k
    rw [← c.sound0.osc_eq]
    have h := (dsecond (d s)).prodMk (restore_deriv (dfirst (d s)) hp (c.osc a₀ s))
    rw [hb, c.sound0.wave_eq] at h
    exact h
  have h0 : w 0 = (q, 0) := by
    have h := d 0
    simp only [wave_zero] at h
    exact h.unique (hq.prodMk (hasDerivAt_const _ 0))
  have h := c.pivot.width (fun s => (w s).1) (fun s => (w s).2)
    (.of_forall fun s => ⟨dfirst (ode s), dsecond (ode s)⟩)
    (congrArg Prod.snd h0) ((dsecond (d π)).unique hz)
  exact (congrArg Prod.fst h0).symm.trans h

def swell (a : Current) := aim b₀ (c.slope a)

lemma swellHit : Hit c.eye 3
    (fun μ (y : Helm × ℝ) => c.slope (cabin μ y.1) y.2)
    (fun μ x => c.swell (cabin μ x)) h₀ b₀ :=
  c.slopeEye.shoot c.sound0.zero c.slope_inv

def ρ (a : Current) (s) := (c.wave a (c.swell a) s).1

lemma rhoEye (s) : c.Splash 3 c.ρ s := by
  have i := Gaze.id (s := c.eye) (d := 3) (x := (h₀, s))
  exact ((c.waveEye s).1.atop
    ((i.fst.prod (i.fst.thenGo c.swellHit.gaze)).prod i.snd)
    (Prod.ext (Prod.ext rfl c.swellHit.center) rfl)).fst

lemma recall_rho : ∀ᶠ x in 𝓝 h₀, c.ρ (c.port x) = (c.depth x).ρ := by
  have ct : ContinuousAt c.height h₀ :=
    (c.sound0.rho 0).continuousAt.comp (f := fun x => (x, (0:ℝ)))
      (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [c.sound, (tendsto_id.prodMk_nhds ct.tendsto).eventually
    (transfer c.swellHit.unique)] with x h hu
  have eq : c.swell (c.port x) = c.height x := (hu h.zero).symm
  funext s; rw [ρ, eq, h.wave_eq]; rfl

lemma rho_center (s) : 0 < c.ρ a₀ s := by
  rw [c.recall_rho.self_of_nhds]; exact c.sound0.solves.ρ_pos s

structure FloatsWidth (a : Current) : Prop extends c.Rock a where
  per_rho : Periodic (c.ρ a) (2*π)
  even_rho : Function.Even (c.ρ a)
  width (s) : deriv (deriv (c.ρ a)) s + c.osc a s * c.ρ a s = 1 / c.ρ a s ^ 3

lemma floatsWidth : c.Near c.FloatsWidth := by
  have reach := ((Gaze.id.prod c.swellHit.gaze).prod (.const π)).maps
  rw [c.swellHit.center] at reach
  filter_upwards [c.rocks, c.swellHit.solves, reach.eventually (c.waveEye π).2] with y h hz hl
  let a := cabin y.1 y.2
  let L : Pair →L[ℝ] Pair :=
    (ContinuousLinearMap.fst ..).prod (-ContinuousLinearMap.snd ..)
  let w := c.wave a (c.swell a)
  have ht : Returns (c.spring a) (c.swell a, 0) L π := by
    refine double_bounce Real.pi_pos (fun x => Prod.ext rfl (neg_neg _))
      ?_ ?_ hl (Prod.ext rfl neg_zero) (Prod.ext rfl (neg_eq_self.mpr hz))
    · intro t x
      rw [spring]
      change (-x.2, restore (c.osc a (-t)) x.1) = _
      rw [show c.osc a (-t) = c.osc a t from h.even_osc t]
      exact Prod.ext rfl (neg_neg _).symm
    · intro t x
      change (_, restore (c.osc a (t+2*π)) _) = _
      rw [show c.osc a (t+2*π) = _ from h.per_osc t]
      rfl
  refine ⟨h, ht.per.comp Prod.fst, fun s => by
    have e := congrArg Prod.fst (ht.rev s); exact e, fun s => ?_⟩
  have d (s) : HasDerivAt w (c.spring a (s, w s)) s :=
    (odeC_good _).hasDerivAt (ht.lives s)
  have eq : deriv (c.ρ a) = fun s => (w s).2 := funext fun s => (dfirst (d s)).deriv
  change deriv (deriv (c.ρ a)) s + _ = _
  rw [eq, (dsecond (d s)).deriv]
  exact sub_add_cancel _ _

/-! ## Profiles -/

structure Profile (a : Current) : Prop extends c.FloatsWidth a where
  cert_pos (s) : 0 < c.cert a s
  rad_pos (s) : 0 < c.rad a s
  xi_pos (s) : 0 < c.ξ a s

lemma positive {d} {f : Current → ℝ → ℝ} (h : ∀ s, c.Splash d f s)
    (hp : c.Near (fun a => Periodic (f a) (2*π))) (h0 : ∀ s, 0 < f a₀ s) :
    c.Near (fun a => ∀ s, 0 < f a s) :=
  allTimes (hp.mono fun _ h => h.comp _) fun s =>
    (h s).tends.eventually (lt_mem_nhds (h0 s))

lemma profile : c.Near c.Profile := by
  filter_upwards [c.floatsWidth,
    c.positive c.certEye (c.rocks.mono fun _ h => h.per_cert) c.echo0.cert_pos,
    c.positive c.radEye (c.rocks.mono fun _ h => h.per_rad) c.echo0.rad_pos,
    c.positive c.xiEye (c.rocks.mono fun _ h => h.per_xi) c.xi_center] with y h hc hr hx
  exact ⟨h, hc, hr, hx⟩

lemma foot (a : Current) (s) : bow (c.covec a s) = 0 ∧ c.covec a s ⬝ᵥ c.vel a s = 0 :=
  ⟨bow_conormal .., dot_conormal ..⟩

namespace Profile

variable {c} {a : Current} (h : c.Profile a)
include h

lemma unit (s) : c.covec a s ⬝ᵥ c.normal a s = 1 :=
  norm2_conormal _ _ _ _ (h.cert_pos s)

lemma area (s) : pair (a.g (c.z a s)) (c.Y a) (c.Y a) = c.A a s ^ 2 :=
  (Real.sq_sqrt (h.rad_pos s).le).symm

lemma center (s) :
    deriv (deriv (c.ξ a)) s + (c.B a s ^ 2 / c.A a s ^ 2 - c.C a s) * c.ξ a s =
      c.B a s / c.A a s ^ 2 := by
  rw [C, sub_add_cancel_left, neg_mul, div_mul_cancel₀ _ (h.xi_pos s).ne']
  ring

end Profile

def Φ (a : Current) :=
  (∫ s in (0:ℝ)..2*π, 1 / c.ρ a s ^ 2) / (2*π)
def Ω (a : Current) :=
  -((∫ s in (0:ℝ)..2*π, c.B a s / c.A a s) / (2*π))

lemma average {f : Current → ℝ → ℝ} {d}
    (hf : ∀ s, c.Splash d f s) :
    c.Gauge d (fun a => (∫ s in (0:ℝ)..2*π, f a s) / (2*π)) :=
  (Gaze.primitive (.const (2*π)) hf).div (.const _) (by positivity)

lemma phiEye : c.Gauge 3 c.Φ :=
  c.average (f := fun a s => 1 / c.ρ a s ^ 2)
    (fun s => (Gaze.const 1).div ((c.rhoEye s).pow 2) (pow_ne_zero _ (c.rho_center s).ne'))

lemma omegaEye : c.Gauge 1 c.Ω :=
  (c.average (f := fun a s => c.B a s / c.A a s)
    (fun s => (c.BEye s).div (c.AEye s) (c.echo0.A_pos s).ne')).neg

/-! ## Gaussian maps -/

def jet (a : Current) (s) := (c.keel a s, c.covec a s)

def tang (a : Current) (x : X × X) := liftVel a.g (stern x.1) x.2

def onward (a : Current) (x : ℝ × X × X) :=
  (tang a x.2, raft (0, force a.g (stern x.2.1) (tang a x.2)))

def diveMap (a : Current) (n s) := (odeC (onward a)).flow 0 (c.jet a s) n
def legal (a : Current) (n s) := (odeC (onward a)).Lives 0 (c.jet a s) n

def pos (a : Current) (n s) := (c.diveMap a n s).1
def con (a : Current) (n s) := (c.diveMap a n s).2
def mer (a : Current) (n s) := stern (c.pos a n s)
def N (a : Current) (n s) := tang a (c.diveMap a n s)

section
variable (a : Current) (s : ℝ)
lemma dive_zero : c.diveMap a 0 s = c.jet a s := Evolution.flow_self ..
lemma pos_zero : c.pos a 0 s = c.keel a s := congrArg Prod.fst (c.dive_zero a s)
lemma con_zero : c.con a 0 s = c.covec a s := congrArg Prod.snd (c.dive_zero a s)
lemma mer_zero : c.mer a 0 s = c.z a s := by rw [mer, pos_zero, keel_z]
lemma N_eq (n) : c.N a n s = liftVel a.g (c.mer a n s) (c.con a n s) := rfl
lemma N_zero : c.N a 0 s = c.normal a s := by rw [N_eq, mer_zero, con_zero]; rfl
end

namespace Rock
variable {c} {a : Current} (h : c.Rock a)
include h

lemma per_jet : Periodic (c.jet a) (2*π) := fun s => Prod.ext (h.per_keel s) (h.per_covec s)
lemma per_legal (n) : Periodic (c.legal a n) (2*π) := by
  intro s; rw [legal, h.per_jet s]; rfl
lemma per_dive (n) : Periodic (c.diveMap a n) (2*π) := by
  intro s; rw [diveMap, h.per_jet s]; rfl

lemma per_pos (n) : Periodic (c.pos a n) (2*π) := (h.per_dive n).comp Prod.fst
lemma per_con (n) : Periodic (c.con a n) (2*π) := (h.per_dive n).comp Prod.snd
lemma per_mer (n) : Periodic (c.mer a n) (2*π) := (h.per_pos n).comp stern
lemma per_N (n) : Periodic (c.N a n) (2*π) := (h.per_dive n).comp _

lemma rev_pos (n s) : c.pos a n (-s) = Jrev (c.pos a n s) := by
  let L := Jrev.prodMap Jrev
  suffices e : c.diveMap a n (-s) = L (c.diveMap a n s) by
    have ep := congrArg Prod.fst e
    exact ep
  have ej : c.jet a (-s) = L (c.jet a s) := Prod.ext (h.rev_keel s) (h.rev_covec s)
  rw [diveMap, ej, diveMap]
  refine mirror_flow (fun _ => Prod.ext (JJ _) (JJ _)) (fun t y => ?_)
  have ht : tang a (L y) = Jrev (tang a y) := by
    change liftVel _ (stern (Jrev _)) (Jrev _) = _
    rw [stern_Jrev, lift_flip h.even]; rfl
  apply Prod.ext ht
  change raft (0, force _ (stern (Jrev _)) (tang a (L y))) =
    Jrev (raft (0, force a.g (stern y.1) (tang a y)))
  rw [ht, stern_Jrev, force_flip h.even, Jrev_raft, neg_zero]
  rfl

end Rock

lemma plunge {a : Current} {n s} (h : c.legal a n s) :
    HasDerivAt (fun y => c.pos a y s) (c.N a n s) n ∧
    HasDerivAt (fun y => c.con a y s) (raft (0, force a.g (c.mer a n s) (c.N a n s))) n := by
  have d := (odeC_good _).hasDerivAt h
  exact ⟨dfirst d, dsecond d⟩

abbrev Deck := Helm × ℝ
def berth : Deck := (c.home, 0)

abbrev Look {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ℕ)
    (f : Current → ℝ → ℝ → F) (s : ℝ) :=
  Gaze c.eye d (fun μ (y : Deck × ℝ) => f (cabin μ y.1.1) y.1.2 y.2) (c.berth, s)

lemma gauss (s : ℝ) :
    c.Look 1 c.diveMap s ∧
    ∀ᶠ y in locale c.eye (c.berth, s), c.legal (cabin y.1 y.2.1.1) y.2.1.2 y.2.2 := by
  let v μ (p : Deck × ℝ) := onward (cabin μ p.1.1)
  let b := (c.berth, s)
  let x := c.jet a₀ s
  have hv : Gaze c.eye 1 (fun μ => uncurry (v μ)) (b, 0, x) := by
    have i := Gaze.id (s := c.eye) (d := 1) (x := (b, (0:ℝ), x))
    have hin : stern x.1 ∈ interior c.h.box := by
      change stern (c.keel a₀ s) ∈ _; rw [keel_z]; exact c.inside_z s
    have hx := i.snd.snd
    have l := c.dive (hx.fst.map stern) i.fst.fst.fst.fst rfl hin
    have ht := l.vel hx.snd
    exact ht.prod ((Gaze.const 0).hull (l.push ht))
  have ha : (odeC (v c.eye.base b)).Lives 0 x 0 :=
    (odeC_good _).lives_refl
      ((hv.cd.of_le (c.eye.one _)).comp (f := fun y => (b, y)) _
        (contDiffAt_const.prodMk contDiffAt_id))
  have i := Gaze.id (s := c.eye) (d := 1) (x := b)
  have hi : c.Look 1 (fun a _ => c.jet a) s :=
    ((c.keelEye s).prod (c.covecEye s)).atop (i.fst.fst.prod i.snd) rfl
  apply Gaze.flow (v := v) hi i.fst.snd ha
  intro t ht
  have : t = 0 := by simpa [berth] using ht
  subst t
  rw [Evolution.flow_self]; exact hv

lemma posEye (s) : c.Look 1 c.pos s := (c.gauss s).1.fst
lemma conEye (s) : c.Look 1 c.con s := (c.gauss s).1.snd
lemma merEye (s) : c.Look 1 c.mer s := (c.posEye s).map stern

lemma mer_inside (s) : c.mer a₀ 0 s ∈ interior c.h.box := by
  rw [mer_zero]; exact c.inside_z s

lemma along (s) : Layer c.eye 1 (fun μ (y : Deck × ℝ) => μ y.1.1.1)
    (fun μ y => c.mer (cabin μ y.1.1) y.1.2 y.2) (c.berth, s) :=
  c.dive (c.merEye s) Gaze.id.fst.fst.fst rfl (c.mer_inside s)

lemma NEye (s) : c.Look 1 c.N s := (c.along s).vel (c.conEye s)

/-! ## The table of fields -/

def table (f : Roll.Flag) (a : Current) (n s : ℝ) : ℝ :=
  match f with
  | .pos i => c.pos a n s i
  | .con i => c.con a n s i
  | .N i => c.N a n s i
  | .vel i => c.vel a s i
  | .mom i => c.mom a s i
  | .ℓ => c.ℓ a
  | .mean i => c.mean a i
  | .A => c.A a s
  | .B => c.B a s
  | .C => c.C a s
  | .ξ => c.ξ a s
  | .ρ => c.ρ a s
  | .Φ => c.Φ a
  | .Ω => c.Ω a

def roll (g : Sheet ℝ) : Roll ℝ :=
  ⟨fun f x => c.table f ⟨g, x 0⟩ (x 1) (x 2)⟩

lemma tableEye (f) (s) : c.Look 4 (c.table f) s := by
  have i := Gaze.id (s := c.eye) (d := 4) (x := (c.berth, s))
  have j := i.fst.fst.prod i.snd
  cases f <;> unfold Look table <;> dsimp only
  case pos k => exact ((c.posEye s).apply k).lift (by decide)
  case con k => exact ((c.conEye s).apply k).lift (by decide)
  case N k => exact ((c.NEye s).apply k).lift (by decide)
  case vel k => have h := (((c.velEye s).lift (by decide)).atop j rfl).apply k; exact h
  case mom k => have h := (((c.momEye s).lift (by decide)).atop j rfl).apply k; exact h
  case ℓ => have h := (c.lengthEye.lift (by decide)).atop i.fst.fst rfl; exact h
  case mean k => have h := ((c.meanEye.lift (by decide)).atop i.fst.fst rfl).apply k; exact h
  case A => have h := ((c.AEye s).lift (by decide)).atop j rfl; exact h
  case B => have h := ((c.BEye s).lift (by decide)).atop j rfl; exact h
  case C => have h := (c.CEye s).atop j rfl; exact h
  case ξ => have h := ((c.xiEye s).lift (by decide)).atop j rfl; exact h
  case ρ => have h := ((c.rhoEye s).lift (by decide)).atop j rfl; exact h
  case Φ => have h := (c.phiEye.lift (by decide)).atop i.fst.fst rfl; exact h
  case Ω => have h := (c.omegaEye.lift (by decide)).atop i.fst.fst rfl; exact h

namespace Profile

variable {c} {a : Current} (h : c.Profile a)
include h

lemma per_table (f n) : Periodic (c.table f a n) (2*π) := by
  cases f with
  | pos i => exact fun s => congrFun (h.per_pos n s) i
  | con i => exact fun s => congrFun (h.per_con n s) i
  | N i => exact fun s => congrFun (h.per_N n s) i
  | vel i => exact fun s => congrFun (h.per_vel s) i
  | mom i => exact fun s => congrFun (h.per_mom s) i
  | A => exact h.per_A
  | B => exact h.per_B
  | C => exact h.per_C
  | ξ => exact h.per_xi
  | ρ => exact h.per_rho
  | _ => exact fun _ => rfl

lemma loops (n) : (c.roll a.g).Loops a.p n (2*π) := fun f => h.per_table f n

lemma reversible (n) : (c.roll a.g).Reversible a.p n where
  pos s := (h.rev_pos n s).trans (Jrev_eq _)
  vel s := (h.rev_vel s).trans (congrArg Neg.neg (Jrev_eq _))
  A := h.even_A
  B := h.even_B
  C := h.even_C
  ξ := h.even_xi
  ρ := h.even_rho

end Profile

lemma recall_helm : ∀ᶠ x in 𝓝 h₀, Cruiser.Recall c.h x.1.1 x.2 (c.roll (c.port x).g) := by
  filter_upwards [c.echo, c.slides.base, c.recall_xi, c.recall_rho] with x h hs hx hr
  refine ⟨h.length_eq, h.mean_eq hs, h.velocity,
    fun s => (c.mer_zero ..).trans (h.place s), fun s => ?_,
    h.A_eq, h.B_eq, hx, hr, ?_⟩
  · change stern (c.N (c.port x) 0 s) = _
    rw [N_zero, h.normal_eq, stern_raft]; rfl
  · change c.Φ (c.port x) = _
    rw [Φ, hr]; rfl

lemma recall : ∀ᶠ x in 𝓝 ((0 : Z), c.h.p), Cruiser.Recall c.h x.1 x.2 (c.roll (c.h.sheet x.1)) := by
  have ht : Tendsto (fun x => ((x.1, 0), x.2)) (𝓝 ((0 : Z), c.h.p)) (𝓝 h₀) :=
    ((continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd)
  have h := ht.eventually c.recall_helm
  exact h

/-! ## Export

Merge all fields of the profile in one table of scalars.
Make one cruising window work: uniform over a period, and uniform
for the low-order tolerances and all high orders.
-/

open Ultra

abbrev Logbook := Aux × V 3

def page (f : Roll.Flag) (μ : Sea) (x : Logbook) :=
  (c.roll (μ x.1)).val f x.2

def pen (x : Deck) (s : ℝ) : Logbook := (x.1.1, vec3 x.1.2 x.2 s)
def cmd (y : Logbook) : Deck := ((y.1, y.2 0), y.2 1)
def tick (y : Logbook) : ℝ := y.2 2
def shift (s : ℝ) := pen 0 s

lemma cmd_pen (x : Deck) (s) : cmd (pen x s) = x := rfl
lemma eta (y : Logbook) : pen (cmd y) (tick y) = y := Prod.ext rfl (vec3_eta _)

lemma ext3 {u v : V 3} (h : u 0 = v 0) (h' : u 1 = v 1) (h'' : u 2 = v 2) :
    u = v := by funext i; fin_cases i <;> assumption

lemma pen_add (x : Deck) (s t) : pen x s + shift t = pen x (s+t) :=
  Prod.ext (add_zero _) (ext3 (add_zero _) (add_zero _) rfl)

lemma cmd_cont : Continuous cmd :=
  (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).prodMk
    ((continuous_apply 1).comp continuous_snd)

lemma pen_cont : Continuous (uncurry pen) := by
  let L : (Deck × ℝ) →ₗ[ℝ] Logbook :=
    { toFun := uncurry pen
      map_add' := fun _ _ => Prod.ext rfl (ext3 rfl rfl rfl)
      map_smul' := fun _ _ => Prod.ext rfl (ext3 rfl rfl rfl) }
  exact L.continuous_of_finiteDimensional

lemma pageEye (f s) : Gaze c.eye 4 (c.page f) (pen c.berth s) := by
  have i := Gaze.id (s := c.eye) (d := 4) (x := pen c.berth s)
  have h := (c.tableEye f s).atop
    (((i.fst.prod (i.snd.apply 0)).prod (i.snd.apply 1)).prod (i.snd.apply 2)) rfl
  unfold page roll
  exact h

def Regular (μ : Sea) (x : Deck) :=
  ∀ᶠ x' in 𝓝 x, c.Profile (cabin μ x'.1)

lemma regular : ∀ᶠ z in locale c.eye c.berth, c.Regular z.1 z.2 := by
  have ht : Tendsto (fun z => (z.1, z.2.1)) (locale c.eye c.berth) (locale c.eye c.home) :=
    tendsto_fst.prodMk tendsto_snd.fst_nhds
  exact (ht.eventually c.profile).eventually_snd

lemma page_turns {c} {μ x} (h : Regular c μ x) (f : Roll.Flag) (s : ℝ) (n : ℤ) :
    c.page f μ =ᶠ[𝓝 (pen x s)] fun y => c.page f μ (shift (n • (2*π)) + y) := by
  filter_upwards [cmd_cont.continuousAt (x := pen x s) |>.eventually h] with y hy
  rw [add_comm, ← eta y, pen_add]
  exact ((hy.per_table f (cmd y).2).zsmul n (tick y)).symm

/-! ## Uniform low-order margins -/

structure Freeboard (τ : ℝ) (a : Current) (n s : ℝ) : Prop where
  life : c.legal a n s
  length : τ ≤ c.ℓ a
  area : τ ≤ c.A a s
  width : τ ≤ c.ρ a s
  det : τ ≤ |(a.g (c.mer a n s)).det|
  inside : Metric.closedBall (c.mer a n s) τ ⊆ c.h.box

structure Low (τ : ℝ) (μ : Sea) (y : Logbook) : Prop where
  cd (f) : ContDiffAt ℝ (c.m : ℕ∞ω) (c.page f μ) y
  bound (f) : τ * jnorm c.m (c.page f μ) y ≤ 1

lemma low_turns {c} {μ x} (h : Regular c μ x) {τ s} (n : ℤ)
    (hl : c.Low τ μ (pen x (s + n • (2*π)))) :
    c.Low τ μ (pen x s) := by
  rw [← pen_add, add_comm] at hl
  refine ⟨fun f => ((hl.cd f).comp (pen x s) (f := fun y => shift (n • (2*π))+y)
    (contDiffAt_const.add contDiffAt_id)).congr_of_eventuallyEq (page_turns h _ _ n), fun f => ?_⟩
  rw [jnorm_congr (page_turns h f s n), jnorm_comp_add_left]
  exact hl.bound f

lemma freeboard_turns {c} {a} (h : Profile c a) {τ n s} (k : ℤ)
    (hf : c.Freeboard τ a n (s + k • (2*π))) :
    c.Freeboard τ a n s := by
  obtain ⟨hl, hg, ha, hw, hd, hi⟩ := hf
  rw [(h.per_legal _).zsmul k s] at hl
  rw [h.per_A.zsmul k s] at ha
  rw [h.per_rho.zsmul k s] at hw
  rw [(h.per_mer n).zsmul k s] at hd hi
  exact ⟨hl, hg, ha, hw, hd, hi⟩

section

variable {H : Type} {l : Filter H} {s : ℝ}
  {τ : H → ℝ} {z : H → Sea × (Deck × ℝ)}
  (hτ : Tendsto τ l (𝓝 0)) (hz : Tendsto z l (locale c.eye (c.berth, s)))

include hτ hz

lemma low_clock :
    ∀ᶠ i in l, c.Low (τ i) (z i).1 (pen (z i).2.1 (z i).2.2) := by
  have hm : (c.m : ℕ∞ω) ≤ c.eye.ord 4 := by norm_cast; simp [eye, Sight.ord]; omega
  have ht := hz.fst.prodMk (pen_cont.continuousAt.tendsto.comp hz.snd)
  have hc := eventually_all.mpr fun f => ht.eventually (c.pageEye f s).ev_cd
  have hb := eventually_all.mpr fun f =>
    (hτ.mul (((c.pageEye f s).low.tendsto_jnorm hm).comp ht)).eventually
      (ge_mem_nhds (show _ < (1:ℝ) by rw [zero_mul]; exact one_pos))
  filter_upwards [hc, hb] with i h g
  exact ⟨fun f => (h f).of_le hm, g⟩

lemma free_clock :
    ∀ᶠ i in l, c.Freeboard (τ i) (cabin (z i).1 (z i).2.1.1) (z i).2.1.2 (z i).2.2 := by
  have ht := hz.fst.prodMk hz.snd.fst_nhds.fst_nhds
  have ht' := hz.fst.prodMk (hz.snd.fst_nhds.fst_nhds.prodMk_nhds hz.snd.snd_nhds)
  have hg := hτ.eventually_lt (c.lengthEye.tends.comp ht) c.center_length
  have ha := hτ.eventually_lt ((c.AEye s).tends.comp ht') (c.echo0.A_pos s)
  have hw := hτ.eventually_lt ((c.rhoEye s).tends.comp ht') (c.rho_center s)
  have hd := hτ.eventually_lt (continuous_id.matrix_det.abs.continuousAt.tendsto.comp
    ((c.along s).met.tends.comp hz))
    (abs_pos.mpr (c.along s).det)
  let y := c.mer a₀ 0 s
  let x i := c.mer (cabin (z i).1 (z i).2.1.1) (z i).2.1.2 (z i).2.2
  have hx : Tendsto x l (𝓝 y) := (c.merEye s).tends.comp hz
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (c.mer_inside s))
  have ht := (hτ.add (hx.dist (tendsto_const_nhds (x := y)))).eventually
    (gt_mem_nhds (show 0 + dist y y < r by simpa))
  filter_upwards [hz.eventually (c.gauss s).2, hg, ha, hw, hd, ht] with i hl hg ha hw hd ht
  exact ⟨hl, hg.le, ha.le, hw.le, hd.le, fun u hu =>
    hr' ((dist_triangle u (x i) y).trans_lt ((add_le_add_left hu _).trans_lt ht))⟩

end

structure Chart (τ : ℝ) (μ : Sea) (x : Deck) : Prop where
  reg : c.Regular μ x
  free (s) : c.Freeboard τ (cabin μ x.1) x.2 s
  low (s) : c.Low τ μ (pen x s)

lemma chart : ∃ τ > 0, ∀ᶠ z in locale c.eye c.berth, c.Chart τ z.1 z.2 := by
  let l := 𝓝 (0:ℝ) ×ˢ locale c.eye c.berth
  have h : ∀ᶠ z in l, ∀ s ∈ uIcc (0 : ℝ) (2*π),
      c.Freeboard z.1 (cabin z.2.1 z.2.2.1) z.2.2.2 s ∧ c.Low z.1 z.2.1 (pen z.2.2 s) := by
    refine Evolution.eventually_uIcc tendsto_const_nhds tendsto_const_nhds fun s _ => ?_
    have hz : Tendsto (fun z => (z.1.2.1, z.1.2.2, z.2)) (l ×ˢ 𝓝 s)
        (locale c.eye (c.berth, s)) :=
      tendsto_fst.snd.fst.prodMk (tendsto_fst.snd.snd.prodMk_nhds tendsto_snd)
    exact (c.free_clock tendsto_fst.fst hz).and (c.low_clock tendsto_fst.fst hz)
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp h
  obtain ⟨τ, hp, hu⟩ : ∃ τ > 0, τ ∈ U :=
    ((Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU)) :
      ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Ioi 0 ∧ τ ∈ U).exists
  refine ⟨τ, hp, ?_⟩
  filter_upwards [c.regular, hV] with z hr hv
  refine ⟨hr, fun s => ?_, fun s => ?_⟩
  · obtain ⟨m, hm⟩ := wrap s
    exact freeboard_turns hr.self_of_nhds m (h (a := (τ, z)) ⟨hu, hv⟩ _ hm).1
  · obtain ⟨m, hm⟩ := wrap s
    exact low_turns hr m (h (a := (τ, z)) ⟨hu, hv⟩ _ hm).2

lemma scan (f) :
    Scan c.eye (𝓝 c.berth)
      (fun v x => ∀ s : Hy ℝ, v.Resolved 4 (c.page f v.world) (pen x s)) := by
  have h : Scan c.eye (𝓝 c.berth)
      (fun v x => ∀ s : Hy ℝ, Ev (s ∈ uIcc (0 : ℝ) (2*π)) →
        v.Resolved 4 (c.page f v.world) (pen x s)) :=
    Scan.forall_compact
      (p := fun v y => v.Resolved 4 (c.page f v.world) (pen y.1 y.2))
      isCompact_uIcc fun s _ =>
        (c.pageEye f s).high.pre (f := fun z => uncurry pen z.2)
          ((pen_cont.continuousAt (x := (c.berth, s))).tendsto.comp tendsto_snd)
  refine (h.and (.ev c.regular)).mono ?_
  rintro v x ⟨hy, hr⟩ s k
  let m : Hy ℤ := (wrap s).choose
  have hy := hy (s + m • (2*π)) (.of_forall (wrap s).choose_spec) k
  let a : Hy Logbook := shift (m • (2*π))
  exact (ZoomAt.comp_add_left a (x := pen x s) (hy.congr_point
    (.of_forall (by intro; rw [← pen_add, add_comm])))).congr
      (hr.mono fun h => page_turns h f s m)

/-! ## A watershed, ready for K -/

structure Horizon (c : Cruise) where
  δ : ℝ
  δ_pos : 0 < δ
  r : ℝ
  r_pos : 0 < r
  small : r < c.h.b
  τ : ℝ
  τ_pos : 0 < τ
  chart (μ x) : c.Calm δ μ → dist x c.berth < r → c.Chart τ μ x
  high (f v) : c.eye.viewing v → Ev (c.Calm δ v.world) → ∀ y : Hy Logbook,
    Ev (dist (cmd y) c.berth < r) → v.Resolved 4 (c.page f v.world) y

lemma horizon : Nonempty (Horizon c) := by
  obtain ⟨τ, hp, hc⟩ := c.chart
  choose H he hi using c.scan
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp (hc.and (eventually_all.mpr he))
  obtain ⟨δ, hd, hδ⟩ := c.badge (p := (· ∈ U)) hU
  obtain ⟨r, hr, hv⟩ := Metric.mem_nhds_iff.mp hV
  let r' := min r (c.h.b/2)
  have hV {x} (hx : dist x c.berth < r') : x ∈ V :=
    hv (hx.trans_le (min_le_left ..))
  refine ⟨⟨δ, hd, r', lt_min hr (half_pos c.hh.pos),
    (min_le_right ..).trans_lt (half_lt_self c.hh.pos), τ, hp,
    fun μ x hm hx => (h (a := (μ, x)) ⟨hδ μ hm, hV hx⟩).1,
    fun f v hv hm y hy k => ?_⟩⟩
  have hs : Ev (H f (v.world, cmd y)) :=
    (hm.and hy).mono fun hz => (h (a := (v.world, cmd y)) ⟨hδ _ hz.1, hV hz.2⟩).2 f
  exact (hi f v hv _ hs (tick y) k).congr_point (.of_forall (eta y))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Cruise
