module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav.Medium

/-!
Continuing gliders: construct the actual orbits.
* Reduced Hamiltonian half-shot and its equations.
* Nondegeneracy via the Newton pivot; hitting transfers to nearby metrics.
* The closed orbit and fiber drift.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav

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

/-! ## First variations -/

section

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma dfirst {f : ℝ → E × F} {v s} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => (f t).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma dsecond {f : ℝ → E × F} {v s} (h : HasDerivAt f v s) :
    HasDerivAt (fun t => (f t).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

def variation (f : E × ℝ → F) (x q : E) (s : ℝ) :=
  fderiv ℝ f (x, s) (q, 0)

variable {f : E × ℝ → F} {x q : E} {β : ℝ → E} {s : ℝ}

lemma variation_eq (hf : ContDiffAt ℝ 2 f (x, s)) (hx : β 0 = x)
    (hq : HasDerivAt β q 0) :
    HasDerivAt (fun t => f (β t, s)) (variation f x q s) 0 := by
  subst x
  exact (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun t => (β t, s)) 0
    (hq.prodMk (hasDerivAt_const _ s))

lemma variation_deriv (hf : ContDiffAt ℝ 2 f (x, s)) (hx : β 0 = x)
    (hq : HasDerivAt β q 0) {v : ℝ → F} {v' : F}
    (he : ∀ᶠ t in 𝓝 0, HasDerivAt (fun r => f (β t, r)) (v t) s)
    (hv : HasDerivAt v v' 0) :
    HasDerivAt (variation f x q) v' s := by
  subst x
  have d₂ := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt_one).hasFDerivAt
  have in_t := (d₂.comp_hasDerivAt (f := fun t => (β t, s)) 0
    (hq.prodMk (hasDerivAt_const _ s))).clm_apply
    (hasDerivAt_const _ ((0, 1) : E × ℝ))
  have in_s := (d₂.comp_hasDerivAt _ ((hasDerivAt_const _ (β 0)).prodMk (hasDerivAt_id' s))).clm_apply
    (hasDerivAt_const _ ((q, 0) : E × ℝ))
  rw [map_zero, add_zero] at in_t in_s
  rw [(hf.isSymmSndFDerivAt (by simp)).eq] at in_s
  rw [hv.unique (in_t.congr_of_eventuallyEq _)]
  · exact in_s
  filter_upwards [he, (hq.continuousAt.prodMk continuousAt_const).eventually
    (hf.eventually (by decide))] with t ht h
  exact ht.unique ((h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ (β t)).prodMk (hasDerivAt_id' s)))

lemma test_inverse [FiniteDimensional ℝ E] {r : E → E} (hd : DifferentiableAt ℝ r x)
    (h : ∀ (β : ℝ → E) (q : E), β 0 = x → HasDerivAt β q 0 → HasDerivAt (r ∘ β) 0 0 → q = 0) :
    (fderiv ℝ r x).IsInvertible := by
  let L := (fderiv ℝ r x).toLinearMap
  suffices hi : Injective L from ⟨(LinearEquiv.ofBijective L
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro q hq
  let β (t : ℝ) := x + t • q
  have hx : β 0 = x := by simp [β]
  have hb : HasDerivAt β q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const q).const_add x
  apply h β q hx hb
  change (fderiv ℝ r x) q = 0 at hq
  rw [← hq]
  exact (show HasFDerivAt r (fderiv ℝ r x) (β 0) by rw [hx]; exact hd.hasFDerivAt).comp_hasDerivAt _ hb

end

namespace Cruise

open Gaze

local notation "State" => Z × Z
local notation "π" => Real.pi

abbrev Seed := ℝ × ℝ × ℝ

/-- The algorithm acts on just one sheet and pitch. -/
structure Current where
  g : Sheet ℝ
  p : ℝ

def setPitch (a : Current) (p : ℝ) : Current := ⟨a.g, p⟩
def cabin (μ : Sea) (x : Helm) : Current := ⟨μ x.1, x.2⟩

variable (c : Cruise)
def port := cabin c.eye.base

def mark (a : Current) := c.energy a.p

def ic : Seed →L[ℝ] State :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (vec2 q.2.1 0, vec2 0 q.2.2)
      map_add' := fun _ _ => Prod.ext (ext2 rfl (zero_add _).symm) (ext2 (zero_add _).symm rfl)
      map_smul' := fun _ _ => Prod.ext (ext2 rfl (mul_zero _).symm) (ext2 (mul_zero _).symm rfl) }

def pump (a : Current) (ℓ : ℝ) (r : ℝ × State) :=
  ℓ • dyn a.g (c.mark a) r.2

def iv (a : Current) (q : Seed) := odeC (c.pump a q.1)

def track (a : Current) (q : Seed) : ℝ → (State) := (c.iv a q).flow 0 (ic q)
def live (a : Current) (q : Seed) := (c.iv a q).Lives 0 (ic q)

def offAxis : (State) →L[ℝ] ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (x.1 1, x.2 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def residual (a : Current) (q : Seed) : Seed :=
  (ham a.g (c.mark a) (ic q), offAxis (c.track a q π))

lemma track_start (a : Current) (q : Seed) : c.track a q 0 = ic q :=
  Evolution.flow_self ..

lemma fixed (x : State) : Rev2 x = x ↔ offAxis x = 0 := by
  constructor
  · intro h
    exact Prod.ext
      (neg_eq_self.mp (congrArg (fun y => y.1 1) h))
      (neg_eq_self.mp (congrArg (fun y => y.2 0) h))
  · intro h
    exact Prod.ext
      (ext2 rfl (neg_eq_self.mpr (congrArg Prod.fst h)))
      (ext2 (neg_eq_self.mpr (congrArg Prod.snd h)) (neg_neg _))

/-! ## Behavior in the model -/

def probe (x : Helm) : Seed :=
  ((c.depth x).ℓ, (c.depth x).z 0 0, (c.depth x).w 0 1)
def wake (x : Helm) (s : ℝ) := ((c.depth x).z s, (c.depth x).w s)

local notation "h₀" => c.home
local notation "q₀" => c.probe h₀

section

variable {c} {x : Helm} (h : c.Water x)
local notation "V₀" => c.potential x

namespace Water

include h

lemma vd (s) : DifferentiableAt ℝ V₀ ((c.depth x).z s) :=
  (h.smooth s).differentiableAt (by simp)

lemma gradCd (s) : ContDiffAt ℝ 1 (Test.grad V₀) ((c.depth x).z s) :=
  contDiffAt_pi.mpr fun i =>
    ((h.smooth s).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const

lemma rev (s) : c.wake x (-s) = Rev2 (c.wake x s) := by
  rw [wake, h.solves.z_rev, h.solves.w_rev, ← R_eq, ← R_eq]
  rfl

lemma start : c.wake x 0 = ic (c.probe x) := by
  have e := (fixed _).mp ((neg_zero : -(0:ℝ)=0) ▸ (h.rev 0).symm)
  exact Prod.ext (ext2 rfl (congrArg Prod.fst e)) (ext2 (congrArg Prod.snd e) rfl)

lemma finish : offAxis (c.wake x π) = 0 := by
  have hp : Periodic (c.wake x) (2*π) := fun s => Prod.ext (h.solves.z_periodic s)
    (h.solves.w_periodic s)
  rw [← fixed, ← h.rev, ← hp (-π), show -π+2*π=π by ring]

lemma vdEv (s) : ∀ᶠ z in 𝓝 ((c.depth x).z s), DifferentiableAt ℝ V₀ z :=
  (((h.smooth s).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)).mono
    fun _ h => h.differentiableAt_one

lemma sol : (c.iv (c.port x) (c.probe x)).Sol (c.wake x) univ := by
  intro s _
  let i := (s, c.wake x s)
  let ℓ := (c.depth x).ℓ
  have hcd : ContDiffAt ℝ 1 (fun y : ℝ × State =>
      ℓ • (y.2.2, -Test.grad V₀ y.2.1)) i :=
    (contDiffAt_const (c := ℓ)).smul (contDiffAt_id.snd.snd.prodMk
      (((h.gradCd s).comp (f := fun y : ℝ × State => y.2.1) i contDiffAt_id.snd.fst).neg))
  constructor
  · apply hcd.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.fst (x := i) |>.eventually (h.vdEv s)] with y hy
    exact congrArg (ℓ • ·) (dyn_pp (x := y.2) hy)
  · change HasDerivWithinAt _ (ℓ • dyn (pp ∘ V₀) _ (c.wake x s)) _ _
    rw [dyn_pp (h.vd s), Prod.smul_mk, smul_neg, ← neg_smul]
    exact ((h.solves.z_eq s).prodMk (h.solves.w_eq s)).hasDerivWithinAt

lemma survives (s) : c.live (c.port x) (c.probe x) s := by
  rw [live, ← h.start]
  exact (odeC_good _).lives_of_sol isPreconnected_univ h.sol trivial trivial

lemma trace (s) : c.track (c.port x) (c.probe x) s = c.wake x s := by
  rw [track, ← h.start]
  exact (odeC_good _).eq_of_sol isPreconnected_univ h.sol trivial trivial

lemma zero : c.residual (c.port x) (c.probe x) = 0 := by
  rw [residual, h.trace, h.finish, ← h.start]
  rw [show (c.port x).g = pp ∘ V₀ from rfl, ham_pp]
  exact Prod.ext (sub_eq_zero.mpr h.solves.energy) rfl

end Water

end

/-! ## Costs for shooting -/

lemma pathEye (s : ℝ) :
    Gaze c.eye 1
      (fun μ (y : (Helm × Seed) × ℝ) => c.track (cabin μ y.1.1) y.1.2 y.2) ((h₀, q₀), s) ∧
    ∀ᶠ z in locale c.eye ((h₀, q₀), s), c.live (cabin z.1 z.2.1.1) z.2.1.2 z.2.2 := by
  apply flow (s := c.eye) (d := 1) (x := ((h₀, q₀), s)) (v := fun μ y => c.pump (cabin μ y.1.1) y.1.2.1)
    (Gaze.id.fst.snd.map ic) Gaze.id.snd (c.centerWater.survives s)
  intro t _
  let γ := c.track (c.port h₀) q₀ t
  have hin : γ.1 ∈ interior c.h.box := by
    dsimp [γ]; rw [c.centerWater.trace]; exact c.inside t
  have i := Gaze.id (s := c.eye) (d := 1) (x := (((h₀, q₀), s), t, γ))
  have hz := i.snd.snd
  have hx := i.fst.fst.fst
  exact i.fst.fst.snd.fst.smul
    ((c.dive hz.fst hx.fst rfl hin).dynAt (c.energyGaze hx.snd) hz.snd)

lemma targetEye :
    Gaze c.eye 1
      (fun μ (y : Helm × Seed) => c.residual (cabin μ y.1) y.2) (h₀, q₀) := by
  have i := Gaze.id (s := c.eye) (d := 1) (x := (h₀, q₀))
  have hi := i.snd.map ic
  have hin : (ic q₀).1 ∈ interior c.h.box := by
    rw [← c.centerWater.start]; exact c.inside 0
  exact ((c.dive hi.fst i.fst.fst rfl hin).hamAt (c.energyGaze i.fst.snd) hi.snd).prod
    (((i.prod (.const π)).thenGo (c.pathEye π).1).map offAxis)

/-! ## Pivot -/

local notation "a₀" => c.port h₀
local notation "orb" => c.depth h₀
local notation "V₀" => c.potential h₀

lemma two (d : ℕ) (hd : d ≤ 98) : 2 ≤ (c.eye.ord d : ℕ∞ω) := by
  norm_cast
  simp only [eye, Sight.ord]
  omega

local notation "tr" => c.track a₀

private lemma trackCd (s : ℝ) : ContDiffAt ℝ 2 (uncurry tr) (q₀, s) :=
  (((c.pathEye s).1.cd).of_le (c.two 1 (by decide))).comp
    (f := fun y : Seed × ℝ => ((h₀, y.1), y.2)) (q₀, s)
    ((contDiffAt_const.prodMk contDiffAt_id.fst).prodMk contDiffAt_id.snd)

private lemma motion (s : ℝ) :
    ∀ᶠ q in 𝓝 q₀, HasDerivAt (tr q)
      (q.1 • (tr q s).2, -q.1 • Test.grad V₀ (tr q s).1) s := by
  have hl := ((tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds
    tendsto_const_nhds).eventually (transfer (c.pathEye s).2)
  have ht := (c.trackCd s).continuousAt.tendsto.fst_nhds
  rw [uncurry_apply_pair, c.centerWater.trace] at ht
  filter_upwards [hl, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (ht.eventually (c.centerWater.vdEv s))] with q hl hd
  have h : HasDerivAt (tr q) (q.1 • dyn (pp ∘ V₀) (c.mark a₀) (tr q s)) s :=
    (odeC_good _).hasDerivAt hl
  rwa [dyn_pp (x := tr q s) hd, Prod.smul_mk, smul_neg, ← neg_smul] at h

private lemma target_inv : (fderiv ℝ (c.residual a₀) q₀).IsInvertible := by
  apply test_inverse (c.targetEye.diff.comp (f := fun q => (h₀, q)) q₀
    ((differentiableAt_const _).prodMk differentiableAt_id))
  intro β q hb hq hz
  have hw := c.centerWater
  let r := variation (uncurry tr) q₀ q
  have eq (s) : tr (β 0) s = ((orb).z s, (orb).w s) := by
    rw [hb]; exact hw.trace s
  have d (s) : HasDerivAt (fun t => tr (β t) s) (r s) 0 :=
    variation_eq (c.trackCd s) hb hq
  have ode (s) : HasDerivAt r
      (q.1 • (orb).w s + (orb).ℓ • (r s).2,
        -q.1 • Test.grad V₀ ((orb).z s) -
          (orb).ℓ • fderiv ℝ (Test.grad V₀) ((orb).z s) (r s).1) s := by
    apply variation_deriv (c.trackCd s) hb hq
      ((show Tendsto β (𝓝 0) (𝓝 q₀) from hb ▸ hq.continuousAt).eventually (c.motion s))
    have hg : DifferentiableAt ℝ (Test.grad V₀) (tr (β 0) s).1 := by
      rw [eq]; exact (hw.gradCd s).differentiableAt_one
    have dg := hg.hasFDerivAt.comp_hasDerivAt
      (f := fun t => (tr (β t) s).1) 0 (dfirst (d s))
    have e : (β 0).1 = (orb).ℓ := congrArg Prod.fst hb
    apply HasDerivAt.prodMk
    · have h := (dfirst hq).smul (dsecond (d s))
      rw [eq, add_comm, e] at h
      exact h
    · have h := (dfirst hq).neg.smul dg
      rw [comp_apply, eq, Pi.neg_apply, neg_smul (β 0).1, add_comm, ← sub_eq_add_neg, e] at h
      exact h
  have energy :
      (orb).w 0 ⬝ᵥ (r 0).2 + fderiv ℝ V₀ ((orb).z 0) (r 0).1 = 0 := by
    have hg : DifferentiableAt ℝ V₀ (tr (β 0) 0).1 := by rw [eq]; exact hw.vd _
    have h := ((kin_deriv (dsecond (d 0))).add
      (hg.hasFDerivAt.comp_hasDerivAt (f := fun t => (tr (β t) 0).1) 0 (dfirst (d 0)))).sub_const
      (c.mark a₀)
    rw [eq] at h
    apply h.unique
    refine (dfirst hz).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp only [Pi.add_apply, comp_apply, c.track_start]
    exact (ham_pp V₀ (c.mark a₀) (ic (β t))).symm
  have h0 : r 0 = ic q := by
    have h := d 0
    simp only [track_start] at h
    exact h.unique (ic.hasFDerivAt.comp_hasDerivAt _ hq)
  have hπ : offAxis (r π) = 0 :=
    (offAxis.hasFDerivAt.comp_hasDerivAt 0 (d π)).unique (dsecond hz)
  obtain ⟨hl, hu, hw⟩ := c.pivot.orbit q.1 (fun s => (r s).1) (fun s => (r s).2)
    (.of_forall fun s => ⟨dfirst (ode s), dsecond (ode s)⟩) energy
    (by rw [h0]; rfl) (by rw [h0]; rfl) (congrArg Prod.fst hπ) (congrArg Prod.snd hπ)
  rw [h0] at hu hw
  exact Prod.ext hl (Prod.ext (congrFun hu 0) (congrFun hw 1))

/-! ## Solution -/

def seed (a : Current) : Seed := aim q₀ (c.residual a)

lemma hit : Hit c.eye 1
    (fun μ (y : Helm × Seed) => c.residual (cabin μ y.1) y.2)
    (fun μ x => c.seed (cabin μ x)) h₀ q₀ :=
  c.targetEye.shoot c.centerWater.zero c.target_inv

def run (a : Current) := c.track a (c.seed a)
def ℓ (a : Current) := (c.seed a).1
def z (a : Current) (s : ℝ) := (c.run a s).1
def spike (a : Current) (s : ℝ) := Kvel a.g (c.mark a) (c.run a s)
def vel (a : Current) (s : ℝ) := c.ℓ a • c.spike a s
def mom (a : Current) (s : ℝ) := c.ℓ a • P (c.mark a) (c.run a s).2

structure Echo (x : Helm) : Prop extends c.Water x where
  length_eq : c.ℓ (c.port x) = (c.depth x).ℓ
  run (s : ℝ) : c.run (c.port x) s = c.wake x s

lemma echo : ∀ᶠ x in 𝓝 h₀, c.Echo x := by
  have w := c.centerWater
  have ct : ContinuousAt c.probe h₀ := by
    have ct := continuousAt_id (x := h₀) |>.prodMk (continuousAt_const (y := (0:ℝ)))
    exact w.length.continuousAt.prodMk
      (((continuous_apply 0).continuousAt.comp
        ((w.z 0).continuousAt.comp (f := fun x => (x, (0:ℝ))) ct)).prodMk
        ((continuous_apply 1).continuousAt.comp
        ((w.w 0).continuousAt.comp (f := fun x => (x, (0:ℝ))) ct)))
  filter_upwards [c.water, (tendsto_id.prodMk_nhds ct.tendsto).eventually
    (transfer c.hit.unique)] with x hw hu
  have eq : c.seed (c.port x) = c.probe x := (hu hw.zero).symm
  exact ⟨hw, congrArg Prod.fst eq, fun s => by rw [run, eq, hw.trace]⟩

lemma echo0 : c.Echo h₀ := c.echo.self_of_nhds

lemma Echo.place {c} {x : Helm} (h : Echo c x) (s : ℝ) :
    c.z (c.port x) s = (c.depth x).z s :=
  congrArg Prod.fst (h.run s)

lemma inside_z (s) : c.z a₀ s ∈ interior c.h.box := by
  rw [c.echo0.place]
  exact c.inside s

lemma Echo.velocity {c} {x : Helm} (h : Echo c x) (s : ℝ) :
    c.vel (c.port x) s 0 = c.ℓ (c.port x) := by
  rw [vel, spike, h.run, show (c.port x).g = pp ∘ c.potential x from rfl, Kvel_pp]
  exact mul_one _

abbrev Splash {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ℕ)
    (f : Current → ℝ → F) (s : ℝ) :=
  Gaze c.eye d (fun μ (y : Helm × ℝ) => f (cabin μ y.1) y.2) (h₀, s)

abbrev Gauge {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ℕ)
    (f : Current → F) :=
  Gaze c.eye d (fun μ x => f (cabin μ x)) h₀

lemma Gauge.splash {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c d}
    {f : Current → F} (h : Gauge c d f) (s : ℝ) :
    c.Splash d (fun a _ => f a) s :=
  h.atop (Gaze.id (x := (c.home, s))).fst rfl

lemma runEye (s) : c.Splash 1 c.run s :=
  (c.pathEye s).1.atop
    ((Gaze.id.fst.prod (c.hit.gaze.atop (Gaze.id (x := (h₀, s))).fst rfl)).prod Gaze.id.snd)
    (Prod.ext (Prod.ext rfl c.hit.center) rfl)

lemma zEye (s) : c.Splash 1 c.z s := (c.runEye s).fst

lemma lengthEye : c.Gauge 1 c.ℓ := c.hit.gaze.fst
lemma energyEye : c.Gauge 1 c.mark := c.energyGaze Gaze.id.snd

lemma course (s) : Layer c.eye 1 (fun μ (y : Helm × ℝ) => μ y.1.1)
    (fun μ y => c.z (cabin μ y.1) y.2) (h₀, s) :=
  c.dive (c.zEye s) Gaze.id.fst.fst rfl (c.inside_z s)

lemma spikeEye (s) : c.Splash 1 c.spike s :=
  (c.course s).hamVel (c.energyEye.splash s) (c.runEye s).snd

lemma velEye (s) : c.Splash 1 c.vel s :=
  (c.lengthEye.splash s).smul (c.spikeEye s)

lemma momEye (s) : c.Splash 1 c.mom s :=
  (c.lengthEye.splash s).smul ((c.energyEye.splash s).moment (c.runEye s).snd)

structure Sails (a : Current) : Prop where
  even : EvenSheet a.g
  positive : 0 < c.ℓ a
  per : Periodic (c.run a) (2*π)
  rev (s) : c.run a (-s) = Rev2 (c.run a s)
  ode (s) : HasDerivAt (c.run a) (c.ℓ a • dyn a.g (c.mark a) (c.run a s)) s
  energy : ham a.g (c.mark a) (c.run a 0) = 0

/-- Holds for sheets in near families, at nearby settings. -/
abbrev Near (P : Current → Prop) :=
  ∀ᶠ y in locale c.eye h₀, P (cabin y.1 y.2)

lemma center_length : 0 < c.ℓ a₀ := by
  rw [c.echo0.length_eq]
  exact c.centerWater.solves.ell_pos

lemma sails : c.Near c.Sails := by
  have reach := ((Gaze.id.prod c.hit.gaze).prod (.const π)).maps
  rw [c.hit.center] at reach
  filter_upwards [tendsto_fst.eventually c.even, c.hit.solves,
    c.lengthEye.tends.eventually (lt_mem_nhds c.center_length), reach.eventually (c.pathEye π).2]
    with y he hz hp hl
  let a := cabin y.1 y.2
  have even : EvenSheet a.g := he _
  have ht : Returns (c.pump a (c.ℓ a)) (ic (c.seed a)) Rev2 π := by
    refine double_bounce Real.pi_pos RevRev ?_ (fun _ _ => rfl) hl
      ((fixed _).mpr rfl) ((fixed _).mpr (congrArg Prod.snd hz))
    intro t x
    change _ • dyn _ _ (Rev2 x) = -Rev2 (_ • _)
    rw [dyn_rev even, map_smul, smul_neg]
  exact ⟨even, hp, ht.per, ht.rev, fun s => (odeC_good _).hasDerivAt (ht.lives s),
    by rw [run, track_start]; exact congrArg Prod.fst hz⟩

namespace Sails

variable {c} {a : Current} (h : c.Sails a)
include h

lemma per_z : Periodic (c.z a) (2*π) := h.per.comp Prod.fst
lemma rev_z (s) : c.z a (-s) = R (c.z a s) := congrArg Prod.fst (h.rev s)

lemma per_spike : Periodic (c.spike a) (2*π) := h.per.comp _
lemma per_vel : Periodic (c.vel a) (2*π) := h.per_spike.comp (c.ℓ a • ·)
lemma per_mom : Periodic (c.mom a) (2*π) := by intro t; rw [mom, h.per t]; rfl

lemma rev_spike (s) : c.spike a (-s) = -Jrev (c.spike a s) := by
  rw [spike, h.rev, Kvel_rev h.even]; rfl

lemma rev_vel (s) : c.vel a (-s) = -Jrev (c.vel a s) := by
  rw [vel, h.rev_spike, vel, map_smul, smul_neg]

lemma null : c.mom a 0 ⬝ᵥ c.vel a 0 = 0 := by
  rw [mom, vel, spike, smul_dotProduct, dotProduct_smul,
    (div_eq_zero_iff.mp h.energy).resolve_right (by norm_num), smul_zero, smul_zero]

lemma zd (s) : HasDerivAt (c.z a) (stern (c.vel a s)) s := by
  rw [vel, map_smul]; exact dfirst (h.ode s)

lemma geo (s) :
    HasDerivAt (c.mom a) (raft (0, force a.g (c.z a s) (c.vel a s))) s := by
  rw [vel, force_smul]
  have hd := (raft.hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const _ (vec2 (-c.mark a) 1)).prodMk (dsecond (h.ode s)))).const_smul (c.ℓ a)
  rw [← map_smul, Prod.smul_mk, smul_zero] at hd
  exact hd

end Sails

lemma speed (a : Current) (s : ℝ) :
    c.vel a s = liftVel a.g (c.z a s) (c.mom a s) := (lift_smul ..).symm

lemma bow_mom (a : Current) (s : ℝ) :
    bow (c.mom a s) = c.ℓ a • vec2 (c.h.ε * a.p) 1 := by
  rw [mom, map_smul, P, bow_raft, mark, energy, neg_mul, neg_neg]

/-! ## Globalizing time regularity -/

section
open SmoothBranching.Extensions

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Cruise}
  {d : ℕ} {f : Current → ℝ → F}

lemma allTimes {P : Current → ℝ → Prop}
    (hp : c.Near (fun a => Periodic (P a) (2*π)))
    (h : ∀ s, ∀ᶠ z in locale c.eye (c.home, s), P (cabin z.1 z.2.1) z.2.2) :
    c.Near (fun a => ∀ s, P a s) :=
  global_clock hp h

lemma periodic_cd {g : ℝ → F} {t : ℝ} (hp : Periodic g t) (n : ℕ∞ω) :
    Periodic (ContDiffAt ℝ n g) t := by
  have one {s t : ℝ} (hp : Periodic g t) (hd : ContDiffAt ℝ n g (s+t)) :
      ContDiffAt ℝ n g s := by
    simpa only [Function.comp_def, hp _] using
      hd.comp s (f := fun x => x+t) (contDiffAt_id.add contDiffAt_const)
  exact fun s => propext ⟨one hp, fun h => one hp.neg (by simpa)⟩

lemma timeCd (h : ∀ s, c.Splash d f s) (hp : c.Near (fun a => Periodic (f a) (2*π)))
    {n : ℕ∞ω} (hn : n ≤ c.eye.ord d) :
    c.Near (fun a => ContDiff ℝ n (f a)) := by
  have ha : c.Near (fun a => ∀ s, ContDiffAt ℝ n (f a) s) :=
    allTimes (hp.mono fun _ h => periodic_cd h n) (fun s =>
      (h s).ev_cd.mono fun z hz => (hz.of_le hn).comp
        (f := fun u => (z.2.1, u)) _ (contDiffAt_const.prodMk contDiffAt_id))
  exact ha.mono fun _ h => contDiff_iff_contDiffAt.mpr h

lemma Near.base {P : Current → Prop} (h : c.Near P) :
    ∀ᶠ x in 𝓝 c.home, P (c.port x) :=
  transfer h

/-- Pitch germ. -/
lemma Near.thick {P : Current → Prop} (h : c.Near P) :
    c.Near (fun a => ∀ᶠ p in 𝓝 a.p, P (setPitch a p)) := by
  filter_upwards [h.eventually_snd] with z hz
  exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hz

end

/-! ## Fiber drift -/

def glide (a : Current) (s : ℝ) : Z :=
  ∫ t in (0:ℝ)..s, bow (c.vel a t)

def mean (a : Current) := (2*π)⁻¹ • c.glide a (2*π)
def tail (a : Current) (s : ℝ) := c.glide a s - s • c.mean a
def keel (a : Current) (s : ℝ) := raft (c.tail a s, c.z a s)
lemma keel_z (a : Current) (s : ℝ) : stern (c.keel a s) = c.z a s := stern_raft ..

lemma glideEye (s) : c.Splash 1 c.glide s :=
  primitive (s := c.eye) (x := (h₀, s))
    (g := fun μ y => bow (c.vel (cabin μ y.1.1) y.2)) Gaze.id.snd
    (fun t => ((c.velEye t).map bow).atop
      ((Gaze.id (x := ((h₀, s), t))).fst.fst.prod Gaze.id.snd) rfl)

lemma meanEye : c.Gauge 1 c.mean := by
  have i := Gaze.id (s := c.eye) (x := h₀) (d := 1)
  have hg := (c.glideEye (2*π)).atop (i.prod (.const (2*π))) rfl
  have hm := (Gaze.const ((2*π)⁻¹)).smul hg
  unfold Gauge mean
  exact hm

lemma keelEye (s) : c.Splash 1 c.keel s :=
  ((c.glideEye s).sub (Gaze.id.snd.smul (c.meanEye.splash s))).hull (c.zEye s)

structure Slides (a : Current) : Prop extends c.Sails a where
  cont : Continuous (c.vel a)

lemma slides : c.Near c.Slides :=
  (c.sails.and (timeCd c.velEye (c.sails.mono fun _ h => h.per_vel) (c.eye.one _))).mono
    fun _ h => ⟨h.1, h.2.continuous⟩

namespace Slides

variable {c} {a : Current} (h : c.Slides a)

include h

lemma contBow : Continuous (fun s => bow (c.vel a s)) :=
  bow.continuous.comp h.cont

lemma path (s) : HasDerivAt (c.keel a) (c.vel a s - raft (c.mean a, 0)) s := by
  have ht : HasDerivAt (c.tail a) (bow (c.vel a s) - c.mean a) s :=
    (primitive_deriv h.contBow s).sub (by simpa using (hasDerivAt_id' s).smul_const (c.mean a))
  have d := raft.hasFDerivAt.comp_hasDerivAt _ (ht.prodMk (h.toSails.zd s))
  nth_rw 1 [← raft_eta (c.vel a s)]
  rw [← map_sub, Prod.mk_sub_mk, sub_zero]
  exact d

lemma per_keel : Periodic (c.keel a) (2*π) := by
  intro s
  have m : (2*π) • c.mean a = c.glide a (2*π) := smul_inv_smul₀ (by positivity) _
  have g : c.glide a (s+2*π) = c.glide a (2*π) + c.glide a s := by
    rw [glide, ← intervalIntegral.integral_add_adjacent_intervals
      (h.contBow.intervalIntegrable _ (2*π)) (h.contBow.intervalIntegrable ..)]
    congr 1
    simpa only [glide, zero_add, h.per_vel _] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := s)
        (fun t => bow (c.vel a t)) (2*π)).symm
  rw [keel, h.per_z s, tail, g, add_smul, m, add_comm, add_sub_add_right_eq_sub]
  rfl

lemma rev_keel (s) : c.keel a (-s) = Jrev (c.keel a s) := by
  have g : c.glide a (-s) = -c.glide a s := by
    have eq := intervalIntegral.integral_comp_neg (a := s) (b := 0)
      (fun t => bow (c.vel a t))
    simp only [h.rev_vel, map_neg, bow_Jrev, neg_neg, neg_zero] at eq
    rw [glide, ← eq, intervalIntegral.integral_symm]
    rfl
  rw [keel, h.rev_z, keel, Jrev_raft, tail, g, neg_smul, neg_sub_neg,
    ← neg_sub]
  rfl

end Slides

lemma Echo.mean_eq {c} {x : Helm} (h : Echo c x) (hs : c.Slides (c.port x)) :
    c.mean (c.port x) 0 = c.ℓ (c.port x) := by
  let L : Z →L[ℝ] ℝ := .proj 0
  change L (c.mean _) = _
  rw [mean, map_smul, glide, ← L.intervalIntegral_comp_comm (hs.contBow.intervalIntegrable ..)]
  simp only [show ∀ s, L (bow (c.vel (c.port x) s)) = c.ℓ (c.port x) from h.velocity]
  rw [intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ (by positivity)]

end Cruise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Nav
