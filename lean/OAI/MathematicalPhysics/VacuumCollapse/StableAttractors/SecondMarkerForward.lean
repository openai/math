module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Marker.Capture -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Killing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IsHorizon -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Undisturbed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEEchoAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondELinear -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelConstraint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelHistory -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.BracketAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Twist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Steer.Voice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# A marker for forward PBH ([V] J5)

We design a marker **before** deforming the station. For any nearby enhanced
station using this marker (even at arbitrarily low amplitude), an unstable
vector giving an interior homothety is zero. This eliminates the need for
explicit eigenvalue twists.

* `black`: an interior homothety yields vanishing lab metric variation on
  the interior (`core`).
* `slots_zero`: this implies vanishing slot variation.
* `extinct`: interior data already suffice to detect unstable vectors.
* `Station.forward_marker`: the homothety test in aligned coordinates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal

section
namespace Marker.Forward
open StableAttractors.Extensions
open scoped Est Source.Config

open scoped Accelerate

open Set _root_.Filter Topology Cyl

variable {c : Source.Config}

/-! ## Geometry of the interior -/

def core (s : Station c) := {x | gap (s.H .inner) x < 0}

variable {s : Station c}

section
variable (g : s.Good)
include g

lemma core_open : IsOpen (core s) := (g.geo.horizon .inner).open_gap_neg

lemma tube_core {x} (hx : x ∈ core s) : x ∈ tube 1 :=
  g.inside_tube (le_of_lt hx)

def base (x : Pt) : Pt := X.cons (x 0) 0

lemma base_core (x : Pt) : base x ∈ core s :=
  (g.geo.horizon .inner).gap_axis _

lemma radial (x : Pt) (hx : x ∈ core s) :
    MapsTo (AffineMap.lineMap (base x) x) (Icc (0 : ℝ) 1) (core s) := by
  intro t ht
  have e : AffineMap.lineMap (base x) x t = X.cons (x 0) (t • X.tail x) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    conv_lhs => enter [1, 2, 1]; rw [← X.cons_tail x]
    rw [base, ← X.cons_sub, ← X.cons_smul, ← X.cons_add]
    simp
  rw [e]
  exact (g.geo.horizon .inner).gap_scale ht (X.cons_tail x ▸ hx)

lemma from_core {E : Type} [TopologicalSpace E] [T2Space E] {f : Pt → E} {c₀ : E}
    {x} (hx : gap (s.H .inner) x ≤ 0) (hf : ContinuousAt f x)
    (he : ∀ y ∈ core s, f y = c₀) : f x = c₀ :=
  tendsto_nhds_unique_of_frequently_eq hf tendsto_const_nhds
    (((g.geo.horizon _).frequently_gap_neg hx).mono fun y h => he y h.2)

end

/-! ## Homothety elimination in lab variables -/

variable [c.Ready] {U : Set (X 3)} {B : ℝ}

open ER Aug

local notation "p" => s.orbit

/-- Continue the unstable vector (lab variables). -/
def u (b : s.U) := (p).continued b

lemma run (g : s.Good) (b : s.U) : (p).IsRun 0 (u b) := g.host.dynamics.continued b

/-- Marker hypotheses are satisfied for every unstable vector. -/
lemma capture (h : Access s B U) (b : s.U) :
    ∃ D, Capture s D (u b) 0 U := by
  obtain ⟨D, d, -⟩ := h.good.exists_deck
  refine ⟨D, d, (run h.good b).lin.reg, fun t => ⟨Iio (t+1), fun t => Real.exp (-s.v.κ*t),
    Iio_mem_nhds (lt_add_one _), ?_⟩, h.patch, h.lit d⟩
  rw [send, zero_smul]
  exact d.continued_clear b _

lemma met_reg (g : s.Good) : COn c.W (p).g (tube 1) :=
  g.inner.lower (by budget c [])

lemma var_reg (g : s.Good) (b : s.U) : COn c.W (u b).g (tube 1) :=
  fun _ hx => (run g b).lin.reg.g _ (g.lab_univ.ge hx)

/-! ### Remove the rate by reading the marker -/

lemma action_congr {V W : VecF} {x} (e : V =ᶠ[𝓝 x] W) (g : TenF) (a : ℝ) :
    action g V a x = action g W a x := by
  have d : grad4 V x = grad4 W x := funext fun i => pd_congr i e
  simp only [action, Pi.add_apply, JPhys, Frozen.J, e.eq_of_nhds, d]

/-- Interior homothety in lab variables. -/
def Represents (b : s.U) (V : VecF) (a : ℝ) :=
  COn ⊤ V (core s) ∧ EqOn (u b).g (action (p).g V a) (core s)

/-- Obtain a representative also sufficiently regular up to the ray. -/
lemma extend (g : s.Good) {b : s.U} {V a} (hv : Represents b V a) :
    ∃ V', Represents b V' a ∧ COn (depth c+1 : ℕ) V' (tube 1) := by
  -- Subtract the rate term. The remaining strain is regular on the tube.
  have room : ((depth c+1 : ℕ) : ℕ∞) + 1 + 1 ≤ c.W := by budget c [] [depth]
  let h := (u b).g - (2*a) • (p).g
  have m (x) (hx : x ∈ tube 1) :=
    physical_metricAt (met_reg g x hx)
      (g.bg.desk.temporal x hx).lorentz.det (ell_cAt .inner _)
  have r (x) (hx : x ∈ tube 1) : CAt c.W (tensor (physical (ell .inner) h)) x := by
    have ch : CAt c.W h x := (var_reg g b x hx).sub (contDiffAt_const.smul (met_reg g x hx))
    exact (physical_cAt ch (ell_cAt .inner _)).unpack
  have e : EqOn (tensor (physical (ell .inner) h))
      (lie V (tensor (physical (ell .inner) (p).g))) (core s) := by
    intro x hx
    rw [← JPhys_eq_lie ((met_reg g x (tube_core g hx)).lower (le_add_self.trans room))
      (ell_cAt _ _)]
    have : h x = JPhys (ell .inner) (p).g V x := by
      dsimp only [h, Pi.sub_apply]
      rw [hv.2 hx, action, Pi.add_apply, add_sub_cancel_right]
      rfl
    unfold tensor physical
    rw [this]

  -- Integrate from the axis.
  obtain ⟨W, cw, e⟩ := Killing.extend (core_open g)
    (fun _ hx => tube_core g hx) (r := base) (fun _ _ => by unfold base; est)
    (fun _ _ => base_core g _)
    (fun _ hx _ ht => (tube_convex _).lineMap_mem (tube_core g (base_core g _)) hx ht)
    (radial g) (fun x hx => (m x hx).lower room)
    (fun x hx => (r x hx).lower (le_self_add.trans room)) (hv.1.lower le_top) e
  have j {x} (hx : x ∈ core s) : W =ᶠ[𝓝 x] V :=
    ((core_open g).eventually_mem hx).mono fun _ hx => e hx
  exact ⟨W, ⟨fun _ hx => (hv.1 _ hx).congr (j hx),
    fun _ hx => (hv.2 hx).trans (action_congr (j hx).symm _ _)⟩, cw⟩

lemma remove_rate (h : Access s B U) {b : s.U} {V a} (hv : Represents b V a) :
    ∃ W : VecF, COn 100 W (tube 1) ∧ EqOn (u b).g (JPhys scale (p).g W) (core s) := by
  obtain ⟨W, ⟨cw, e⟩, r⟩ := extend h.good hv
  obtain ⟨_, cap⟩ := capture h b
  have z : a = 0 := by
    refine cap.rate (t := 0) (V := W) ⟨r _ (h.good.ray_tube _), fun y hy => ?_⟩
    evt [h.room 0 y hy] with m
    have t := (m.safe h.good).inside
    exact ⟨cw _ t, ((core_open h.good).eventually_mem t).mono fun _ hy => e hy⟩
  rw [z, action, mul_zero, zero_smul, add_zero] at e
  exact ⟨W, r.lower (by budget c [] [depth]), e⟩

/-!
### Gauge decay

The remaining representation is Lie. Applying linearized gauge picks up
only data in the interior (including the full echo train of the feedback
region), so the continued constraint gives `x_wave`. Hence the variation
decays along every interior echo train. By spectral non-decay, the metric
variation is black (vanishes in the interior).
-/

lemma linC_congr (g : s.Good) {y z : TenF} (hy : COn 1 y (tube 1)) (hz : COn 1 z (tube 1))
    (e : EqOn y z (core s)) :
    EqOn ((p).law.linC (p).g y) ((p).law.linC (p).g z) (core s) := by
  intro x hx
  have t := tube_core g hx
  refine g.bg.desk.linC_congr t (hy x t) (hz x t)
    (mem_nhdsWithin_of_mem_nhds (((core_open g).eventually_mem hx).mono fun _ hy => e hy)) ?_
  rintro _ ⟨m, w, hw, rfl⟩ _
  refine e ?_
  rw [core, mem_ofPred, (gap_periodic (g.geo.horPeriodic _)).int_mul m]
  exact hw.2.1

/-- By linearized gauge, a field accounting for the variation solves X. -/
lemma x_wave (g : s.Good) {b : s.U} {V : VecF} (r : COn 100 V (tube 1))
    (e : EqOn (u b).g (JPhys scale (p).g V) (core s)) (x)
    (hx : gap (s.H .inner) x ≤ 0) : (p).law.xF (p).g V x = 0 := by
  let j := (p).law.J (p).g V
  let f := (p).law.linC (p).g j
  have d := g.bg.desk
  have v : j = JPhys scale (p).g V := d.J_eq V
  rw [← v] at e
  have t := g.inside_tube hx
  have hj : COn 1 j (tube 1) := d.reg_J (by decide) (r.lower (by decide))
  have hf : CAt 0 f x := d.reg_linC (by decide) hj x t
  have h : f x = 0 := from_core g hx hf.continuousAt fun _ hy =>
    (linC_congr g hj ((var_reg g b).lower (by budget c [])) e.symm hy).trans
      (g.continued_linC b (tube_core g hy))
  refine (d.x_eq (by decide) (r.lower (by decide)) t).trans ?_
  change xRaise _ f x = _
  funext i
  simp [xRaise, h, Raw.mv]

def echo (s : Station c) (n : ℕ) (x : Pt) := x + X.cons (n*s.L) 0

def see (s : Station c) (x : Pt) : Pt × (Fin 4 → Pt) →L[ℝ] Ten ℝ :=
  (IsLinearMap.mk' _ (J_linear s.orbit.g x)).toContinuousLinearMap

omit [c.Ready] in
lemma on_echo (g : s.Good) (V : VecF) (x) (n) :
    JPhys scale (p).g V (echo s n x) =
      see s x (V (echo s n x), grad4 V (echo s n x)) := by
  have hp : Function.Periodic (p).g (X.cons (n*s.L) 0) := g.solves.periodic.g.nat_mul n
  have a : grad4 (p).g (echo s n x) = grad4 (p).g x := funext fun i => hp.pd i x
  have b : grad4 scale (echo s n x) = grad4 scale x := by funext i; rw [scale_mark, scale_mark]
  change Raw.J ((p).g (echo s n x)) _ (grad4 scale (echo s n x)) _ _ = _
  rw [a, b, echo, hp]
  rfl

/-- Metric decay on each interior future echo train. -/
lemma decay (h : Access s B U) (he : s.Enhanced) {b : s.U} {V a} (hv : Represents b V a)
    {x} (hx : x ∈ core s) : Tendsto (fun n => (u b).g (echo s n x)) atTop (𝓝 0) := by
  obtain ⟨W, r, e⟩ := remove_rate h hv
  obtain ⟨w, j⟩ := h.good.bg.x_echo he r (x_wave h.good r e) (x := x) (le_of_lt hx)
  change Tendsto (fun n => W (echo s n x)) atTop (𝓝 0) at w
  have j : Tendsto (fun n => grad4 W (echo s n x)) atTop (𝓝 0) := tendsto_pi_nhds.mpr j
  have hw := ((see s x).continuous.tendsto (0, 0)).comp (w.prodMk_nhds j)
  rw [← Prod.zero_eq_mk, map_zero] at hw
  refine hw.congr fun n => ?_
  have hy : echo s n x ∈ core s := by
    rw [core, mem_ofPred, echo, (gap_periodic (h.good.geo.horPeriodic _)).nat_mul n]; exact hx
  exact ((e hy).trans (on_echo h.good W x n)).symm

lemma echo_eq (g : s.Good) (b : s.U) (n : ℕ) :
    (p).Same univ ((u b).shift (n*s.L)) (u (((p).act ^ n) b)) := by
  have k := g.host.dynamics.continued_echo b n
  rw [Int.cast_natCast, zpow_natCast] at k
  exact k

/-- No decay observable in an unstable orbit. -/
lemma observe (g : s.Good) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : s.U →ₗ[ℝ] E) {b}
    (h : Tendsto (fun n : ℕ => L (((p).act ^ n) b)) atTop (𝓝 0)) : L b = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun F =>
    g.host.dynamics.observe (F.toLinearMap.comp L) b ?_
  have j := F.continuous.tendsto 0
  rw [map_zero] at j
  exact j.comp h

def Black (b : s.U) := EqOn (u b).g 0 (core s)

lemma black (h : Access s B U) (he : s.Enhanced) {b : s.U} {V a}
    (hv : Represents b V a) : Black b := by
  intro x hx
  have m := h.good.lab_univ.ge (tube_core h.good hx)
  have d := h.good.host.dynamics
  let L : s.U →ₗ[ℝ] _ := {
    toFun b := (u b).g x
    map_add' a b := (d.continued_add a b).g m
    map_smul' a b := (d.continued_smul a b).g m }
  exact observe h.good L ((decay h he hv hx).congr fun n => (echo_eq h.good b n).g m)

omit [c.Ready] in
lemma dark (h : Access s B U) {b : s.U} (hb : Black b) (t) : Dark s (u b) U t :=
  fun z hz => (h.room t z hz).mono fun m =>
    ((core_open h.good).eventually_mem (m.safe h.good).inside).mono fun _ hy => hb hy

/-! ## The slot remainder

Going forward, we only need the blackness condition; the rest of
`Represents` plays no role here. -/

open Source

variable {b : s.U}

lemma jet_zero (g : s.Good) (h : Black b) (t) :
    tape c.arity (u b).g ((p).ray t) = 0 := by
  have hc := (var_reg g b _ (g.ray_tube t)).tape (l := 0) c.arity
    (by simpa using le_self_add.trans c.arity_one_W)
  refine from_core g (g.gap_ray t).le hc.continuousAt fun y m =>
    (tape_congr ((core_open g).eventually_mem m |>.mono fun _ hy => h hy)).trans tape_zero

/-- With metric jets zero throughout the ray, the slot variation evolves in
isolation. -/
lemma motion (g : s.Good) (h : Black b) (t) :
    HasDerivAt (u b).slots
      (linVelocity (p).par.base (p).g 0 (p).rates 0 t ((p).slots t) ((u b).slots t)) t := by
  refine ((run g b).lin.slots t trivial).congr_deriv ?_
  change linVelocity (p).par.base (p).g (u b).g (p).rates 0 _ _ _ = _
  have hb := g.host.usable t
  have hr := (var_reg g b _ (g.ray_tube t)).lower c.arity_one_W
  have zero : tape c.arity (0 : TenF) ((p).ray t) = 0 := tape_zero
  rw [linVelocity_eq hb hr, linVelocity_eq (dg := 0) hb contDiffAt_const,
    Play.event_ray, zero, jet_zero g h]

/-- No nontrivial decay for an observation of the slot variation, sampled on any
future echo train. -/
lemma silent (g : s.Good) (b : s.U) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (d : Tendsto f atTop (𝓝 0)) (t) (L : Slots c →ₗ[ℝ] E)
    (e : ∀ n : ℕ, f (t+n*s.L) = L ((u b).slots (t+n*s.L))) :
    f t = 0 := by
  have time : Tendsto (fun n : ℕ => t+n*s.L) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const g.pos)
  let read : s.U →ₗ[ℝ] _ := {
    toFun b := (u b).slots t
    map_add' a b := (g.host.dynamics.continued_add a b).slots (mem_univ _)
    map_smul' a b := (g.host.dynamics.continued_smul a b).slots (mem_univ _) }
  have j := e 0
  rw [Nat.cast_zero, zero_mul, add_zero] at j
  exact j.trans (observe g (L.comp read)
    ((d.comp time).congr fun n => (e n).trans (congrArg L ((echo_eq g b n).slots (mem_univ t)))))

/-! ### Frame slots -/

/-- The frame variation in action coordinates. -/
def board (b : s.U) (t : ℝ) := (s.frame t).action ((u b).slots t).1

def mat (s : Station c) (t : ℝ) := (s.frame t).coeff (s.G .inner) s.v t

lemma temporal (g : s.Good) (t : ℝ) :
    TemporalAt (c.N + 2) (s.G .inner) ((s.frame t).1.event t) := by
  have h := g.host.usable t
  exact tensor_temporalAt (h.reg.lower (by budget c [])) h.temporal

lemma board_deriv (g : s.Good) (h : Black b) (t : ℝ) :
    HasDerivAt (board b) (mat s t (board b t) - target c 0) t := by
  let w := fun t => ((u b).slots t).1
  apply hasDerivAt_action (dz := w) (g.frame_valid t) g.source.large (temporal g t) (g.frame_ode t)
  have j := linVelocity_hasDerivAt (g.host.usable t) (dg := 0) contDiffAt_const 0 ((u b).slots t)
  exact (motion g h t).fst_val.congr_deriv j.fst_val.deriv.symm

/-- A frame coordinate with decay must vanish. -/
lemma kill_decay (g : s.Good) (r : Row c) (d : Tendsto (fun t => r.get (board b t)) atTop (𝓝 0))
    (t) : r.get (board b t) = 0 := by
  let L := r.getL.toLinearMap.comp <| (g.frame_valid t).frameIso.toLinearMap.comp <|
    LinearMap.fst ℝ (Frame c) (Voices c)
  refine silent g b d t L fun n => ?_
  have e := g.frame_periodic.nsmul n t
  rw [nsmul_eq_mul] at e
  rw [board, e, ← (g.frame_valid t).frameIso_apply]
  rfl

lemma exp_decay {r : ℝ} (h : r < 0) :
    Tendsto (fun t => Real.exp (r*t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg h)

lemma scalar_decay {f : ℝ → ℝ} {r : ℝ} (d : Twist.homog r f) (h : r < 0) :
    Tendsto f atTop (𝓝 0) := by
  have k := (exp_decay h).mul_const (f 0)
  rw [zero_mul] at k
  exact k.congr fun t => (d.eq t).symm

/-- No pose variation at nonnegative rate: read the marker. -/
lemma pinned (h : Access s B U) (hb : Black b) (i : Key c) (hi : 0 ≤ i.rate s.v)
    (t) : (board b t).1 i = 0 := by
  obtain ⟨_, cap⟩ := capture h b
  exact cap.pose_test (dark h hb t) i hi

/-- Also extinguish negative-rate rows.

Triangular induction from `board_deriv` reduces the problem to killing a
row undergoing pure scalar evolution; negative rate would yield decay. -/
lemma extinguish (h : Access s B U) (hb : Black b) :
    ∀ r : Row c, r.rate s.v ≠ 0 → ∀ t, r.get (board b t) = 0 := by
  have g := h.good
  have m (t) : ∃ P, FrameMatrix s.v P (mat s t) :=
    ⟨_, (Frame.aligned (g.frame_valid t) s.v (temporal g t)).matrix g.source.large⟩
  refine g.source.nonneutral m (board_deriv g hb) ?_
  intro r hr d
  rcases lt_or_ge (r.rate s.v) 0 with n | n
  · exact kill_decay g r (scalar_decay d n)
  cases r with
  | none => exact (hr rfl).elim
  | some i => exact pinned h hb i n

lemma frame_zero (h : Access s B U) (hb : Black b) (t) : ((u b).slots t).1 = 0 := by
  have pose (t) : ((u b).slots t).1.1 = 0 := by
    have v : (s.frame t).1.Valid := h.good.frame_valid t
    apply v.iso.injective
    rw [map_zero, v.iso_apply]
    funext i
    rcases lt_or_ge (i.rate s.v) 0 with n | n
    · exact extinguish h hb (some i) n.ne t
    · exact pinned h hb i n t
  obtain ⟨_, cap⟩ := capture h b
  exact Prod.ext (pose t) (cap.angle_test (dark h hb t) pose)

/-! ### Remaining slots

Without metric or frame variation, the remaining slot variation obeys
the homogeneous voice equation. Thus it decays; hence is zero. -/

lemma voice (h : Access s B U) (hb : Black b) (t) :
    HasDerivAt (fun t => ((u b).slots t).2)
      (voiceA (p).par.base (p).g s.v s.frame t ((u b).slots t).2) t := by
  have e := motion h.good hb t
  rw [show (u b).slots t = (0, ((u b).slots t).2) from Prod.ext (frame_zero h hb t) rfl,
    linVelocity_voice ((h.good.host.usable t).of_le le_self_add)] at e
  exact e.snd_val

lemma voices_leave (h : Access s B U) (hb : Black b) :
    Tendsto (fun t => ((u b).slots t).2) atTop (𝓝 0) := by
  obtain ⟨ct, δ, hδ, C, d⟩ := Steer.Voice.voiceStable h.good
  let w := fun t => ((u b).slots t).2
  let A := voiceA (p).par.base (p).g s.v s.frame
  have k := (exp_decay (neg_neg_of_pos hδ)).const_mul C
  rw [mul_zero] at k
  have l : Tendsto (Ode.prop A 0) atTop (𝓝 0) := squeeze_zero_norm'
    ((eventually_ge_atTop 0).mono fun t ht => by simpa using d 0 t ht) k
  have j := l.eval_const (w 0)
  rw [zero_apply] at j
  refine j.congr fun t => ?_
  have hc : Ode.Coeff A 0 t := fun _ _ => (contDiff_zero.mpr ct).contDiffAt
  exact (hc.eq_prop_apply (f := w) (fun r _ => (voice h hb r).hasDerivWithinAt)).symm

lemma slots_zero (h : Access s B U) (hb : Black b) : (u b).slots = 0 := by
  funext t
  exact Prod.ext (frame_zero h hb t) (silent h.good b (voices_leave h hb) t
    (LinearMap.snd ℝ _ _) (fun _ => rfl))

/-! ## Interior state -/

/-- The interior in aligned coordinates. -/
def hall (s : Station c) := s.orbit.phi ⁻¹' core s

lemma hall_sub (g : s.Good) : hall s ⊆ (p).D := by
  intro y hy
  have m := g.solves.charts.mem_domain.mp
    (g.domain.symm ▸ tube_core g (x := (p).phi y) hy)
  rwa [g.solves.charts.psi_phi] at m

lemma tail_zero (h : Access s B U) (hb : Black b) {y} (hy : y ∈ hall s) :
    (p).linTail 0 (u b) y = 0 := by
  have z (t) : (u b).g ((p).ray t) = 0 := congrFun (jet_zero h.good hb t) ⟨[], by simp⟩
  exact ((p).linTail_fixed 0 (slots_zero h hb) (z _)).trans (hb hy)

/-- Now apply the interior detection property `take_zero`. -/
lemma extinct (h : Access s B U) (hb : Black b) : b = 0 := by
  have g := h.good
  have d := g.host.dynamics
  let D := {y | X.cons 0 y ∈ hall s}
  have a : Snap.Agree D ((p).linSnap 0 (u b) 0) 0 := by
    refine ⟨congrFun (slots_zero h hb) 0, fun y hy => ?_⟩
    have e : (p).linTail 0 (u b) =ᶠ[𝓝 (X.cons 0 y)] 0 :=
      ((g.solves.charts.phi_reg _).continuousAt.eventually ((core_open g).eventually_mem hy)).mono
        fun _ hy => tail_zero h hb hy
    exact Prod.ext e.eq_of_nhds ((pd_congr 0 e).trans (pd_const _ _))
  have r := d.continued_state b 0
  rw [Int.cast_zero, zero_mul, zpow_zero] at r
  have m : (p).Holds (work c) 0 ((p).linSnap 0 (u b) 0).ofReal b.val.val :=
    r ▸ g.host.stage.holds_encode (by unfold work; omega) ((run g b).has 0)
  have sD : D ⊆ (p).slice 0 := fun _ hy => hall_sub g hy
  exact (d.left b).symm.trans (g.take_zero _ ((m.agree.symm.mono sD).trans (Snap.agree_real.mpr a)))

/-- The test in aligned coordinates. -/
theorem unique (h : Access s B U) (he : s.Enhanced) (b : s.U) (V : VecF) (a : ℝ) :
    let D := {x | gap (s.H .inner) ((p).phi x) < 0}
    COn ⊤ V D →
    (∀ x ∈ D, s.unstableField b x = action (p).pull V a x) →
    b = 0 := by
  intro _ r e
  obtain ⟨_, cap⟩ := capture h b
  have c := h.good.solves.charts
  have m {x} (hx : x ∈ core s) : (p).psi x ∈ hall s := by
    change (p).phi ((p).psi x) ∈ core s
    rwa [c.phi_psi]
  refine extinct h (black h he (V := Marker.lab s (u b) V) (a := a)
    ⟨fun _ hx => cap.lab_reg (r _ (m hx)), fun x hx => ?_⟩)
  have d := m hx
  have t := cap.lab_action (hall_sub h.good d) ((r _ d).lower le_top) a (e _ d)
  rwa [c.phi_psi] at t

end Marker.Forward
end

-- end internal

public section

namespace Station

open Cyl ER

variable {c : Source.Config}

/-- Interior homothety test. For a good station,
`D` is the interior in aligned coordinates; `pull` the rescaled metric;
`JPhys` Lie action for the physical metric, expressed on the same rescaled
level. No unstable vector other than zero is of Lie-plus-scaling form,
even restricting attention just to `D`. -/
@[expose] def NoHomothety (s : Station c) : Prop :=
  let D := {x | gap (s.H .inner) (s.orbit.phi x) < 0}
  ∀ (b : s.U) (v : VecF) (a : ℝ),
    COn ⊤ v D →
    (∀ x ∈ D, s.unstableField b x =
      JPhys (fun y => -y 0) s.orbit.pull v x + (2 * a) • s.orbit.pull x) →
    b = 0

/-- Plant one marker at `S` that ensures `NoHomothety` for all
nearby enhanced good, same-period stations using any nonzero multiple of it (plus
other profile supported in `K`). -/
theorem forward_marker [c.Ready] {S : Station c} (h : S.Good) {K : Set (X 3)}
    (hc : IsCompact K) (hk : ∀ x ∈ K, X.tail x ≠ 0) :
    ∃ φ : Source.Profile, Source.Valid φ ∧
      ∃ r > 0, ∀ T : Station c, T.Good → T.Enhanced → T.L = S.L →
        soft r S T → ∀ a : ℝ, a ≠ 0 → tsupport (T.profile - a • φ) ⊆ K →
        T.NoHomothety := /-impl-/ by
  obtain ⟨φ, v, r, hr, m⟩ := Marker.marker h zero_lt_two hc hk
  refine ⟨φ, v, r, hr, fun T g e l d a ha hs => ?_⟩
  obtain ⟨_, t⟩ := m T g l d a ha hs
  exact fun b V a => Marker.Forward.unique t e b V a

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
