module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.Shell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.Short
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.SignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.CylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signals
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldCrossing
import Mathlib.Analysis.Calculus.FDeriv.Extend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd

/-!
# Two contributions to one arrival

We develop the momentum-arc estimates to be used in each chamber.
First, compatibility with the bicharacteristic formulation (spatial
phase space). Then the estimates from compact sets on windows. This
already gives bounds on short E transits (`shortAPI`).

Then consider a `Mission`: workspace, geometry and estimates, for one
of our emitters. We prove cost estimates for the whole flight,
including end effects, under geometric transit hypotheses (see Ao1):
* On an `Inbound` bounded-duration segment in I, the (scaled)
  emission cost is comparable with rim frequency. Here we get to use
  `entry` with the emitter and photon trajectories, since the emitter
  stays away from the rim. See `cost_I`.
* `cost_switch`: comparison at the rim. This and short E cost give
  control up to a seam n if it is within bounded duration of the rim.
* Finally, on a `Bridge`, i.e. with also the needed geometry for
  traveling through E to a fixed final seam m, we are able to use the
  long-transit gain estimate; the fee estimate for the final leg takes
  care of the actual reception. See `Mission.cost`.
* Obtain those geometric hypotheses by tracking any first-flight ray
  through the chambers. See `Mission.bridges` (crossing, delay).
* Pass to the readings for sky and observers. See `Full.readings` (full visibility;
  for the comparison case the application is separate but we use the
  very same Mission analysis, now with a trivial tariff).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

namespace Momentum

/-! ## Full and reduced phases -/

open Bichar hiding vel mom

variable {G : Mat 4 4} {g : Met} {x p : V 4} {q : V 3}

lemma Light.wav (h : Light G p) : Wav G p :=
  ⟨h.null, neg_pos.mp h.pos⟩

lemma wav_light (h : Sliced G) (hq : q ≠ 0) : Light G (wav G q) := by
  have w := wav_spec h hq
  refine ⟨⟨h, w.ne, ?_⟩, w.null⟩
  rw [u, raise_wav h hq, ← neg_smul]
  exact (tang_causal h hq).smul (neg_pos.mpr (aff_neg h hq)).le

lemma vel_wav (h : Sliced G) (hq : q ≠ 0) : vel G (wav G q) = tang G q := by
  change (-aff G q)⁻¹ • (-(G⁻¹ *ᵥ wav G q)) = _
  rw [raise_wav h hq, ← neg_smul, inv_smul_smul₀ (neg_pos.mpr (aff_neg h hq)).ne']

lemma rate_wav (h : Bichar.Regular g x) (hq : q ≠ 0) :
    rate g x (wav (g x) q) = pushCov g x q := by
  funext i
  have eq := pushCov_dot h hq (Pi.single i 1)
  rw [dotProduct_single_one, hamVar] at eq
  rw [eq]
  simp only [rate, vel_wav h.sliced hq, pd,
    show u (g x) (wav (g x) q) 0 = -aff (g x) q from rfl]
  rarith

def lift (g : Met) (s : ℝ) (e : Phase) : State :=
  (tx s e.1, cov g s e)

def phase (z : State) : Phase :=
  (sp z.1, sp z.2)

variable {s t : ℝ} {e : Phase}

lemma lives_deriv (h : Lives g s e t) :
    HasDerivAt (fun t => lift g t (ray g s e t)) (rhs g (lift g t (ray g s e t))) t := by
  obtain ⟨reg, ne⟩ := h.finish
  simp only [rhs, lift, cov, rate_wav reg ne, vel_wav reg.sliced ne]
  exact h.base_deriv.prodMk h.deriv_cov

lemma nullArc_lift (h : Lives g s e t) :
    NullArc g (fun t => lift g t (ray g s e t)) (uIcc s t) := by
  have l u (hu : u ∈ uIcc s t) :=
    wav_light (h.sub hu).finish.1.sliced (h.sub hu).finish.2
  exact ⟨⟨fun _ hu => (l _ hu).toShell, fun _ _ => rfl,
    fun _ hu => (lives_deriv (h.sub hu)).continuousAt.continuousWithinAt,
    fun _ hu => lives_deriv (h.sub (interior_subset hu))⟩, l⟩

private lemma endpoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f v : ℝ → E} (hst : s < t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ r ∈ Ioo s t, HasDerivAt f (v r) r) (hv : ContinuousOn v (Icc s t))
    {r} (hr : r ∈ Icc s t) :
    HasDerivWithinAt f (v r) (Icc s t) r := by
  have cl := closure_Ioo hst.ne
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← cl]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun _ hr => (hd _ hr).differentiableAt.differentiableWithinAt) (convex_Ioo ..) isOpen_Ioo
  · rw [cl]
    exact fun _ hr => (hc _ hr).mono Ioo_subset_Icc_self
  · have ct := (hv _ hr).mono Ioo_subset_Icc_self
    refine ((ContinuousLinearMap.toSpanSingletonCLE).continuous.tendsto _ |>.comp
      ct).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (hd u hu).hasFDerivAt.fderiv.symm

lemma field_phase (reg : Bichar.Regular g x) (h : Light (g x) p) :
    phase (rhs g (x, p)) = field g (x 0, phase (x, p)) := by
  simp only [phase, rhs, field, tx_sp]
  nth_rw 1 [h.wav.eq h.sliced]
  nth_rw 2 [h.wav.eq h.sliced]
  rw [vel_wav h.sliced h.sp_ne, rate_wav reg h.sp_ne, sp_tang, sp_pushCov]

lemma Arc.phase_base {z : ℝ → State} {I : Set ℝ} (h : Arc g z I) (ht : t ∈ I) :
    tx t (phase (z t)).1 = (z t).1 := by
  simpa only [phase, h.time t ht] using tx_sp (z t).1

lemma NullArc.through {z : ℝ → State} (h : NullArc g z (Icc s t)) (hst : s < t)
    (reg : ∀ y, Bichar.Regular g y)
    {U} (hm : ∀ r ∈ Icc s t, (z r).1 ∈ U) :
    Through g U s (phase (z s)) t ∧ ray g s (phase (z s)) t = phase (z t) := by
  refine followsThrough (c := fun r => phase (z r)) ?_ rfl ?_ <;> rw [uIcc_of_le hst.le]
  · have dom (r) (hr : r ∈ Icc s t) : (r, phase (z r)) ∈ domain g :=
      ⟨reg _, (h.light _ hr).sp_ne⟩
    have ct : ContinuousOn (fun r => phase (z r)) (Icc s t) :=
      h.cont.fst.sp.prodMk h.cont.snd.sp
    refine fun r hr => ⟨dom r hr, endpoint (v := fun r => field g (r, phase (z r)))
      hst ct ?_ ?_ hr⟩
    · intro r hr
      have int : r ∈ interior (Icc s t) := by rwa [interior_Icc]
      have hs := Ioo_subset_Icc_self hr
      have eq := field_phase (reg _) (h.light r hs)
      rw [h.time r hs] at eq
      rw [← eq]
      exact (h.deriv_position int).sp.prodMk (h.deriv_momentum int).sp
    · exact fun r hr => (cd1_field (dom r hr)).continuousAt.comp_continuousWithinAt
        (f := fun r => (r, phase (z r))) (continuousWithinAt_id.prodMk (ct r hr))
  · intro r hr
    rw [h.phase_base hr]
    exact hm r hr

/-! ## Windows to uniform bounds -/

def slab (K : Set (V 3)) (T : ℝ) : Set (V 4) :=
  {x | x 0 ∈ uIcc 0 T ∧ sp x ∈ K}

def slice (K : Set (V 3)) (t : ℝ) : Set (V 4) :=
  {x | x 0 = t ∧ sp x ∈ K}

variable {K : Set (V 3)} {T r lo hi δ C : ℝ}

lemma compact_slab (h : IsCompact K) : IsCompact (slab K T) := by
  have eq : slab K T = txCLE 3 '' (uIcc 0 T ×ˢ K) := by
    ext x
    constructor
    · exact fun hx => ⟨(x 0, sp x), hx, tx_sp x⟩
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      exact ⟨ht, by change sp (tx t y) ∈ _; rwa [sp_tx]⟩
  rw [eq]
  exact (isCompact_uIcc.prod h).image (txCLE 3).continuous

lemma Bounds.slab_slice (h : Bounds (window g (tx s 0) r) (slab K T) lo hi δ C)
    (hr : 0 < r) (ht : t - s ∈ uIcc 0 T) :
    Bounds g (slice K t) lo hi δ C := by
  apply h.of_window hr
  intro x hx
  exact ⟨x - tx s 0,
    ⟨by rwa [Pi.sub_apply, tx_zero, hx.1], by rw [sp_sub, sp_tx, sub_zero]; exact hx.2⟩,
    sub_add_cancel ..⟩

def idx (T s : ℝ) : ℕ := ⌊s / T⌋₊

lemma idx_tendsto (h : 0 < T) : Tendsto (idx T) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const h)

lemma idx_interval (h : 0 < T) (hs : 0 ≤ s) :
    idx T s * T ≤ s ∧ s < (idx T s + 1 : ℝ) * T :=
  ⟨(le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hs h.le)),
    (div_lt_iff₀ h).mp (Nat.lt_floor_add_one _)⟩

lemma idx_slab (h : 0 < T) (hs : 0 ≤ s) :
    s - idx T s * T ∈ uIcc 0 T :=
  let hx := idx_interval h hs
  Icc_subset_uIcc ⟨sub_nonneg.mpr hx.1, by rarith [hx.2]⟩

/-! ## I: compactness of updates -/

variable {profile : Emitter.Profile}
  {station : Emitter.Station profile}

private lemma sliced_limit {Gi : ℕ → Mat 4 4} (ht : Tendsto Gi atTop (𝓝 G))
    (hs : ∀ i, Sliced (Gi i)) (sy : G.IsSymm) (d : G.det ≠ 0)
    (temporal : ∀ v, bil G v v ≤ 0 → v 0 = 0 → v = 0) : Sliced G := by
  let v := G⁻¹ *ᵥ Pi.single 0 1
  have mul : G *ᵥ v = Pi.single 0 1 := mulVec_inv_mulVec₀ d _
  have eq : bil G v v = v 0 := by rw [bil, mul, dotProduct_single_one]
  have le : v 0 ≤ 0 := by
    refine le_of_tendsto (tendsto_pi_nhds.mp ((ht.matrix_inv d).matrix_mulVec
      (tendsto_const_nhds (x := Pi.single 0 1))) 0) (Eventually.of_forall fun i => ?_)
    simpa only [bil, single_one_dotProduct] using (hs i).bil_neg_single.le
  have neg : v 0 < 0 := lt_of_le_of_ne le fun h => by
    rw [temporal v (eq.trans_le le) h, Matrix.mulVec_zero] at mul
    simpa using congrFun mul 0
  have ker : SpacelikeKer G (Pi.single 0 1) := by
    intro w hw hn
    rw [single_one_dotProduct] at hw
    exact lt_of_not_ge fun h => hn (temporal w h hw)
  exact sliced_iff_spacelikeKer.mpr ⟨ker.lorentz sy ⟨v, eq.trans_lt neg⟩, ker⟩

lemma contracting {wind} (disk : profile.D = World.disk)
    (eng : Emitter.EngineI profile g wind)
    (sl : ∀ x ∈ World.iCoords, Sliced (g x)) :
    ∀ lo hi δ, 0 < lo → 0 < δ →
    ∃ C > 0, ∀ᶠ a in atTop, Bounds g (slice World.disk a) lo hi δ C := by
  obtain ⟨st, good, -⟩ := eng
  rw [← disk]
  intro lo hi δ l d
  have conv (y) (hy : y ∈ slab profile.D profile.P) :
      Coord.TendsMetricAt 2 atTop (st.window g) st.g y := tx_sp y ▸ good.conv _ hy.1 _ hy.2
  have pos n : 0 < (st.L n ^ 2)⁻¹ := inv_pos.mpr (pow_pos (good.scale n) _)
  have sliced (y) (hy : y ∈ slab profile.D profile.P) : Sliced (st.g y) := by
    have c := conv y hy
    refine sliced_limit (c.tends.tendsto_apply tendsto_const_nhds) (fun n => ?_) c.metric.isSymm
      c.metric.det_ne (tx_sp y ▸ good.temporal _ hy.1 _ hy.2)
    refine Sliced.smul (sl (tx (profile.a n) 0 + y) ⟨?_, ?_⟩) (pos n)
    · exact add_nonneg (mul_nonneg (Nat.cast_nonneg n) good.period.le)
        (show y 0 ∈ Icc 0 profile.P from by rw [← uIcc_of_le good.period.le]; exact hy.1).1
    · rw [sp_add, sp_tx, zero_add, ← disk]
      exact hy.2
  obtain ⟨C, cp, h⟩ := compact_bounds (compact_slab good.compact)
    (fun y hy => (conv y hy).tends) sliced l hi d
  refine ⟨C, cp, ?_⟩
  have eq n : st.window g n = window g (tx (profile.a n) 0) (st.L n ^ 2)⁻¹ := by
    funext x
    rw [Emitter.Station.window, Coord.window, window, add_comm]
  filter_upwards [(idx_tendsto good.period).eventually h, eventually_ge_atTop 0]
    with a bd ha
  rw [eq] at bd
  exact bd.slab_slice (pos _) (idx_slab good.period ha)

/-! ## E: cost bounds on short transits -/

open EGain

variable {ge g₀ : Met}

lemma Bounds.sub {S U} (h : Bounds g S lo hi δ C) (hu : U ⊆ S) : Bounds g U lo hi δ C where
  growth hx := h.growth (hu hx)
  pair hx := h.pair (hu hx)
  fee hx := h.fee (hu hx)
  lip hx hy := h.lip (hu hx) (hu hy)

lemma expanding (h : Tame ge g g₀ T) :
    ∃ C > 0, ∀ a ≤ 0, Bounds g (slice World.annulus a) 1 1 1 C := by
  have compact R := compact_slab (T := R) World.isCompact_annulus
  obtain ⟨C, cp, bd⟩ := compact_bounds (compact (-T)) (fun y _ => h.tends y)
    (fun y _ => (h.regular_limit y).sliced) one_pos 1 one_pos
  have deep : ∀ᶠ b in atTop, Bounds g (slice World.annulus (-b)) 1 1 1 C := by
    filter_upwards [(idx_tendsto h.pos).eventually bd, eventually_ge_atTop 0]
      with b hbd hb
    have eq a : Bichar.shift a g = window g (tx a 0) 1 := by
      funext y
      rw [window, one_smul]; rfl
    rw [eq] at hbd
    apply hbd.slab_slice one_pos
    have hx := idx_interval h.pos hb
    rw [Graph.HJ.seam, uIcc_comm]
    exact Icc_subset_uIcc ⟨by rarith [hx.2], by rarith [hx.1]⟩
  obtain ⟨b, hb⟩ := eventually_atTop.1 deep
  obtain ⟨D, -, near⟩ := compact_bounds (l := pure ()) (compact (-b))
    (fun y _ => (h.regular_g y).cd.tendsCAt) (fun y _ => (h.regular_g y).sliced)
    one_pos 1 one_pos
  refine ⟨max C D, cp.trans_le (le_max_left ..), fun a ha => ?_⟩
  rcases le_total b (-a) with h'|h'
  · have hn := hb _ h'
    rw [neg_neg] at hn
    exact hn.mono (le_max_left ..)
  · apply (near.exists.choose_spec.mono (le_max_right ..)).sub
    intro x hx
    refine ⟨?_, hx.2⟩
    rw [hx.1, uIcc_comm]
    exact Icc_subset_uIcc ⟨neg_le.mp h', ha⟩

/-- In E, on a null arc of bounded slice duration we can compare full
or spatial initial momentum with spatial final momentum. -/
lemma short (h : Calm ge T) (D : ℝ) :
    ∃ B, ∀ s t, s ≤ t → t - s ≤ D →
    ∀ z, NullArc ge z (Icc s t) → (∀ a ∈ Icc s t, (z a).1 ∈ World.eCoords) →
    Within B ‖(z s).2‖ (rad (sp (z t).2)) ∧ Within B (rad (sp (z s).2)) (rad (sp (z t).2)) := by
  obtain ⟨g, g₀, h⟩ := h
  obtain ⟨C, cp, bd⟩ := expanding h
  refine ⟨C + (C * D + C), fun s t st len z arc hm => ?_⟩
  have sc x : Scaled (ge x) (g x) := Scaled.symm (h.conformal x)
  have sim x : SimilarAt ge g x :=
    ⟨(h.regular x).cd.differentiableAt (by decide), (h.regular_g x).cd.differentiableAt (by decide),
      Eventually.of_forall sc⟩
  have arc' := arc.conformal (fun _ _ => sc _) (fun _ _ => sim _)
  have hb a ha := bd a ((arc.time a ha) ▸ (hm a ha).1)
  have mem : Stays (slice World.annulus) z (Icc s t) :=
    fun a ha => ⟨arc.time a ha, (hm a ha).2⟩
  have fee a ha := (hb a ha).fee (mem a ha) (arc'.light a ha)
  have first := (arc'.within st cp hb mem len).trans (fee _ ⟨st, le_rfl⟩)
  exact ⟨first.mono (le_add_of_nonneg_left cp.le), (fee _ ⟨le_rfl, st⟩).symm.trans first⟩

end Momentum

open Momentum
open Bichar hiding mom vel

theorem shortAPI : ShortAPI where
  short {ge T} h D := by
    obtain ⟨B, hb⟩ := short h D
    refine ⟨B, fun t s e len through => ?_⟩
    let z r := Momentum.lift ge r (ray ge t e r)
    have arc : NullArc ge z (uIcc t s) := nullArc_lift through.lives
    have mem : ∀ r ∈ uIcc t s, (z r).1 ∈ World.eCoords := through.mem
    have near : Within B (rad (sp (z t).2)) (rad (sp (z s).2)) := by
      rcases le_total t s with l|l
      · rw [uIcc_of_le l] at arc mem
        rw [abs_sub_comm] at len
        exact (hb _ _ l ((le_abs_self _).trans len) _ arc mem).2
      · rw [uIcc_of_ge l] at arc mem
        exact (hb _ _ l ((le_abs_self _).trans len) _ arc mem).2.symm
    simp only [z, Momentum.lift, cov, sp_wav, ray_self] at near
    obtain ⟨p, q, b⟩ := near
    rw [mult, Real.log_div p.ne' q.ne']
    exact b

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Flight.shortAPI

/-! ## Application in the two chambers -/

open World
open Graph.HJ (seam)

/-- Chamber rates required for the long E leg. The tariff assigns allowable
depths for each possible receiver deadline. Only points in the predictable
region `B` are needed. -/
structure Rates (w : Workspace) (p : Emitter.Profile) (B : Set w.N) (ge : Met)
    (U W : ℕ → ℝ) (tariff : w.N → ℕ∞ → Prop) : Prop where
  /-- If a ray is destined for a fixed last seam m, and left sufficiently
  before deep seam n, we can ping its seam n visit from any one of a
  neighborhood of points at the corresponding time in I. -/
  ping (m) : ∃ D ≥ 0, ∃ K ∈ 𝓝 p.x, ∀ᶠ n in atTop, ∀ x z, z ∈ B → w.h.Causal w.E x z →
    seam p.P n - w.t x > D →
    ∀ e, Through ge (w.ec '' (w.E ∩ B)) (w.t x) e (seam p.P m) →
    tx (seam p.P n) (ray ge (w.t x) e (seam p.P n)).1 = w.ec z →
    ∀ y ∈ K ∩ World.disk,
    w.h.Chron w.P (w.ic.symm (tx ((n + 1) * p.P) y)) z
  /-- Long gain, from n to m with a continuation to the deadline. -/
  cost (m) : ∃ C, ∀ᶠ n in atTop, ∀ e, Through ge (w.ec '' (w.E ∩ B)) (seam p.P n) e (seam p.P m) →
    ∀ x ∈ w.E, tx (seam p.P m) (ray ge (seam p.P n) e (seam p.P m)).1 = w.ec x →
    ∀ q k, w.h.Causal w.W x q → tariff q k →
    |EGain.cost ge (seam p.P n) e (seam p.P m) - profile U W k n| ≤ C * sigNoise n

/-- Hypotheses for a single emitter. -/
structure Mission (w : Workspace) (p : Emitter.Profile) (B H : Set w.N) (gi ge : Met)
    (target : sph 2 → w.N) (sky : sph 2 → Listener w.N) (U W : ℕ → ℝ)
    (tariff : w.N → ℕ∞ → Prop) (γ : ℝ → Tangent w.N) : Prop where
  shape : w.Frame
  pre : w.Pre B
  i_box : BoxMatchGerm w.g w.ic iCoords gi
  e_box : ∀ x ∈ w.E ∩ B, (w.g.inChart w.ec).mat (w.ec x) = ge (w.ec x)
  sw : ∀ x ∈ w.I ∩ w.E, w.ec ∘ w.ic.symm =ᶠ[𝓝 (w.ic x)] switch
  disk : p.D = World.disk
  eng : ∃ winding, Emitter.EngineI p gi winding
  tr : Tracker w p (B ∩ w.P) γ
  use : Settings w B H target sky γ
  rates : Rates w p B ge U W tariff
  calm : EGain.Calm ge p.P

open Real (log)

/-- Desired cost comparison on a single flight. -/
structure Quote (C : ℝ) (n : ℕ) (value d emit receive : ℝ) : Prop where
  pos : 0 < emit
  pos_end : 0 < receive
  bound : |log ((receive / emit) / d) - value| ≤ C * sigNoise n

/-- Combine log estimates; absorb short-leg errors into the allowed noise. -/
private lemma quote {C₁ C₂ C₃ n v d e f x y}
    (pd : 0 < d) (inbound : Within C₁ (d * e) x) (outbound : Within C₂ y f)
    (long : |-log (x / y) - v| ≤ C₃ * sigNoise n) :
    Quote (C₃ + (|C₁| + |C₂|) / log 2) n v d e f := by
  have pe := pos_of_mul_pos_right inbound.left pd.le
  refine ⟨pe, outbound.right, ?_⟩
  have eq : log (f / e / d) - v = -log (x / y) - v +
      ((log x - log (d*e)) + (log f - log y)) := by
    rw [div_div, mul_comm e, Real.log_div outbound.right.ne' inbound.left.ne']
    rw [Real.log_div inbound.right.ne' outbound.left.ne']
    rarith
  rw [eq, add_mul]
  refine (abs_add_le ..).trans (add_le_add long ((abs_add_le ..).trans ?_))
  have lp : 0 < log 2 := Real.log_pos (by norm_num)
  have low : log 2 ≤ sigNoise n :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (zero_le_one.trans (le_max_right ..)))
  calc
    _ ≤ |C₁| + |C₂| := add_le_add (inbound.symm.diff.trans (le_abs_self _))
      (outbound.symm.diff.trans (le_abs_self _))
    _ = (|C₁| + |C₂|) / log 2 * log 2 := by rw [div_mul_cancel₀ _ lp.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)

/-! ## Following a causal path through both chambers -/

section

variable {w : Workspace} (f : w.Frame) {x : ℝ → w.N}
    (p : w.h.CausalOn x (Icc 0 1)) (mem : MapsTo x (Icc 0 1) w.W)

include p mem

private lemma causal {a b} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (le : a ≤ b) : w.h.Causal w.W (x a) (x b) :=
  let sub := Icc_subset_Icc ha.1 hb.2
  (p.mono sub).causal le (mem.mono_left sub)

private lemma sector {a b} {S} (cv : w.h.CausallyConvex w.W S)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (xa : x a ∈ S) (xb : x b ∈ S) : MapsTo x (Icc a b) S :=
  fun _ ht =>
    let hu := Icc_subset_Icc ha.1 hb.2 ht
    cv (causal p mem ha hu ht.1) (causal p mem hu hb ht.2) xa xb

include f

/-- Locate the rim and seam on any such causal path. -/
lemma traverse {c : ℝ} (hc : c < 0)
    (start : x 0 ∈ w.I) (early : -c < w.τ (x 0))
    (after : x 1 ∈ w.Upper ∨ x 1 ∈ w.E ∧ c < w.t (x 1)) :
    ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b < 1 ∧ MapsTo x (Icc 0 a) w.I ∧
      MapsTo x (Icc a b) w.E ∧ w.τ (x 0) ≤ w.τ (x a) ∧ w.t (x b) = c := by
  have p0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ring1 : 0 ≤ w.ring (x 1) := after.elim (fun hu => f.ring_of_upper hu)
    (fun he => f.ring_of_E he.1)
  obtain ⟨a, ha, ring⟩ := intermediate_value_Icc zero_le_one
    (f.ring_cut.continuousOn.comp p.continuousOn mem)
    (show (0 : ℝ) ∈ _ from ⟨f.ring_of_I start, ring1⟩)
  have ca := causal p mem p0 ha ha.1
  have ai := f.future_I ca start ring.le
  have ae := f.E_of_I ai ring
  have le := (f.convex_I.causal ca start ai).temporal_le f.temporal_τ
  have low : w.t (x a) < c := by rw [f.t_eq ai ae]; exact neg_lt.mp (early.trans_le le)
  obtain ⟨u, au, u1, ue, high⟩ : ∃ u, a ≤ u ∧ u ≤ 1 ∧ x u ∈ w.E ∧ c < w.t (x u) := by
    rcases after with hu|he
    · obtain ⟨u, ub, fold⟩ := intermediate_value_Icc ha.2
        ((f.fold_cut.continuousOn.comp p.continuousOn mem).mono (Icc_subset_Icc ha.1 le_rfl))
        (show (0 : ℝ) ∈ _ from ⟨f.fold_of_E ae, hu.2⟩)
      have ue := f.future_E (causal p mem ha ⟨ha.1.trans ub.1, ub.2⟩ ub.1) ae fold.le
      exact ⟨u, ub.1, ub.2, ue, ((f.fold_e ue).mp fold).symm ▸ hc⟩
    · exact ⟨1, ha.2, le_rfl, he⟩
  have memE := sector p mem f.convex_E ha ⟨ha.1.trans au, u1⟩ ae ue
  have ct : ContinuousOn w.t w.E :=
    fun _ ht => (f.temporal_t _ ht).1.continuousAt.continuousWithinAt
  obtain ⟨b, hb, eq⟩ := intermediate_value_Icc au
    (ct.comp (p.continuousOn.mono (Icc_subset_Icc ha.1 u1)) memE)
    (show c ∈ _ from ⟨low.le, high.le⟩)
  have bu : b < u := hb.2.lt_of_ne (by rintro rfl; exact high.ne' eq)
  exact ⟨a, b, ha.1, hb.1, bu.trans_le u1, sector p mem f.convex_I p0 ha start ai,
    memE.mono_left (Icc_subset_Icc le_rfl hb.2), le, eq⟩

end

namespace Mission

variable {w : Workspace} {p : Emitter.Profile} {B H gi ge target sky U W tariff γ}
  (h : Mission w p B H gi ge target sky U W tariff γ)

include h

local notation "M" => B ∩ w.P
local notation "late" => 𝓝[>] (0 : ℝ)

lemma pos : 0 < p.P := h.calm.choose_spec.choose_spec.pos

variable {x : w.N}

lemma temporal (hx : x ∈ w.I) : w.g.TemporalAt w.τ x := by
  obtain ⟨c, d⟩ := h.shape.temporal_τ _ hx
  refine ⟨c, ?_⟩
  rw [h.shape.same.causal]
  exact d

lemma i_match (hx : x ∈ w.I) :
    (w.g.inChart w.ic).mat =ᶠ[𝓝 (w.ic x)] gi :=
  h.i_box.mat _ (h.shape.ibox.mapsTo hx)

lemma i_sliced (y) (hy : y ∈ iCoords) : Sliced (gi y) := by
  have hy' := h.shape.ibox.mapsTo_symm hy
  exact h.i_box.boxMatch.sliced h.shape.ibox hy
    (h.shape.regular.good _ (h.shape.i_subset hy')) (h.temporal hy')

lemma overlay [LensAPI] : Overlay w.h w.g w.P where
  reg := h.use.lens.reg
  phys := h.shape.regular
  conformal x hx := by
    obtain ⟨Ω, spec⟩ := h.use.lens
    exact ⟨_, pow_pos ((spec.local_mem x (spec.subPD hx)).self_of_nhds.2.mp hx) _,
      spec.conf x hx⟩

omit h in
lemma neg_late : Tendsto Neg.neg late (𝓝[<] (0 : ℝ)) := by
  simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))

lemma late_time : Tendsto (w.emitTime γ) late atTop :=
  h.tr.tip.2.comp neg_late

/-- A fixed tail of the emitter in the interior of I. -/
structure Tail (w : Workspace) (γ : ℝ → Tangent w.N) (a δ : ℝ) : Prop where
  neg : a < 0
  pos : 0 < δ
  geo : w.g.GeoOn γ (Ioo a 0)
  mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ w.I
  inner : ∀ t ∈ Ioo a 0, rad (sp (w.ic (γ t).base)) ≤ rim - δ
  causal : ∀ t ∈ Ioo a 0, w.g.IsCausal (γ t)
  ne : ∀ t ∈ Ioo a 0, (γ t).vec ≠ 0

lemma tail : ∃ a δ, Tail w γ a δ := by
  obtain ⟨b, bn, g⟩ := h.tr.geo
  obtain ⟨δ, dp, i⟩ := h.tr.inner
  have n : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) late := by simpa using tendsto_neg_nhdsLT (a := (0:ℝ))
  have ev := n.eventually (i.and (h.tr.causal.and h.tr.ne))
  simp only [neg_neg] at ev
  obtain ⟨a, an, all⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsLT bn) (h.tr.tip.1.and ev))
  exact ⟨a, δ, an, dp, g.mono (fun _ ht => (all ht).1), fun _ ht => (all ht).2.1,
    fun _ ht => (all ht).2.2.1, fun _ ht => (all ht).2.2.2.1, fun _ ht => (all ht).2.2.2.2⟩

variable {a δ v u : ℝ}

lemma run_emit (t : Tail w γ a δ) (hv : v ∈ Ioo a 0) (hu : u ∈ Ioo a 0) (vu : v ≤ u) :
    Momentum.Run w.g w.ic γ v u := by
  have sub := Icc_subset_Ioo hv.1 hu.2
  have mem r hr := t.mem r (sub hr)
  exact ⟨vu, h.shape.ibox.chart, ⟨_, h.shape.regular, fun _ hr => h.shape.i_subset (mem _ hr)⟩,
    t.geo.mono sub, fun _ hr => h.shape.ibox.source (mem _ hr),
    fun _ hr => h.temporal (mem _ hr), fun _ hr => t.causal _ (sub hr),
    fun _ hr => t.ne _ (sub hr)⟩

lemma reaches [Lor.GeoCore] (t : Tail w γ a δ) (hv : v ∈ Ioo a 0)
    {τ} (le : w.τ (γ v).base ≤ τ) :
    ∃ u ∈ Ioo a 0, v ≤ u ∧ w.τ (γ u).base = τ := by
  obtain ⟨b, tb, hb⟩ := ((h.tr.tip.2.eventually (eventually_ge_atTop τ)).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT hv.2))).exists
  obtain ⟨u, hu, eq⟩ := (h.run_emit t hv ⟨hv.1.trans hb.1, hb.2⟩ hb.1.le).clock.bij.surjOn ⟨le, tb⟩
  exact ⟨u, Icc_subset_Ioo hv.1 hb.2 hu, hu.1, eq⟩

variable {x y : w.N} {r : ℝ → Tangent w.N}

private lemma run_ray [LensAPI] {e : OpenPartialHomeomorph w.N (V 4)}
    {S K} (box : IsBox S K e) (τ : w.h.TemporalOn (fun x => e x 0) S)
    (ray : Ray w.h M x y r) (le : v ≤ u) (sub : Icc v u ⊆ Ico 0 1)
    (mem : ∀ t ∈ Icc v u, (r t).base ∈ S) : Momentum.Run w.h e r v u :=
  ⟨le, box.chart, ⟨_, h.overlay.reg, fun _ ht => (ray.mem _ (sub ht)).2⟩,
    ray.geo.mono sub, fun _ ht => box.source (mem _ ht), fun _ ht => τ _ (mem _ ht),
    fun _ ht => ray.causal _ (Ico_subset_Icc_self (sub ht)),
    fun _ ht => ray.nz _ (Ico_subset_Icc_self (sub ht))⟩

lemma run_I [LensAPI] (ray : Ray w.h M x y r) (le : v ≤ u) (sub : Icc v u ⊆ Ico 0 1)
    (mem : ∀ t ∈ Icc v u, (r t).base ∈ w.I) : Momentum.Run w.h w.ic r v u :=
  h.run_ray h.shape.ibox h.shape.temporal_τ ray le sub mem

lemma run_E [LensAPI] (ray : Ray w.h M x y r) (le : v ≤ u) (sub : Icc v u ⊆ Ico 0 1)
    (mem : ∀ t ∈ Icc v u, (r t).base ∈ w.E) : Momentum.Run w.h w.ec r v u :=
  h.run_ray h.shape.ebox h.shape.temporal_t ray le sub mem

omit h in
private lemma stays_I {k : Lor w.N} {z} (hz : Sync k w.ic r v u z)
    (mem : ∀ t ∈ Icc v u, w.ic (r t).base ∈ iCoords) :
    Stays (slice World.disk) z (Icc (w.τ (r v).base) (w.τ (r u).base)) := by
  intro b hb
  obtain ⟨t, ht, rfl⟩ := hz.clock.bij.surjOn hb
  rw [hz.eqn t ht]
  exact ⟨rfl, (mem t ht).2⟩

section

variable [Lor.GeoCore] [CurvatureAPI]

lemma emit_arc (t : Tail w γ a δ) (hv : v ∈ Ioo a 0)
    {τ} (le : w.τ (γ v).base ≤ τ) :
    ∃ z, let σ := w.τ (γ v).base
         let k := (γ v).coord w.N w.ic
         Arc gi z (Icc σ τ) ∧ Stays (slice World.disk) z (Icc σ τ) ∧
         rad (sp (z τ).1) ≤ rim - δ ∧ (z σ).1 = w.ic (γ v).base ∧
         k 0 • Momentum.vel (gi (z σ).1) (z σ).2 = k := by
  obtain ⟨u, hu, vu, rfl⟩ := h.reaches t hv le
  have run := h.run_emit t hv hu vu
  have mem b hb := t.mem b (Icc_subset_Ioo hv.1 hu.2 hb)
  obtain ⟨z, hz, arc⟩ := run.arc
  refine ⟨z, arc.congr (hz.along (P := fun b => gi =ᶠ[𝓝 b] (w.g.inChart w.ic).mat)
    (fun _ hb => (h.i_match (mem _ hb)).symm)),
    stays_I hz (fun _ hb => h.shape.ibox.mapsTo (mem _ hb)), ?_, ?_, ?_⟩
  · rw [Workspace.τ, hz.stop]; exact t.inner _ hu
  · exact congrArg Prod.fst hz.start
  · have hi : v ∈ Icc v u := ⟨le_rfl, vu⟩
    rw [Workspace.τ, hz.start]
    dsimp only
    rw [← (h.i_match (mem _ hi)).eq_of_nhds, Momentum.vel, run.raised hi,
      smul_inv_smul₀ (run.segment.pos hi).ne']

end

omit h in
lemma between {C x y : ℝ} (cp : 0 < C) (xp : 0 < x)
    (lo : C⁻¹ * x ≤ y) (hi : y ≤ C * x) : Within (Real.log C) x y := by
  rw [Within.exp_iff xp ((mul_pos (inv_pos.mpr cp) xp).trans_le lo), Real.exp_log cp,
    mul_comm x, mul_comm y]
  exact ⟨(inv_mul_le_iff₀ cp).mp lo, hi⟩

omit h in
private lemma split_radii {x y : V 4} (hx : rad (sp x) = rim)
    (hy : rad (sp y) ≤ rim - δ) : δ / √(3 : ℕ) ≤ dist x y := by
  refine le_trans ?_ (dist_sp_le x y)
  rw [dist_eq_norm, div_le_iff₀' (by positivity)]
  exact le_trans (by rarith [hx, hy]) ((rad_sub_rad_le (sp x) (sp y)).trans (rad_le _))

/-- Leg in I with bounded delay to rim. -/
structure Inbound (w : Workspace) (r : ℝ → Tangent w.N) (a D : ℝ) : Prop where
  param : a ∈ Ico 0 1
  mem : ∀ t ∈ Icc 0 a, (r t).base ∈ w.I
  rim : rad (sp (w.ic (r a).base)) = World.rim
  delay : w.τ (r a).base - w.τ (r 0).base ≤ D

lemma cost_I [Lor.GeoCore] [CurvatureAPI] [LensAPI] (D : ℝ) :
    ∃ C, ∀ᶠ d in late, ∀ y r a, Ray w.h M (γ (-d)).base y r → Inbound w r a D →
      Within C ‖mom w.h w.ic (r a)‖ (d * obsFreq w.h (γ (-d)).vec (r 0)) := by
  obtain ⟨b, δ, t⟩ := h.tail
  obtain ⟨F, fp, speed⟩ := h.tr.speed
  obtain ⟨C, hc⟩ := entry (Momentum.contracting h.disk h.eng.choose_spec h.i_sliced) D
    (div_pos t.pos (by positivity : 0 < √(3 : ℕ)))
  refine ⟨C + Real.log F, ?_⟩
  filter_upwards [h.late_time.eventually hc, speed, neg_late (Ioo_mem_nhdsLT t.neg)]
    with d bound ds dv y r a ray leg
  have sub : Icc 0 a ⊆ Ico 0 1 := Icc_subset_Ico le_rfl leg.param.2
  have run := h.run_I ray leg.param.1 sub leg.mem
  have germ c (cc : c ∈ Icc 0 a) := h.i_match (leg.mem c cc)
  obtain ⟨z, hz, arc⟩ := h.overlay.nullArc run
    (fun _ ht => ray.null _ (Ico_subset_Icc_self (sub ht)))
    (fun _ ht => (ray.mem _ (sub ht)).2)
    (fun _ ht => (germ _ ht).eq_of_nhds) (fun _ ht => germ _ (Ioo_subset_Icc_self ht))
  have le := (run.clock.bij.mapsTo ⟨leg.param.1, le_rfl⟩).1
  obtain ⟨z', arc', mem', inner, loc, vel⟩ := h.emit_arc t dv
    (τ := w.τ (r a).base) (by rwa [← ray.start])
  rw [Workspace.emitTime] at bound
  rw [← ray.start] at bound arc' mem' loc vel
  have mem := stays_I hz (fun _ ht => h.shape.ibox.mapsTo (leg.mem _ ht))
  have far := split_radii (x := (z (w.ic (r a).base 0)).1) (by rw [hz.stop]; exact leg.rim) inner
  have out := bound _ le leg.delay z z' arc.toArc arc' mem mem'
    ((congrArg Prod.fst hz.start).trans loc.symm) far
  unfold Workspace.τ at out
  rw [hz.start, hz.stop] at out
  dsimp only at out
  refine out.trans ?_
  rw [obsFreq, ← dot_coord run.chart₁ (run.src 0 ⟨le_rfl, leg.param.1⟩)
    (h.shape.good.good _ (mem_univ _)) ray.start, ← vel, dotProduct_smul, smul_eq_mul,
    ← mul_assoc]
  exact between fp out.right (mul_le_mul_of_nonneg_right ds.1 out.right.le)
    (mul_le_mul_of_nonneg_right ds.2 out.right.le)

/-! ## Switch at the rim -/

section

omit h

private def flip (z : V 4) : Mat 4 4 := (jac (flat 4) (flat 4) switch z)ᵀ

private lemma flip_eq {y z : V 4} (h : sp y = sp z) : flip y = flip z := by
  rw [flip, flip, jac_flat, jac_flat, fderiv_switch_eq h]

private lemma flip_sq (z : V 4) : flip z * flip z = 1 := by
  have cd (x : V 4) : CdAt (flat 4) (flat 4) 1 switch x :=
    cdAt_flat_iff.mpr (contDiff_switch.of_le (by decide)).contDiffAt
  have eq : switch ∘ switch = id := funext switch_switch
  nth_rw 2 [← flip_eq (sp_switch z)]
  rw [flip, flip, ← Matrix.transpose_mul, ← jac_comp z (cd _) (cd _), eq, jac_id,
    Matrix.transpose_one]

private lemma flip_bound :
    ∃ C > (0 : ℝ), ∀ (z : V 4), sp z ∈ World.disk → ∀ v, ‖flip z *ᵥ v‖ ≤ C * ‖v‖ := by
  have ct : Continuous flip :=
    ((matCL 4 4).symm.continuous.comp
      (contDiff_switch.continuous_fderiv (by decide))).matrix_transpose
  obtain ⟨C, bd⟩ := isCompact_disk.exists_bound_of_continuousOn
    ((matCL 4 4).continuous.comp (ct.comp (continuous_const (y := (0 : ℝ)) |>.tx
      continuous_id))).continuousOn
  refine ⟨max C 1, one_pos.trans_le (le_max_right ..), fun z hz v => ?_⟩
  rw [← flip_eq (sp_tx 0 (sp z))]
  exact ((matCL 4 4) (flip (tx 0 (sp z)))).le_of_opNorm_le
    ((bd _ hz).trans (le_max_left ..)) _

end

lemma cost_switch :
    ∃ C, ∀ k : Tangent w.N, k.base ∈ w.I → k.base ∈ w.E →
      0 < ‖mom w.h w.ic k‖ → Within C ‖mom w.h w.ic k‖ ‖mom w.h w.ec k‖ := by
  obtain ⟨C, cp, bd⟩ := flip_bound
  refine ⟨Real.log C, fun k i e pos => ?_⟩
  have trans : mom w.h w.ic k = flip (w.ic k.base) *ᵥ mom w.h w.ec k :=
    (transition h.shape.ibox.chart_one h.shape.ebox.chart_one (h.shape.ibox.source i)
      (h.shape.ebox.source e)).trans <| congrArg (fun m => mᵀ *ᵥ mom w.h w.ec k)
        (jac_congr (h.sw _ ⟨i, e⟩))
  have mem := (h.shape.ibox.mapsTo i).2
  refine between cp pos ?_ ?_
  · exact (inv_mul_le_iff₀ cp).mpr ((congrArg norm trans).trans_le (bd _ mem _))
  · have rev : flip (w.ic k.base) *ᵥ mom w.h w.ic k = mom w.h w.ec k := by
      rw [trans, Matrix.mulVec_mulVec, flip_sq, Matrix.one_mulVec]
    exact (congrArg norm rev.symm).trans_le (bd _ mem _)

/-! ## E leg and complete cost -/

open EGain

lemma e_germ (hx : x ∈ w.E) (hb : x ∈ B)
    (t : w.t x < 0) (r : rim < rad (sp (w.ec x))) :
    (w.g.inChart w.ec).mat =ᶠ[𝓝 (w.ec x)] ge := by
  have f := h.shape
  have wnh : w.W ∈ 𝓝 x :=
    mem_of_superset (f.regular.isOpen.mem_nhds (f.e_phys ⟨hx, h.pre.subset hb⟩))
      (f.PD.trans f.DW)
  rw [← w.ec.map_nhds_eq (f.ebox.source hx), ← nhdsWithin_eq_nhds.mpr wnh]
  have ring := (f.ring_of_E hx).lt_of_ne fun he => r.ne' ((f.ring_e hx).mp he.symm)
  have fold := (f.fold_of_E hx).lt_of_ne fun he => t.ne ((f.fold_e hx).mp he)
  have xw := f.e_W hx
  refine eventually_map.mpr ?_
  filter_upwards [h.pre.nhds_W hb, self_mem_nhdsWithin,
    (f.ring_cut.continuousOn x xw) (lt_mem_nhds ring), (f.fold_cut.continuousOn x xw)
      (gt_mem_nhds fold)] with y hy yw (yr : 0 < w.ring y) (yf : w.fold y < 0)
  have either := f.e_union.symm.subset (show y ∈ _ from ⟨yw, yr.le, yf.le⟩)
  exact h.e_box y ⟨either.resolve_right (fun he => yf.not_ge he.2.2), hy⟩

/-- Leg in E between crossing parameter `a` and seam parameter `b`. -/
structure East (w : Workspace) (r : ℝ → Tangent w.N) (a b : ℝ) : Prop where
  le : a ≤ b
  sub : Icc a b ⊆ Ico 0 1
  mem : ∀ t ∈ Icc a b, (r t).base ∈ w.E
  inside : ∀ t ∈ Ioo a b, w.t (r t).base < 0 ∧ rim < rad (sp (w.ec (r t).base))

/-- Geometry needed for the long-flight frequency estimate, on a
single ray. -/
structure Bridge (w : Workspace) (T : ℝ) (n m : ℕ) (r : ℝ → Tangent w.N)
    (a b D : ℝ) (q : w.N) : Prop where
  i : Inbound w r a D
  e : East w r a b
  lt : m < n
  entry : seam T n - w.t (r a).base ∈ Icc 0 D
  seam_m : w.t (r b).base = seam T m
  exit : w.h.Causal w.W (r b).base q

variable {b : ℝ}

lemma east [LensAPI] [Lor.GeoCore] (ray : Ray w.h M x y r)
    (ab : a ≤ b) (sub : Icc a b ⊆ Ico 0 1)
    (mem : ∀ t ∈ Icc a b, (r t).base ∈ w.E) : East w r a b := by
  have st := (h.run_E ray ab sub mem).clock.strict
  refine ⟨ab, sub, mem, fun t ht => ?_⟩
  have ta := Ioo_subset_Icc_self ht
  have et := mem t ta
  have ea := mem a ⟨le_rfl, ab⟩
  have f := h.shape
  have low : w.t (r a).base < w.t (r t).base := st ⟨le_rfl, ab⟩ ta ht.1
  have high : w.t (r t).base < w.t (r b).base := st ta ⟨ab, le_rfl⟩ ht.2
  refine ⟨high.trans_le (f.t_nonpos (mem b ⟨ab, le_rfl⟩)), ?_⟩
  refine (f.ann_sub (f.ebox.mapsTo et)).2.1.lt_of_ne (fun eq => ?_)
  have sub₁ := Icc_subset_Icc (le_refl a) ta.2
  have ca : w.h.Causal w.W (r a).base (r t).base :=
    (ray.causalOn.mono (sub₁.trans (sub.trans Ico_subset_Icc_self))).causal ta.1
      (fun _ hz => f.e_W (mem _ (sub₁ hz)))
  exact low.ne (congrArg w.t (f.ring_cut.eq ca (f.ring_of_E ea)
    ((f.ring_e et).mpr eq.symm).le))

lemma weight_eq (k : Tangent w.N) (hk : k.base ∈ w.E) :
    spWeight w k = rad (sp (mom w.h w.ec k)) := by
  rw [mom_pull h.shape.ebox.chart_one (h.shape.ebox.source hk), sp_neg, rad_neg]
  rfl

/-! ## The bounded delay -/

lemma emits [Lor.PathTheory] [Lor.GeoCore] {δ v u}
    (t : Tail w γ a δ) (hv : v ∈ Ioo a 0) (hu : u ∈ Ioo a 0)
    (lt : w.τ (γ v).base < w.τ (γ u).base) :
    w.h.Causal w.D (γ v).base (γ u).base := by
  have le : v ≤ u := le_of_not_gt fun gt => lt.not_ge
    ((h.run_emit t hu hv gt.le).clock.bij.mapsTo ⟨gt.le, le_rfl⟩).1
  have sub := Icc_subset_Ioo hv.1 hu.2
  have c : w.g.CausalOn (fun s => (γ s).base) (Ioo a 0) :=
    Lor.CausalOn.of_hasVelWithinAt fun _ hs => ⟨_, t.geo.hasVelWithinAt hs, t.causal _ hs⟩
  rw [← h.shape.same.causal_rel]
  exact (c.mono sub).causal le fun _ hs => h.shape.PD (h.shape.i_subset (t.mem _ (sub hs)))

def index (w : Workspace) (p : Emitter.Profile) (γ : ℝ → Tangent w.N) (d : ℝ) : ℕ :=
  idx p.P (w.emitTime γ d)

lemma deep : Tendsto (index w p γ) late atTop :=
  (idx_tendsto h.pos).comp h.late_time

lemma sample [Lor.PathTheory] [Lor.GeoCore] (K) (hK : K ∈ 𝓝 p.x) :
    ∀ᶠ d in late, ∃ x ∈ K ∩ World.disk, w.h.Causal w.D (γ (-d)).base
      (w.ic.symm (tx ((index w p γ d + 1 : ℝ) * p.P) x)) := by
  obtain ⟨a, δ, t⟩ := h.tail
  obtain ⟨u, x, tu, -, tx', ev⟩ := h.tr.samples
  rw [h.disk] at ev
  have tend : Tendsto (fun d => index w p γ d + 1) late atTop :=
    (tendsto_add_atTop_nat 1).comp h.deep
  filter_upwards [tend.eventually ev, tend (tx' hK), tend (tu (Ioo_mem_nhdsLT t.neg)),
      neg_late (Ioo_mem_nhdsLT t.neg), h.late_time.eventually (eventually_ge_atTop 0)]
    with d samp hx hu hv now
  obtain ⟨disk, eq⟩ := samp
  rw [Emitter.Profile.a, Nat.cast_add, Nat.cast_one] at eq
  refine ⟨_, ⟨hx, disk⟩, ?_⟩
  rw [← eq]
  apply h.emits t hv hu
  have pos := h.pos
  rw [eq, Workspace.τ, Workspace.τ, w.ic.right_inv (h.shape.ibox.target
    (tx_mem_iCoords.mpr ⟨by positivity, disk⟩)), tx_zero]
  exact (idx_interval pos now).2

variable [LensAPI] [Lor.GeoCore] [CurvatureAPI]

lemma e_arc (ray : Ray w.h M x y r) (e : East w r a b) :
    ∃ z, Sync w.h w.ec r a b z ∧ NullArc ge z (Icc (w.t (r a).base) (w.t (r b).base)) ∧
      ∀ t ∈ Icc (w.t (r a).base) (w.t (r b).base), (z t).1 ∈ w.ec '' (w.E ∩ B) := by
  have run := h.run_E ray e.le e.sub e.mem
  have loc t ht := (ray.mem t (e.sub ht)).1
  obtain ⟨z, hz, arc⟩ := h.overlay.nullArc run
    (fun _ ht => ray.null _ (Ico_subset_Icc_self (e.sub ht)))
    (fun _ ht => (ray.mem _ (e.sub ht)).2)
    (fun _ ht => h.e_box _ ⟨e.mem _ ht, loc _ ht⟩)
    (fun _ ht =>
      let hs := Ioo_subset_Icc_self ht
      h.e_germ (e.mem _ hs) (loc _ hs) (e.inside _ ht).1 (e.inside _ ht).2)
  exact ⟨z, hz, arc, hz.along (P := (· ∈ w.ec '' (w.E ∩ B)))
    (fun _ ht => ⟨_, ⟨e.mem _ ht, loc _ ht⟩, rfl⟩)⟩

lemma middle (rayR : Ray w.h M x y r) (e : East w r a b) {s t u c}
    (hc : c ∈ Icc a b)
    (ha : w.t (r a).base = s) (hb : w.t (r b).base = u)
    (ht : w.t (r c).base = t) (st : s < t) (tu : t ≤ u) :
    ∃ l, Through ge (w.ec '' (w.E ∩ B)) s l u ∧
      tx t (ray ge s l t).1 = w.ec (r c).base := by
  obtain ⟨z, hz, arc, mem⟩ := h.e_arc rayR e
  rw [ha, hb] at arc mem
  have reg := h.calm.choose_spec.choose_spec.regular
  refine ⟨_, (arc.through (st.trans_le tu) reg mem).1, ?_⟩
  have sub := Icc_subset_Icc (le_refl s) tu
  rw [((arc.mono sub).through st reg (fun _ ht => mem _ (sub ht))).2,
    arc.phase_base ⟨st.le, tu⟩, ← ht, Workspace.t, hz.eqn c hc]

/-- The long flight necessarily has the bridge geometry with bounded
delay. Indeed otherwise there is a shortcut: visit a sample point on
the *emitter* at the following seam and send a signal ahead. -/
lemma bridges [Lor.PathTheory] (m : ℕ) (mp : 0 < m) :
    ∃ D, ∀ᶠ d in late, ∀ q r dst, Door w B p.P m (γ (-d)) q r →
      w.h.Causal w.W q.base dst →
      ∃ a b, Bridge w p.P (index w p γ d) m r a b D dst := by
  obtain ⟨D, dp, K, hK, ping⟩ := h.rates.ping m
  have emit := neg_late.eventually h.tr.tip.1
  have f := h.shape
  have pos := h.pos
  have neg : seam p.P m < 0 := neg_neg_of_pos (by positivity)
  have preW := h.pre.subset.trans f.DW
  refine ⟨D, ?_⟩
  filter_upwards [h.deep.eventually ping, h.sample K hK, emit,
    h.late_time.eventually (eventually_gt_atTop (-seam p.P m)),
    h.deep.eventually (eventually_gt_atTop m)] with d ping samp start early lt q r dst door last
  have r0 : (r 0).base ∈ w.I := door.ray.start.symm ▸ start
  have τ0 : w.τ (r 0).base = w.emitTime γ d := congrArg w.τ door.ray.start
  have path := door.ray.causalOn
  have mem : MapsTo (fun t => (r t).base) (Icc 0 1) w.W := by
    intro t ht
    apply preW
    rcases ht.2.lt_or_eq with lt|rfl
    · exact (door.ray.mem _ ⟨ht.1, lt⟩).1
    · dsimp; rw [door.ray.finish]; exact door.in_pre
  obtain ⟨a, b, ha, ab, hb, memI, memE, up, btime⟩ :=
    traverse f path mem neg r0 (τ0.symm ▸ early) (door.ray.finish.symm ▸ door.after)
  have sub := Icc_subset_Ico ha hb
  have ai := memI ⟨ha, le_rfl⟩
  have left : a ∈ Icc a b := ⟨le_rfl, ab⟩
  have ae := memE left
  have right : b ∈ Icc a b := ⟨ab, le_rfl⟩
  have rim := f.t_eq ai ae
  have seamEarly : -w.τ (r 0).base ≤ seam p.P (index w p γ d) := by
    rw [τ0]
    exact neg_le_neg (idx_interval pos ((neg_pos.mpr neg).trans early).le).1
  have earlyA := rim.trans_le ((neg_le_neg up).trans seamEarly)
  have nm : seam p.P (index w p γ d) ≤ seam p.P m :=
    neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lt.le) pos.le)
  obtain ⟨c, hc, ctime⟩ := (h.run_E door.ray ab sub (fun _ ht => memE ht)).clock.bij.surjOn
    ⟨earlyA, nm.trans btime.ge⟩
  have east := h.east door.ray ab sub (fun _ ht => memE ht)
  have seg t ht := Ico_subset_Icc_self (sub (show t ∈ _ from ht))
  have toN := f.convex_E.causal (causal path mem (seg a left) (seg c hc) hc.1) ae (memE hc)
  have elapsed : seam p.P (index w p γ d) - w.t (r a).base ≤ D := by
    by_contra! slow
    have bz := (door.ray.mem _ (sub hc)).1
    obtain ⟨l, through, pos⟩ := h.middle door.ray east hc rfl btime ctime
      (sub_pos.mp (dp.trans_lt slow)) nm
    obtain ⟨y, hy, msg⟩ := samp
    have signal := ping _ _ bz toN slow l through pos y hy
    have full := h.use.push.right msg (signal.mono f.PD)
    exact door.first c (sub hc) (h.pre.pastSet.chron f.good_W (full.mono f.DW) bz)
  have delayI : w.τ (r a).base - w.τ (r 0).base ≤ D := by
    rarith [elapsed, rim, seamEarly]
  refine ⟨a, b, ⟨sub left, fun _ ht => memI ht, (f.rim_I ai).mp ae, delayI⟩,
    east, lt, ⟨sub_nonneg.mpr earlyA, elapsed⟩, btime, ?_⟩
  rw [← door.ray.finish] at last
  exact (causal path mem (seg b right) ⟨zero_le_one, le_rfl⟩ hb.le).trans last

/-! ## Complete cost -/

lemma cost (m : ℕ) (D F : ℝ) (fp : 0 < F) :
    ∃ L, ∀ᶠ d in late, let n := index w p γ d
      ∀ (q : Tangent w.N) dst k r a b,
      Ray w.h M (γ (-d)).base q.base r →
      Fee w p.P m F q r →
      Bridge w p.P n m r a b D dst → tariff dst k →
      Quote L n (profile U W k n) d
        (obsFreq w.h (γ (-d)).vec (r 0)) (obsFreq w.h q.vec (r 1)) := by
  obtain ⟨I, inbound⟩ := h.cost_I D
  obtain ⟨S, sw⟩ := h.cost_switch
  obtain ⟨E, entry⟩ := Momentum.short h.calm D
  obtain ⟨K, long⟩ := h.rates.cost m
  have reg := h.calm.choose_spec.choose_spec.regular
  refine ⟨K + (|I + S + E| + |log F|) / log 2, ?_⟩
  filter_upwards [inbound, self_mem_nhdsWithin, h.deep.eventually long] with d hi pd long
  intro n q dst k r a b ray fee bridge paid
  obtain ⟨z, hz, arc, mem⟩ := h.e_arc ray bridge.e
  have sm := bridge.seam_m
  rw [sm] at arc mem
  have za := hz.start
  have zb := hz.stop
  rw [show w.ec (r b).base 0 = _ from sm] at zb
  have lt : seam p.P n < seam p.P m := neg_lt_neg
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr bridge.lt) h.pos)
  have le := sub_nonneg.mp bridge.entry.1
  have ea := bridge.e.mem a ⟨le_rfl, bridge.e.le⟩
  have eb := bridge.e.mem b ⟨bridge.e.le, le_rfl⟩
  -- Chain: emission, I rim, E rim, seam n.
  have first := (hi _ _ _ ray bridge.i).symm
  have both := first.trans (sw _ (bridge.i.mem a ⟨bridge.i.param.1, le_rfl⟩) ea first.right)
  have sub := Icc_subset_Icc (le_refl (w.t (r a).base)) lt.le
  have annSub : w.ec '' (w.E ∩ B) ⊆ eCoords := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.shape.ann_sub (h.shape.ebox.mapsTo hx.1)
  have third := (entry _ _ le bridge.entry.2 z (arc.mono sub)
    (fun _ ht => annSub (mem _ (sub ht)))).1
  rw [Workspace.t, za] at third
  -- Final fee.
  obtain ⟨pos, lo, up⟩ := fee b (bridge.e.sub ⟨bridge.e.le, le_rfl⟩) eb sm
  refine quote pd (both.trans third) (between fp pos lo up) ?_
  -- Long transit.
  have sub' := Icc_subset_Icc le (le_refl (seam p.P m))
  obtain ⟨through, finish⟩ := (arc.mono sub').through lt reg (fun _ ht => mem _ (sub' ht))
  have est := long _ through _ eb
    (by rw [finish, arc.phase_base ⟨le.trans lt.le, le_rfl⟩, zb])
    dst k bridge.exit paid
  rw [EGain.cost, mult, finish, zb] at est
  rw [h.weight_eq _ eb]
  exact est

variable [Lor.PathTheory]

/-- Cost accounting applies on late rays, through seam m. -/
lemma estimate (m : ℕ) (mp : 0 < m) (C : ℝ) (cp : 0 < C) :
    ∃ H, ∀ᶠ d in late, ∀ (L : Listener w.N) k,
      tariff (L.pt L.stop) k → Paid w B p.P m C γ d L →
      L.Read w.h M B (γ (-d)) ∧
      ∀ f ∈ freqs w.h M (γ (-d)) (L.event w.h B (γ (-d)).base),
        |Real.log (f / d) - profile U W k (index w p γ d)| ≤
          H * sigNoise (index w p γ d) := by
  obtain ⟨D, cross⟩ := h.bridges m mp
  obtain ⟨H, estimate⟩ := h.cost m D C cp
  refine ⟨H, ?_⟩
  filter_upwards [cross, estimate] with d crossings cost L k deadline paid
  have allRays (r) (ray : Ray w.h M (γ (-d)).base (L.event w.h B (γ (-d)).base).base r) :
      Quote H (index w p γ d) (profile U W k (index w p γ d)) d
        (obsFreq w.h (γ (-d)).vec (r 0))
        (obsFreq w.h (L.event w.h B (γ (-d)).base).vec (r 1)) := by
    obtain ⟨door, fee⟩ := paid.flights r ray
    obtain ⟨a, b, bridge⟩ := crossings _ _ _ door paid.extend
    exact cost _ _ _ r a b ray fee bridge deadline
  refine ⟨⟨paid.least, mem_interior_iff_mem_nhds.mpr paid.ear.window,
    ⟨paid.exists_ray, fun r ray => ⟨(allRays r ray).pos, (allRays r ray).pos_end⟩⟩,
    paid.pos⟩, ?_⟩
  rintro f ⟨r, ray, rfl⟩
  exact (allRays r ray).bound

end Mission

/-! ## Passing to readings -/

namespace Mission

variable [LensAPI] [Lor.PathTheory] [Lor.GeoCore] [CurvatureAPI]

variable {w : Workspace} {p : Emitter.Profile} {B H gi ge target sky U W tariff}
    {γ : Bool → ℝ → Tangent w.N}
    (h : ∀ i, Mission w p B H gi ge target sky U W tariff (γ i))

include h

local notation "M" => B ∩ w.P
local notation "late" => 𝓝[>] (0 : ℝ)
local notation "times" => (fun i => w.emitTime (γ i))

lemma family {α : Type} (L : α → Listener w.N) (k : α → ℕ∞)
    (deadline : ∀ a, tariff ((L a).pt (L a).stop) (k a))
    (pass : ∀ i, ∀ᶠ m in atTop, ∃ C > 0, ∀ᶠ d in late, ∀ a,
      Paid w B p.P m C (γ i) d (L a)) :
    (∀ᶠ d in late, ∀ i a, (L a).Read w.h M B (γ i (-d))) ∧
    ∃ C, ∀ᶠ d in late, ∀ a,
      ((L a).trace w.h M B γ).FlightAt p.P times U W (k a) C d := by
  obtain ⟨m, mp, hm⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr pass)).exists
  choose C cp paid using hm
  choose D estimate using fun i => (h i).estimate m mp (C i) (cp i)
  have ev := eventually_all.mpr paid
  have est := eventually_all.mpr estimate
  constructor
  · filter_upwards [ev, est] with d pa hi i a using (hi i _ _ (deadline a) (pa i a)).1
  obtain ⟨K, hK⟩ := (finite_range D).bddAbove
  refine ⟨K, ?_⟩
  have late_nhds {P : ℝ → Prop} (hp : ∀ᶠ d in late, P d) :
      ∀ᶠ d in late, ∀ᶠ t in 𝓝 d, P t := by
    obtain ⟨u, hu, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
    filter_upwards [Ioo_mem_nhdsGT hu] with d hd
    exact mem_of_superset (isOpen_Ioo.mem_nhds hd) sub
  filter_upwards [ev, est, eventually_all.mpr (fun i => (h i).use.emit),
    late_nhds ev] with d pa hi emit near a
  have read i := (hi i _ _ (deadline a) (pa i a)).1
  refine ⟨⟨fun i => (read i).gap_pos, fun i => (read i).reads.nonempty,
    fun i f hf => (read i).reads.freq_pos hf⟩, fun i => (pa i a).cont, ?_, ?_⟩
  · intro i
    exact (h i).use.lens.dini (L a) (γ i) d (emit i).2 (pa i a).ear (read i).reads
      (near.mono fun _ ht => (ht i a).least)
  · intro i f hf
    exact ((hi i _ _ (deadline a) (pa i a)).2 f hf).trans
      (mul_le_mul_of_nonneg_right (hK (mem_range_self i)) (sigNoise_pos _).le)

end Mission

/-! ## Full visibility -/

namespace Full

variable {w : Workspace} {p : Emitter.Profile} {l gi ge rp G F s}
    (H : w.ShapeA l gi ge rp G F s)
    {U W : ℕ → ℝ} {depth : V 3 → ℕ∞}

local notation "B" => w.preA G s
local notation "M" => B ∩ w.P
local notation "late" => 𝓝[>] (0 : ℝ)

include H

variable [SignAPI]

/-- The E estimate can continue analytically to seam zero: after
the actual last counted seam of the flight, we have causal access to
the target label. This gives the required continuation and the
square-root angular cost at seam zero. -/
lemma exit :
    ∃ C, ∀ x ∈ w.E, ∀ label : sph 2, w.h.Causal w.W x (s.F (0, 1, label)) →
      ∃ q, (Lor.ofSlice ge).Causal eCoords (w.ec x) q ∧
        q 0 = 0 ∧ G.gap q ≤ 0 ∧ dist (angle (sp q)) label.val ^ 2 ≤ C * -G.gap q := by
  have sg := H.sign
  have st := H.strip
  have f := H.toFrame
  obtain ⟨C, -, cost⟩ := sg.strip_cost
  refine ⟨C, fun x hx label c => ?_⟩
  have dom : (0, 1, label) ∈ s.dom := st.central ⟨zero_le_one, le_rfl⟩
  have tgt := st.F_mem dom
  have zero : s.u (s.F (0, 1, label)) = 0 := st.u_F dom
  obtain ⟨z, hz, xz, costly⟩ := f.split_fold Subset.rfl c hx tgt
  have gap := (sg.closure_e hz.1).mp
    (sg.pastSet_closure costly ((sg.closure_upper tgt).mpr zero.le))
  refine ⟨w.ec z, H.to_aux (f.convex_E.causal xz hx hz.1) gap,
    (f.upper_iff hz.1).mp hz.2, gap, ?_⟩
  have bound := cost z hz gap _ tgt zero costly
  rw [st.L_F dom] at bound
  exact bound

def tariff (w : Workspace) (s : Strip w.N) (depth : V 3 → ℕ∞) (q : w.N) (k : ℕ∞) : Prop :=
  ∃ label : sph 2, w.h.Causal w.W q (s.F (0, 1, label)) ∧ k = depth label.val

lemma rates [Signals] (chat : Chatter gi ge p.P p.x G.toRadGraph)
    (costs : EGain.Costs ge G p.P U W depth) :
    Rates w p B ge U W (tariff w s depth) where
  ping m := by
    obtain ⟨ε, ep, K, hK, ping⟩ := Signals.strip_signal H chat
    obtain ⟨D, bd⟩ := H.brief 0 self_mem_Iic ε ep
    refine ⟨max D 0, le_max_right .., K, hK, ?_⟩
    filter_upwards [ping] with n go x z bz ca slow e _ eq y hy
    have ez := ca.right_mem
    have time : w.ec z 0 = seam p.P n := by rw [← eq]; rfl
    have gap := ((H.sign.pre_e ez).mp bz).le
    have lo : -ε ≤ G.gap (w.ec z) := le_of_not_gt fun thick => by
      rw [← time] at slow
      exact slow.not_ge ((bd _ _ (H.to_aux ca gap) (H.toFrame.t_nonpos ez)
        thick.le).trans (le_max_left ..))
    have signal := go _ hy _ (H.ann_sub (H.ebox.mapsTo ez)) time
      ⟨neg_nonneg.mpr gap, neg_le.mpr lo⟩
    rwa [w.ec.left_inv (H.ebox.source ez)] at signal
  cost m := by
    obtain ⟨C, ex⟩ := exit H
    obtain ⟨D, bd⟩ := costs m C
    refine ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n lt e through x hx eq q k ca paid
    obtain ⟨label, cq, rfl⟩ := paid
    refine bd _ lt _ _ ⟨?_, through.mono ?_, ?_⟩
    · rw [rad, label.property, Real.sqrt_one]
    · rintro _ ⟨y, ⟨ey, by'⟩, rfl⟩
      exact ⟨H.ann_sub (H.ebox.mapsTo ey), ((H.sign.pre_e ey).mp by').le⟩
    · rw [eq]
      exact ex x hx label (ca.trans cq)

variable [CylinderAPI]

lemma cylinder_to_end [Lor.PathCalc]
    {t : ℝ} (ht : t ≤ 1) (i : sph 2) :
    w.h.Causal w.W ((w.cylinder G s).e (t, i)) ((w.cylinder G s).e (1, i)) := by
  have hn := H.cyl_shape.null
  refine Lor.Causal.of_vel (p := fun u => (w.cylinder G s).e (u, i)) ht ?_ ?_
    (fun u hu => hn.causal (u, i) hu.2)
  · intro u hu
    exact (hn.cd (u, i) hu.2).comp u
      (((cdAt_iff_contDiffAt line line).mpr contDiffAt_id).prodMk cdAt_const)
  · intro u hu
    have hz' := H.cyl_shape.complete.subset (show (w.cylinder G s).e (u, i) ∈ _ from
      ⟨(u, i), hu.2, rfl⟩)
    exact H.DW (H.sign.pre.closure_subset (H.sign.hz_eq.subset hz').1)

variable [LensAPI] [Lor.PathTheory] [Lor.GeoCore] [CurvatureAPI] [ExitAPI]
  {key : sph 2 → sph 2} {sky} {γ : Bool → ℝ → Tangent w.N}
  (h : ∀ i, Mission w p (w.preA G s) (w.cylinder G s).image gi ge (fun θ => s.F (0, 1, key θ))
    sky U W (tariff w s depth) (γ i))

include h

local notation "times" => (fun i => w.emitTime (γ i))

lemma observer (θ) (L) (hL : L ∈ watch w.g M (w.cylinder G s) sky θ) :
    (∀ᶠ d in late, ∀ i, L.Read w.h M B (γ i (-d))) ∧ (L.trace w.h M B γ).Ends ∧
    ∃ C, ∀ᶠ d in late,
      (L.trace w.h M B γ).FlightAt p.P times U W (depth (key θ).val) C d := by
  obtain ⟨r, a, ho, ⟨t, j, ht, he, hk⟩, rfl⟩ := hL
  have hi : (r 0).base ∈ (w.cylinder G s).image := ⟨(t, j), ht, he.symm⟩
  have go i := ExitAPI.observer H.toFrame (h i).pre (h i).use (h i).pos ho hi
    (H.cyl_shape.image.subset hi).1
  have cont : w.h.Causal w.W (r 0).base (s.F (0, 1, key θ)) := by
    rw [he, ← (h false).use.stop θ, ← hk]
    exact cylinder_to_end H ht.le j
  have pair := Mission.family h (fun _ : Unit => ride r a) (fun _ => depth (key θ).val)
    (fun _ => ⟨_, cont, rfl⟩)
    (fun i => by simpa using (go i).2)
  simp only [forall_const] at pair
  exact ⟨pair.1, fun i => (go i).1, pair.2⟩

theorem readings :
    Listening w.g M w.h B (w.cylinder G s) sky γ ∧
      FlightData p.P times U W (fun θ => depth (key θ).val)
        (skyTrace w.h M B γ sky) (observers w.g M w.h B (w.cylinder G s) sky γ) := by
  have deadline θ : tariff w s depth ((sky θ).pt (sky θ).stop) (depth (key θ).val) := by
    rw [(h false).use.stop θ]
    refine ⟨key θ, Lor.Causal.refl ?_, rfl⟩
    exact (H.strip.F_mem (H.strip.central ⟨zero_le_one, le_rfl⟩)).1
  obtain ⟨read, uniform⟩ := Mission.family h sky _ deadline (fun i =>
    Eventually.of_forall (ExitAPI.sky H.toFrame (h i).pre (h i).use p.P))
  have survey (i) : ∀ᶠ d in late,
      Surveyable w.h M (γ i (-d)) (fun θ => (sky θ).event w.h B (γ i (-d)).base) := by
    have use := (h i).use
    filter_upwards [read, use.sky_cont, use.sky_mem] with d hd cont mem
    exact use.lens.select _ _ cont mem (fun θ => (hd i θ).reads)
  refine ⟨⟨fun i => read.mono (fun _ hd => hd i),
    fun θ L hL i => (observer H h θ L hL).1.mono (fun _ hd => hd i),
    (h false).use.lens.covers, survey⟩, fun θ i => (h i).use.gap_limit θ, uniform, ?_, ?_⟩
  · intro i
    filter_upwards [(h i).use.gap_cont, survey i] with d gap hd
    exact ⟨gap.measurable, hd.select⟩
  · rintro θ _ ⟨L, hL, rfl⟩
    exact (observer H h θ L hL).2

end Full

/-- Two contributions to one arrival (workspace theorem). -/
theorem flightAPI [SignAPI] [Signals] [CylinderAPI] [LensAPI] [ExitAPI] [Lor.PathTheory]
    [Lor.GeoCore] [CurvatureAPI] : API where
  fly shape sw disk eng chat tr use costs calm := by
    refine Full.readings shape (fun i => ⟨shape.toFrame, shape.sign.pre, shape.i_match, ?_,
      sw, disk, ⟨_, eng⟩, tr i, use i, Full.rates shape chat costs, calm⟩)
    intro x hx
    have loc := shape.ebox.mapsTo hx.1
    have gap := (shape.sign.pre_e hx.1).mp hx.2
    exact (shape.e_match.mat loc).trans (shape.agrees (shape.ann_sub loc) gap.le)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Obs.Flight.flightAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Flight
