module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.TemplateAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Handoff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.RedProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Engine
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Sch.RocketSchExact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Stability

/-!
# Edge templates from steering shapes

Proof of `TemplateAPI`.

* `Coarse.steer`: in the coarse model with Schwarzschild evolution after
  steering, choose the template and match it to first order in steering
  duration, with room. We do Taylor division for matching, and use the
  radial linearization of the characteristic flow to identify the
  relevant derivatives on the slice.
* `Fine.fits`: propagation success and convergence as we go from the
  coarse model to actually including the fine shot. Hence matching there too.
* `recover`: recovery after plane restriction and exact joining of blocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Matching to first order in the steering duration

Taylor division for the jointly varying edge profiles and margins to
pass through higher-order approximation.
-/

section

open Optics

abbrev right := 𝓝[>] (0:ℝ)

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convergence of a divided difference with parameters. -/
lemma taylor {F : ℝ × E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 9 F (0,x)) {g : E → ℝ} (he : ∀ᶠ y in 𝓝 x, F (0,y) = g y) :
    TendsCAt 8 right (fun τ y => (F (τ,y) - g y) / τ)
      (fun y => deriv (fun t => F (t,y)) 0) x := by
  let p : ℝ × E → ℝ := Prod.fst
  let d (z : ℝ × E) := F z - F (0,z.2)
  have ne (z) : fderiv ℝ p z ≠ 0 := by
    intro h
    rw [show fderiv ℝ p z = _ from hasFDerivAt_fst.fderiv] at h
    exact one_ne_zero (congrArg (· (1,0)) h)
  have van (z) (hz : p z = 0) : d z = 0 := by
    exact sub_eq_zero.mpr (by rw [← hz])

  let q := Division.quot p d
  have eq τ y : q (τ,y) * τ = F (τ,y) - F (0,y) := Division.quot_mul (van _)
  have cd : ContDiffAt ℝ 8 q (0,x) :=
    Division.contDiffAt_quot (by decide) contDiffAt_fst
      (hf.sub (hf.comp (f := fun z : ℝ × E => (0,z.2)) (0,x)
        (contDiffAt_const.prodMk contDiffAt_snd))) (ne _) (.of_forall van)
  have ht : Tendsto id right (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine (((tendsCAt_const ht).prodMk tendsCAt_id).post cd).congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually (self_mem_nhdsWithin (s := Ioi 0)),
      tendsto_snd.eventually he] with z hz hy
    rw [id_eq, ← hy, ← eq, mul_div_cancel_right₀ _ (ne_of_gt hz)]
  · filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (cd.eventually (by decide))] with y hy
    have h := (hy.comp (0:ℝ) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
    refine Eq.symm (HasDerivAt.deriv ?_)
    refine (((h.hasDerivAt.mul (hasDerivAt_id' _)).add_const (F (0,y))).congr_deriv
      (by simp)).congr_of_eventuallyEq ?_
    exact .of_forall fun τ => (sub_eq_iff_eq_add.mp (eq τ y).symm)

end

variable {N : ℕ}

/-- Strict margin in both estimates of `Matches`. -/
def Margin (P : Patterns N) (t : Template N) (τ ε : ℝ) : Prop :=
  (∀ z ∈ panel N, jnorm 8 (P.profile t τ - t.h) z < ε) ∧
  (∀ z ∈ panel N, jnorm 1 (fun x => P.A x - dir x.2) z < ε)

/-- Smooth variation from the round baseline gives matching with margin. -/
lemma margin {P : ℝ → Patterns N} {t : Template N}
    (hh : t.h = fun y => deriv (fun τ => (P τ).f y) 0)
    (h : ∀ z ∈ panel N, ContDiffAt ℝ 9 (fun x => (P x.1).f x.2) (0,z) ∧
      ContDiffAt ℝ 9 (fun x => (P x.1).A x.2) (0,z) ∧
      ∀ᶠ y in 𝓝 z, (P 0).f y = t.f0 y.1.1 ∧ (P 0).A y = dir y.2) :
    (∀ z ∈ panel N, ContDiffAt ℝ 8 t.h z) ∧
      ∀ ε, 0 < ε → ∀ᶠ τ in right, Margin (P τ) t τ ε := by
  have hf : TendsCOn 8 right (fun τ => (P τ).profile t τ) t.h (panel N) := by
    rw [hh]
    intro z hz
    exact taylor (h z hz).1 (eventually_and.mp (h z hz).2.2).1
  have ha : TendsCOn 9 right (fun τ => (P τ).A) (fun z => dir z.2) (panel N) := by
    intro z hz
    have ht : Tendsto id right (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact (((tendsCAt_const ht).prodMk tendsCAt_id).post (h z hz).2.1).congr
      (.of_forall fun _ => rfl) (eventually_and.mp (h z hz).2.2).2
  exact ⟨fun z hz => (hf z hz).contDiffAt, fun _ he =>
    (near_sub compact_panel (n := 8) le_rfl hf he).and
      (near_sub compact_panel (n := 1) (by decide) ha he)⟩

/-- Fine matching via convergence of slices and strict coarse margin. -/
lemma Screen.match_near {δ τ ε : ℝ} {ι : Type*} {l : Filter ι}
    {S : ι → ℝ × V N → Slice} {s : ℝ × V N → Slice} (h : Screen δ l S s)
    {t : Template N} (ht : t.Valid) (hp : 0 < τ) (hm : Margin (patterns s) t τ ε) :
    ∀ᶠ i in l, (patterns (S i)).Matches t τ ε := by
  have hf : TendsCOn 8 l (fun i => (patterns (S i)).profile t τ - t.h)
      ((patterns s).profile t τ - t.h) (panel N) := by
    intro z hz
    have d := (ht.f0_cd _ hz.1.1).comp z contDiffAt_fst.fst
    exact (((h.edge z hz).sub d.tendsCAt).div tendsCAt_fixed hp.ne').sub
      (ht.h_cd z hz).tendsCAt
  have ha : TendsCOn 8 l (fun i x => (patterns (S i)).A x - dir x.2)
      (fun x => (patterns s).A x - dir x.2) (panel N) :=
    fun z hz => (h.address z hz).sub
      ((contDiffAt_dir (layer_ne hz.2)).comp z contDiffAt_snd).tendsCAt
  filter_upwards [near_bound compact_panel (by decide) hf hm.1,
    near_bound compact_panel (by decide) ha hm.2] with i h₁ h₂
  exact ⟨fun z hz => (h₁ z hz).le, fun z hz => (h₂ z hz).le⟩

end

/-!
## Extracting the edge shape against a fixed Schwarzschild background

This calculation is for the coarse template (shot impulse limit in
the last shot). Separate two roles of the parameters near a baseline
horizon:

* A bias in the incoming spherical radius moves the radius of the
  whole edge on the handoff slice. For small bias it remains spherical.
* A variation in steering duration adds to first order a marked
  angular profile. We compute this variation at the baseline.

Both use `derivative` here: the response of inverse radius on the
slice to a variation of the incoming front. The simple form at a
round horizon is due to the fact that the mixed variation (induced
time / label change at fixed handoff angle) does not contribute.
-/

namespace Coarse

open AP

def G : Ham := engine 1 (fun _ => 1) (Sch.state 0 1)
def W : ℝ → ℝ := fun _ => 0.65
def view (F : Front) := slice 0 (G.advance 0 F)

variable {Z δ : ℝ}

lemma post_interval (hZ : 5 < Z) {t} (ht : t ∈ Slice.post) : t ∈ Ioo (0:ℝ) Z :=
  ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 hZ⟩

lemma post_uIcc (hZ : 5 < Z) {t} (ht : t ∈ Slice.post) : t ∈ uIcc 0 Z :=
  Icc_subset_uIcc (Ioo_subset_Icc_self (post_interval hZ ht))

lemma good {z : Pt} (hz : z.u ≠ 0) : (Sch.state 0 1 z).Good z.w 1 :=
  by simpa only [Sch.lapse_zero] using Sch.good 0 1 Sch.pos_zero hz

lemma cd {z : Pt} (hz : z.u ≠ 0) {k} :
    ContDiffAt ℝ k (Sch.state 0 1) z :=
  Sch.cd_state contDiffAt_const contDiffAt_const contDiffAt_id Sch.pos_zero hz

def g (x : ℝ) := 1 / 2 - x⁻¹

lemma radial (t : ℝ) {x} (hx : x ≠ 0) : G.RadialAt t x (g x) := by
  rw [← neg_neg (g x)]
  refine engine_radial hx fun u hu => ⟨cd hu, good hu, ?_⟩
  rw [Sch.state_zero, Sch.rest_Y, Sch.rest_Z]
  refine ⟨rfl, rfl, rfl, ?_⟩
  change 1 * x^2 * (-(x⁻¹)^2 * (1/2 - x⁻¹ * 1)) = -(1/2 - x⁻¹)
  field_simp

lemma dx (t : ℝ) {n} (hn : n ≠ 0) : G.dx (t,n,2,0) = 1/4 := by
  have hd := ((hasDerivAt_id' (2:ℝ)).inv (by norm_num)).const_sub (1/2)
  exact Ham.radial_dx (hd.congr_deriv (by norm_num))
    ((eventually_ne_nhds (by norm_num : (2:ℝ) ≠ 0)).mono fun _ hx => radial t hx) hn

lemma round :
    ∀ᶠ r in 𝓝 (2:ℝ), ∀ u ∈ uIcc (0:ℝ) Z, ∃ x, G.advance 0 (.round r) u = .round x :=
  Ham.nearby_round g (isOpen_ne_fun continuous_id' continuous_const) (by norm_num) (by norm_num [g])
    (fun _ hx => contDiffAt_const.sub (contDiffAt_id.inv hx))
    (fun _ _ _ => radial _)

lemma equilibrium (t : ℝ) :
    G.Cross 0 (.round 2) t ∧ G.advance 0 (.round 2) t = .round 2 := by
  have h := Ham.propagate_round (s := 0) (t := t) (H := G) (fun _ => 2) rfl fun u _ =>
    ⟨_, hasDerivAt_const u _, by simpa [g, one_div] using radial u (x := 2) (by norm_num)⟩
  exact ⟨h.1, h.2 t right_mem_uIcc⟩

lemma base (hδ : 0 < δ) :
    (view (.round 2)).Good δ ∧ ∀ n, (view (.round 2)).edge n = 1/2 :=
  Slice.baseline (fun v _ => (equilibrium v).2) (slice_zero _) hδ

structure Works (Z δ : ℝ) (f : Front) : Prop where
  ride : G.Ride 0 f Z W
  good : (view f).Good δ

lemma horizon (hδ : 0 < δ) : Works Z δ (.round 2) := by
  refine ⟨⟨(equilibrium Z).1, fun u _ y => ?_⟩, (base hδ).1⟩
  rw [(equilibrium u).2, Front.round_run]
  norm_num [Ham.Afloat, W]

/-! ### Stability near this background -/

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P → Front} {p : P} (hZ : 5 < Z) (hf : Front.Smooth ∞ F p) (h : Works Z δ (F p))
include h hf

lemma test : Ham.Test ∞ (pure ()) (fun _ _ => G) (fun _ => G) 0
    (fun _ => F) F Z p :=
  Ham.engine_test (s := fun _ _ => Sch.state 0 1) (s₀ := fun _ => Sch.state 0 1)
    (by decide) le_rfl tendsto_const_nhds hf.tends h.ride fun z _ _ hz =>
      ⟨good hz, contDiffAt_const, ((cd hz).comp (p,z) contDiffAt_snd).tendsCAt⟩

variable [CompleteSpace P]
include hZ

lemma stable : Slice.Tends ∞ (pure ()) (fun _ => view ∘ F) (view ∘ F) p :=
  slice_tends le_rfl tendsto_const_nhds fun _ hv =>
    ((test hf h).sub (post_uIcc hZ hv)).tends

lemma smooth {n} (hn : n ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (view (F z.1)).edge z.2) (p,n) ∧
    ContDiffAt ℝ ∞ (fun z => (view (F z.1)).address z.2) (p,n) :=
  ⟨((stable hZ hf h).edge (by decide) h.good hn).contDiffAt,
    ((stable hZ hf h).address (by decide) h.good hn).contDiffAt⟩

lemma eventually_works (hs : ∀ᶠ q in 𝓝 p, (F q).OnSphere) :
    ∀ᶠ q in 𝓝 p, Works Z δ (F q) := by
  have ht : Tendsto (fun q => ((),q)) (𝓝 p) (pure () ×ˢ 𝓝 p) :=
    tendsto_const_pure.prodMk tendsto_id
  filter_upwards [hs, ht.eventually ((test hf h).ride h.ride (fun _ _ => continuousAt_const)),
    ht.eventually ((stable hZ hf h).good (by decide) h.good)] with q hq hr hg
  exact ⟨hr hq, hg (slice_sphere _ _) (fun v hv => ((hr hq).regular v (post_uIcc hZ hv)).sphere)⟩

end

/-! ### Response of the edge -/

def c := Real.exp (1/4) / 4
lemma c_pos : 0 < c := by unfold c; positivity

section
variable {F : ℝ → Front} (hf : Front.Smooth ∞ F 0) (he : F 0 = .round 2)
  {n : V 3} (hn : rad n = 1) {r : ℝ} (hr : HasDerivAt (fun s => (F s n).2.1) r 0)

include hf he hn hr

/-- Variation at fixed time and label. -/
lemma fixed_time :
    HasDerivAt (fun s => (G.advance 0 (F s) 1 n).2.1) (Real.exp (1/4) * r) 0 := by
  have hd := ((hf n hn).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by decide)
  let q := Front.round 2 n
  have eq (t) : G.evol.flow 0 q t = (n,2,0) := by
    change G.advance 0 (.round 2) t n = _
    rw [(equilibrium t).2, Front.round_run, hat_eq hn]
  exact (Ham.radial_derivative hd hr (congrArg (·.run n) he) ((equilibrium 1).1.lives n)
    rfl (by rw [eq]) (c := 1/4) (fun u _ => by rw [eq, dx u (nz hn)])).congr_deriv (by simp)

/-- Variation with fixed readout angle on the slice. -/
lemma derivative :
    HasDerivAt (fun s => (view (F s)).edge n) (-c*r) 0 := by
  -- Time and label of hit are differentiable.
  let cut (s : ℝ) :=
    (Slice.time ((view (F s)).edge n), (view (F s)).address n)
  have hZ : (5:ℝ) < 6 := by norm_num
  have hw : Works 6 1 (F 0) := he.symm ▸ horizon zero_lt_one
  have st := stable hZ hf hw
  have eq : cut 0 = (1,n) := by
    dsimp [cut]
    rw [Slice.address, he, (base zero_lt_one).2]
    have et : Slice.time (1/2) = 1 := by norm_num [Slice.time]
    rw [et]
    unfold view
    rw [slice_zero]
    simp only [slice, (equilibrium 1).2, Front.label_round, hat_eq hn]
  have hd : DifferentiableAt ℝ cut 0 := by
    obtain ⟨de, da⟩ := smooth hZ hf hw (nz hn)
    exact (((Slice.smooth_time.comp _ de).prodMk da).comp 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
  -- Radius read off at a time and label, given the variation parameter.
  let R (z : ℝ × ℝ × V 3) := (G.advance 0 (F z.1) z.2.1 z.2.2).2.1
  have dr : DifferentiableAt ℝ R (0,cut 0) := by
    have d := (st.track 1 (by norm_num [Slice.post]) n hn).contDiffAt
    rw [eq]
    exact (chainC ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
      d.snd.fst rfl).differentiableAt (by decide)
  -- Second slot frozen out: at baseline all times and labels see radius 2.
  have z (a) : R (0,a) = 2 := by simp [R, he, (equilibrium _).2]
  have ds : HasDerivAt (fun s => R (s, cut s)) (Real.exp (1/4) * r + 0) 0 := by
    refine d_split R id cut dr differentiableAt_id hd ?_ ?_
    · rw [eq]; exact fixed_time hf he hn hr
    · simp only [id_eq, z]; exact hasDerivAt_const _ _
  refine ((ds.inv (by rw [z]; norm_num)).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [z, c]; ring
  · have ht : Tendsto (fun s : ℝ => ((),s)) (𝓝 0) (pure () ×ˢ 𝓝 0) :=
      tendsto_const_pure.prodMk tendsto_id
    exact (ht.eventually (st.across (by decide) hw.good)).mono
      fun _ ha => sub_eq_zero.mp (ha.spec n).2

end

/-! ### Moving the round edge by bias -/

def bias (m β : ℝ) := (view (.round (Red.radius m β))).edge (hat 0)

structure Inward (m β : ℝ) : Prop where
  cd : ContDiffAt ℝ 8 (bias m) β
  range : bias m β ∈ Ioo 0.49 0.5000001
  pos : 0 < deriv (bias m) β
  exact_view : ∀ n, let s := view (.round (Red.radius m β))
    s.edge n = bias m β ∧ s.address n = hat n

variable {m : ℝ} (hm : m ∈ Red.masses)
include hm

lemma center : bias m 0 = 1/2 := by rw [bias, Red.radius_zero hm, (base zero_lt_one).2]

lemma inward : ∀ᶠ β in 𝓝 0, Inward m β := by
  have hZ : (5:ℝ) < 6 := by norm_num
  have dr := Red.radius_cd hm Red.zero_param
  have hf := Front.smooth_round dr
  have he := congrArg Front.round (Red.radius_zero hm)
  have hw := horizon (Z := 6) zero_lt_one
  rw [← he] at hw
  have cd : ContDiffAt ℝ 8 (bias m) 0 :=
    ((smooth hZ hf hw (nz (rad_hat 0))).1.comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le
      (by decide)
  have pos : 0 < deriv (bias m) 0 := by
    rw [show deriv (bias m) 0 = _ from (derivative hf he (rad_hat 0)
      (dr.differentiableAt (by decide)).hasDerivAt).deriv]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos c_pos) (Red.radius_deriv_neg hm Red.zero_param)
  have dc : ContinuousAt (deriv (bias m)) 0 :=
    (cd.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have hr : Tendsto (Red.radius m) (𝓝 0) (𝓝 2) := Red.radius_zero hm ▸ dr.continuousAt
  filter_upwards [cd.eventually (by decide), dc.eventually (lt_mem_nhds pos),
    cd.continuousAt.eventually (Ioo_mem_nhds (show 0.49 < bias m 0 by rw [center hm]; norm_num)
      (show bias m 0 < 0.5000001 by rw [center hm]; norm_num)),
    eventually_works hZ hf hw (.of_forall fun _ => (Front.regular_round _).sphere),
    hr.eventually (round (Z := 6))] with β hcd hp hb h hr'
  exact ⟨hcd, hb, hp, fun n => (h.good.round (fun u hu => hr' u (post_uIcc hZ hu))
    (slice_zero _) n (hat 0)).symm⟩

end Coarse

/-!
## Steering in the coarse calculation

Feed the fixed-background calculation with the rocket family, with
incoming radii determined by redshift. Choose first a small positive
bias scale η (giving a strictly inward control on the whole box).
The marked variation in τ at zero bias, by construction of the
steering family and transport through the background, has both a
nondegenerate peak and joint jet control.
-/

namespace Coarse

open Optics Rocket

variable {N : ℕ}

/-- Input suited to the fixed-background calculation. -/
def Tuned (Z δ : ℝ) (F : ℝ × V N → Front) : Prop :=
  ∀ᶠ w in 𝓝ˢ (box N), Front.Smooth ∞ F w ∧ Works Z δ (F w)

/-- Proposed leading template. -/
def tpl (S : Shape N) (m η : ℝ) : Template N where
  f0 b := bias m (η*b)
  h z := deriv (fun τ => (view (feed S m η τ z.1)).edge z.2) 0
  n0 := S.n0

variable {S : Shape N} {m η : ℝ} (hs : S.Good) (hm : m ∈ Red.masses)
include hs hm

lemma marked (p : V N) (n) :
    (tpl S m η).h ((0,p),n) = -c * S.profile p n := by
  simp only [tpl, feed, mul_zero, Red.radius_zero hm]
  let F (τ : ℝ) := S.front (τ,p,2)
  have hf : Front.Smooth ∞ F 0 :=
    Front.Smooth.comp (g := fun τ => (τ,p,2)) (hs.smooth p).self_of_nhds.1
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (hf (hat n) (rad_hat _)).comp (0:ℝ) (contDiffAt_id.prodMk contDiffAt_const)
  have eq := (derivative hf (hs.zero p 2) (rad_hat n)
    (hd.snd.fst.differentiableAt (by decide)).hasDerivAt).deriv
  simpa [Shape.profile, F] using eq

lemma peak :
    Peak (fun n => -(tpl S m η).h ((0,0),n)) S.n0 := by
  simp only [marked hs hm, neg_mul, neg_neg]
  refine ⟨hs.peak.unit, fun _ hn h => mul_lt_mul_of_pos_left (hs.peak.strict _ hn h) c_pos, ?_⟩
  obtain ⟨i,q,eq,hi⟩ := hs.peak.nondeg
  refine ⟨i,q,eq,?_⟩
  change Function.Injective (fderiv ℝ (fderiv ℝ (c • (S.profile 0 ∘ sph.param i))) q)
  erw [fderiv_const_smul_field,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (S.profile 0 ∘ sph.param i)) c]
  exact fun _ _ h => hi (smul_right_injective _ c_pos.ne' h)

lemma jets :
    JetControl.OnSphere 7 3 (fun v n =>
      fderiv ℝ (fun p => (tpl S m η).h ((0,p),n)) 0 v) := by
  let r (v : V N) := (-c)⁻¹ • v
  have eq (v) (n) : fderiv ℝ (fun p => (tpl S m η).h ((0,p),n)) 0 (r v) =
      fderiv ℝ (fun p => S.profile p n) 0 v := by
    simp only [marked hs hm]
    change fderiv ℝ (-c • (fun p => S.profile p n)) 0 (r v) = _
    rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply]
    unfold r
    rw [map_smul, smul_inv_smul₀ (neg_ne_zero.mpr c_pos.ne')]
  constructor
  · intro i x f hf
    obtain ⟨v,hv⟩ := hs.jets.single i x f hf
    use r v
    unfold JetControl.view
    simp only [eq]
    exact hv
  · intro i x j y h f hf g hg
    obtain ⟨v,hv⟩ := hs.jets.paired i x j y h f hf g hg
    use r v
    unfold JetControl.view
    simp only [eq]
    exact hv

omit hs hm in
lemma curry {α β : Type*} {l : Filter α} {l' : Filter β} {p : α → β → Prop}
    (h : ∀ᶠ z in l ×ˢ l', p z.1 z.2) : ∀ᶠ x in l, ∀ᶠ y in l', p x y := h.curry

variable {Z δ : ℝ} (hZ : 5 < Z) (hδ : 0 < δ)
include hZ hδ

/-- Getting the whole box to work by compactness. -/
lemma choose :
    ∀ᶠ η in 𝓝 0, ∀ᶠ τ in 𝓝 0, ∀ᶠ w in 𝓝ˢ (box N),
      Front.Smooth ∞ (Function.uncurry (feed S m η)) (τ,w) ∧
      Works Z δ (feed S m η τ w) ∧ Inward m (η*w.1) := by
  refine curry (around compact_box fun w _ => ?_)
  have h := hs.smooth w.2
  have hw := eventually_works hZ h.self_of_nhds.1
    (by rw [hs.zero]; exact horizon hδ) (h.mono fun _ hz => hz.2.sphere)
  let l := (𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ)) ×ˢ 𝓝 w
  let a (η : ℝ) (z : ℝ × ℝ × V N) := (z.1,z.2.2,Red.radius m (η*z.2.1))
  have ht : Tendsto (fun z => z.1.1*z.2.1) l (𝓝 0) := by
    simpa using ((tendsto_fst.comp tendsto_fst).mul
      (show Tendsto Prod.snd l (𝓝 w) from tendsto_snd).fst_nhds)
  have ta : Tendsto (fun z => a z.1.1 (z.1.2,z.2)) l (𝓝 (0,w.2,2)) :=
    (tendsto_snd.comp tendsto_fst).prodMk_nhds (tendsto_snd.snd_nhds.prodMk_nhds
      (Red.radius_zero hm ▸ (Red.radius_cd hm Red.zero_param).continuousAt.tendsto.comp ht))
  have hp : Red.params ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [ta.eventually h, ta.eventually hw, ht.eventually (inward hm), ht.eventually hp]
    with z hz hz' hi hb
  refine ⟨hz.1.comp (g := a z.1.1) ?_, hz', hi⟩
  exact contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk
    (chainC (contDiffAt_const.mul contDiffAt_snd.fst) (Red.radius_cd hm hb) rfl))

/-- The coarse template and strict matching estimate in the coarse model. -/
theorem steer :
    ∀ᶠ η in right, ∃ t : Template N, t.n0 = S.n0 ∧ t.Valid ∧
      ∀ ε, 0 < ε → ∀ᶠ τ in right,
        Tuned Z δ (feed S m η τ) ∧ Margin (patterns (view ∘ feed S m η τ)) t τ ε := by
  filter_upwards [(choose hs hm hZ hδ).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with η h hp
  have h₀ (w) (hw : w ∈ box N) :=
    h.self_of_nhds.filter_mono (nhds_le_nhdsSet hw)
  let P (τ) := patterns (view ∘ feed S m η τ)
  obtain ⟨cd, est⟩ := margin (P := P) (t := tpl S m η) rfl (by
    intro z hz
    have hn := layer_ne hz.2
    obtain ⟨hf, hw, _⟩ := (h₀ _ hz.1).self_of_nhds
    obtain ⟨d,e⟩ := smooth hZ hf hw hn
    have re : ContDiffAt ℝ ∞ (fun x => ((x.1,x.2.1),x.2.2)) ((0:ℝ),z) :=
      (contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd
    refine ⟨(chainC re d rfl).of_le (by decide), (chainC re e rfl).of_le (by decide), ?_⟩
    filter_upwards [continuousAt_fst.eventually (h₀ _ hz.1), continuousAt_snd.eventually_ne hn]
      with y hy hne
    simp only [P, patterns, Function.comp_apply, feed, hs.zero]
    rw [← show hat y.2 = dir y.2 from ite_eq_right hne]
    exact hy.2.2.exact_view _)
  refine ⟨tpl S m η, rfl, ?_, fun ε he => ?_⟩
  · have hi (b) (hb : b ∈ Icc (-2) 2) : Inward m (η*b) :=
      (h₀ (b,0) ⟨hb, by simp⟩).self_of_nhds.2.2
    refine ⟨fun b hb => (hi b hb).cd.comp b (contDiffAt_const.mul contDiffAt_id), cd,
      fun b hb => (hi b hb).range, by simp [tpl, center hm], ?_, peak hs hm, jets hs hm⟩
    intro b hb
    have d := ((hi b hb).cd.differentiableAt (by decide)).hasDerivAt
    rw [show deriv (tpl S m η).f0 b = _ from
      (d.comp b ((hasDerivAt_id' b).const_mul η)).deriv]
    exact mul_pos (hi b hb).pos (mul_pos hp one_pos)
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds, est ε he] with τ ht ha
    exact ⟨ht.mono (fun w hw =>
      ⟨hw.1.comp (g := (τ,·)) (contDiffAt_const.prodMk contDiffAt_id), hw.2.1⟩), ha⟩

end Coarse

/-!
## Running through the final shot

Pass to the impulse limit on the shot and to fixed Schwarzschild
afterwards. These tests give convergence on the whole post strip.

For a fixed tuned feed we show that the fine trial still works
(eventually in shot scale) and that its slice converges.
-/

namespace Fine

open Optics Coarse Block AP AP.KP

def H (s : Shot) := s.cell.ham 1 s.cue (0:ℝ)
def view (s : Shot) (a : V 3) (f : Front) := slice a ((H s).advance 0 f)

def Fits (δ : ℝ) (s : Shot) (a : V 3) (f : Front) : Prop :=
  (H s).Ride 0 f s.T s.top ∧ (view s a f).Good δ

def pulse (s : Shot) (e : ℝ) := engine e (fun _ => 1) s.inside
def post (s : Shot) := engine 1 (fun _ => 1) s.post

variable {m Z δ : ℝ}

section
variable {s : Shot} {e : ℝ} (hs : s.Good m Z e)

lemma lapse : (s.cue (P := ℝ)).lapse = fun _ => 1 := by
  funext z
  simp [Cue.lapse, Shot.cue, Scri.tilt, Scri.aim, Scri.level]

include hs

lemma width {t} (ht : t ∈ Icc 0 s.T) : 0.65 ≤ s.top t :=
  le_trans (by norm_num) (hs.width _ ht)

lemma fields (z : Pt) (ht : z.v ∈ Icc 0 s.T) (hw : z.w ∈ Ioo 0 0.65) (hu : z.u ≠ 0) :
    let L := (s.cue (P := ℝ)).lapse
    (s.u z).Good z.w (L z) ∧ ContDiffAt ℝ 3 L z ∧ ContDiffAt ℝ 3 s.u z := by
  obtain ⟨hg,hl,hd⟩ := (cell_fields (hs.valid 3 univ)).self_of_nhdsSet (0:ℝ) (mem_univ _) z
    ⟨ht, ⟨hw.1.le, hw.2.le.trans (width hs ht)⟩, hu⟩
  exact ⟨hg, hl.of_le (by decide), hd⟩

variable {f : Front}

/-- Embed propagation from stretched pulse gauge. -/
lemma pre (hZ : 0 ≤ Z) (he : 0 < e) (h : (pulse s e).Ride 0 f 1 W) :
    (H s).Ride 0 f (e^2) s.top ∧ (H s).advance 0 f (e^2) = (pulse s e).advance 0 f 1 := by
  have ht u (hu : u ∈ Icc (0:ℝ) 1) : 0 + e^2*u ∈ Icc 0 s.T := by
    rw [zero_add, hs.time]
    exact ⟨mul_nonneg (sq_nonneg _) hu.1,
      (mul_le_of_le_one_right (sq_nonneg _) hu.2).trans (le_add_of_nonneg_right hZ)⟩
  have hp := h.push (G := H s) zero_le_one 0 (e^2) (by positivity)
    (fun u hu => width hs (ht u hu)) (by
      intro u hu q hq hn _
      have hr := Ham.afloat_pos hq
      have hw : q.2.1⁻¹ ∈ Ioo 0 0.65 := ⟨inv_pos.mpr hr, hq.2⟩
      refine ⟨engine_cd (by decide) hn hr.ne' (fun _ hx => fields hs _ (ht u hu) hw hx), ?_⟩
      refine stretch_engine (mul_one e).symm fun x hx => ⟨?_,
        hs.inside_eq _ ⟨hu, Ioo_subset_Icc_self hw, hx⟩⟩
      rw [lapse])
  simpa only [zero_add, mul_one] using And.intro hp.1 (hp.2 1 ⟨zero_le_one, le_rfl⟩)

/-- Propagation by combining pulse and post. -/
lemma both (hZ : 0 ≤ Z) (he : 0 < e)
    (h : (pulse s e).Ride 0 f 1 W)
    (hp : (post s).Ride 0 ((pulse s e).advance 0 f 1) Z W) :
    (H s).Ride 0 f s.T s.top ∧
    ∀ v, v - e^2 ∈ Icc 0 Z → (post s).advance 0 ((pulse s e).advance 0 f 1) (v-e^2) =
      (H s).advance 0 f v := by
  obtain ⟨hr,eq⟩ := pre hs hZ he h
  rw [← eq] at hp ⊢
  have ht u (hu : u ∈ Icc 0 Z) : e^2+u ∈ Icc 0 s.T :=
    ⟨add_nonneg (sq_nonneg _) hu.1, hs.time.symm ▸ by gcongr; exact hu.2⟩
  obtain ⟨hr',eq'⟩ := hp.embed (L' := (s.cue (P := ℝ)).lapse) (s' := s.u)
    hZ (e^2) (fun u hu => width hs (ht u hu))
    (fun z hv hw hu =>
      ⟨⟨by rw [lapse], hs.post_eq _ ⟨hv,Ioo_subset_Icc_self hw,hu⟩⟩, fields hs _ (ht _ hv) hw hu⟩)
  rw [hs.time]
  obtain ⟨hr'',eq''⟩ := hr.trans hr'
  refine ⟨hr'', fun v hv => ?_⟩
  have hv' := eq' _ hv
  rw [add_sub_cancel] at hv'
  rw [eq'' v (Icc_subset_uIcc ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
  exact hv'.symm

end

lemma flat_eq : engine 0 (fun _ => 1) (fun _ => flatState) = 0 :=
  planar_zero _ _ (fun _ => Flat.stretch 0)

variable {k N : ℕ} {F : ℝ × V N → Front} {p : ℝ × V N}

/-- For pulse and post regions separately, strong field convergence suffices. -/
lemma test {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → ℝ × V N → Front} (hf : Front.Tends 8 right f F p)
    {a : ℝ → ℝ} {a₀} (ha : Tendsto a right (𝓝 a₀))
    {u : ℝ → Pt → State} {u₀} (hu : StrongNear k right u u₀ (Shot.domain t))
    (hg : ∀ z ∈ Shot.domain t, (u₀ z).Good z.w 1)
    (hr : (engine a₀ (fun _ => 1) u₀).Ride 0 (F p) t W)
    (hk : 9 ≤ k) :
    Ham.Test 8 right (fun e _ => engine (a e) (fun _ => 1) (u e))
      (fun _ => engine a₀ (fun _ => 1) u₀) 0 f F t p := by
  refine Ham.engine_test (by decide) (by decide) ha hf hr ?_
  rw [uIcc_of_le ht]
  intro z hv hw hn
  have hz : z ∈ Shot.domain t := ⟨hv,Ioo_subset_Icc_self hw,hn⟩
  exact ⟨hg z hz, contDiffAt_const, chainT (g := u) (g₀ := u₀) (k := 9) (x := (p,z)) tendsCAt_snd
    ((hu z hz).self_of_nhds.of_le (show 9 ≤ (k : ℕ∞ω) by exact_mod_cast hk)) rfl⟩

variable (hZ : 5 < Z) (hk : 9 ≤ k)
variable {s : ℝ → Shot} (hs : ∀ᶠ e in right, (s e).Good m Z e)
  (hc : Shot.Converges k Z s) {a : ℝ → V 3} (ha : Tendsto a right (𝓝 0))
include hZ hk hs hc ha

lemma local_fit
    (hf : ∀ᶠ q in 𝓝 p, Front.Smooth ∞ F q ∧ Works Z δ (F q)) :
    Slice.Tends 8 right (fun e => view (s e) (a e) ∘ F) (Coarse.view ∘ F) p ∧
      ∀ᶠ z in right ×ˢ 𝓝 p, Fits δ (s z.1) (a z.1) (F z.2) := by
  obtain ⟨cd,hr,hg⟩ := hf.self_of_nhds
  have ht : 0 ≤ Z := by linarith
  have he : Tendsto id right (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  -- First cross against zero Hamiltonian; now use the two tests.
  have r : (0:Ham).Ride 0 (F p) 1 W := by
    refine ⟨Ham.cross_zero hr.initial, fun u _ y => ?_⟩
    have h := hr.clear 0 left_mem_uIcc y
    rw [Ham.advance_self] at h
    rw [Ham.advance_zero]
    exact h
  have t := test zero_le_one ((cd.of_le (by decide)).tends) he hc.inside
    (fun z _ => Flat.good _ zero_lt_one) (flat_eq.symm ▸ r) hk
  rw [flat_eq] at t
  let F' e q := (pulse (s e) e).advance 0 (F q) 1
  have tend : Front.Tends 8 right F' F p := by
    simpa only [Ham.advance_zero, F', pulse, id_eq] using t.tends_fixed
  have t' := test ht tend tendsto_const_nhds hc.post (fun z hz => Coarse.good hz.2.2) hr hk
  -- This gives genuine propagation and identification at post times.
  have success : ∀ᶠ z in right ×ˢ 𝓝 p,
      (H (s z.1)).Ride 0 (F z.2) (s z.1).T (s z.1).top ∧
        ∀ v, v-z.1^2 ∈ Icc 0 Z → (post (s z.1)).advance 0 (F' z.1 z.2) (v-z.1^2) =
          (H (s z.1)).advance 0 (F z.2) v := by
    have hp : ∀ᶠ e in right, 0 < e := self_mem_nhdsWithin
    filter_upwards [t.ride r (fun _ _ => continuousAt_const),
      t'.ride hr (fun _ _ => continuousAt_const), tendsto_snd.eventually hf,
      tendsto_fst.eventually hs, tendsto_fst.eventually hp] with z hz hz' h hs' hp'
    have ride := hz h.2.ride.initial.sphere
    exact both hs' ht hp' ride (hz' ride.final.sphere)
  -- At post times in the fixed interval, shifting by the pulse duration is
  -- negligible in the stability test. This uses the room at both ends.
  have st : Slice.Tends 8 right (fun e => view (s e) (a e) ∘ F) (Coarse.view ∘ F) p := by
    unfold view Coarse.view Function.comp
    refine slice_tends (by decide) ha (fun v hv => ?_)
    have sq : Tendsto (fun e => e^2) right (𝓝 0) := by simpa using he.pow 2
    have time : TendsCAt 8 right (fun e z => z.2-e^2) Prod.snd (p,v) :=
      (tendsCAt_snd.sub (tendsCAt_const sq)).congr (.of_forall fun _ => rfl)
        (.of_forall fun _ => sub_zero _)
    refine ((t'.sub (post_uIcc hZ hv)).tends.comp (g₀ := id) (q := (p,v))
      (tendsCAt_fst.prodMk time)).congr ?_ (.of_forall fun _ => rfl)
    have ts : Tendsto (fun z => (z.1,z.2.1)) (right ×ˢ 𝓝 (p,v)) (right ×ˢ 𝓝 p) :=
      tendsto_fst.prodMk tendsto_snd.fst_nhds
    have hv' : Icc 0 Z ∈ 𝓝 v := Icc_mem_nhds (post_interval hZ hv).1 (post_interval hZ hv).2
    filter_upwards [ts.eventually success, time.tendsto.eventually hv'] with z hz hv''
    exact hz.2 _ hv''
  refine ⟨st, ?_⟩
  filter_upwards [success, st.good (by decide) hg, tendsto_fst.eventually hs] with z hz h hs'
  refine ⟨hz.1, h (slice_sphere _ _) (fun v hv => (hz.1.regular v ?_).sphere)⟩
  obtain ⟨hv₁,hv₂⟩ := post_interval hZ hv
  exact Icc_subset_uIcc ⟨hv₁.le, hs'.time.symm ▸ hv₂.le.trans
    (le_add_of_nonneg_left (sq_nonneg _))⟩

lemma fits (h : Tuned Z δ F) :
    Screen δ right (fun e => view (s e) (a e) ∘ F) (Coarse.view ∘ F) ∧
      ∀ᶠ e in right, ∀ᶠ w in 𝓝ˢ (box N), Fits δ (s e) (a e) (F w) := by
  unfold Tuned at h
  have loc p hp := local_fit hZ hk hs hc ha (h.filter_mono (nhds_le_nhdsSet (x := p) hp))
  exact ⟨⟨fun p hp => (h.self_of_nhdsSet p hp).2.good, fun p hp => (loc p hp).1⟩,
    around compact_box fun p hp => (loc p hp).2⟩

end Fine

/-!
## Edge templates and recovery

Combines the shape calculation and the shot limit. The resulting
prototype is robust under the actual block joins, using propagation
through each joined block, stability, and exact time translation.
-/

open Optics Rocket Block Fine AP.KP

attribute [local instance] cells

lemma shift {c : Cell Param} {d : Cue Param} {p : Param} {f : Front}
    (h : c.Ride 1 d p f) (ht : 0 ≤ d.T) (x : ℝ) :
    let T := c.tank d x
    let C := c.chest d x p
    T.Ride (x+d.T) f C ∧ ∀ t ∈ Icc 0 d.T, T.track f C (x+t) = c.front 1 d p f t := by
  intro T C
  have r := h.push_global (G := T.ham C) (W' := T.W) ht x 1 one_pos
  simp only [one_mul] at r
  refine r (by simp [T, Cell.tank]) (fun u q => engine_congr (fun _ _ => ?_))
  simp [Cue.lapse, AP.Scri.lapse, AP.Scri.tilt, AP.Pt.v, AP.Pt.w, AP.Pt.u,
    C, T, Cell.tank, Cell.chest]

variable {Z δ ε : ℝ} {a : V 3}

/-- Estimates from a track agreeing after the pulse (parameter germs suffice). -/
lemma transfer {T : Tank} {C : Param → Chest} {f : Front}
    {F : Param → ℝ → Front} {P : Patterns 3}
    (h : ∀ᶠ p in 𝓝ˢ params, (slice a (F p)).Good δ)
    (hc : (patterns (slice a ∘ F)).Close P ε)
    (hr : ∀ᶠ p in 𝓝ˢ params, T.Ride Z f (C p) ∧ EqOn (F p) (T.track f (C p)) Slice.post) :
    T.Rides Z δ a f C ∧ (T.patterns a f C).Close P ε := by
  have tr := (h.and hr).mono fun p hx =>
    hx.1.transfer (t := T.slice a f (C p)) hx.2.2 rfl
  have ev (z) (hz : z ∈ panel 3) :=
    (continuousAt_fst (p := z)).eventually (tr.filter_mono (nhds_le_nhdsSet hz.1))
  refine ⟨(hr.and tr).mono (fun _ hx => ⟨hx.1.1, hx.2.1⟩), ⟨?_,?_⟩⟩
  · intro z hz
    refine le_trans (jnorm_congr ?_).le (hc.f_est z hz)
    exact (ev z hz).mono fun y hy => congrArg (· y.2 - P.f y) hy.2.1.symm
  · intro z hz
    refine le_trans (jnorm_congr ?_).le (hc.A_est z hz)
    exact (ev z hz).mono fun y hy => congrArg (· y.2 - P.A y) hy.2.2.symm

variable {N : ℕ}

lemma tilt {u : Tilt N} (hu : u.Small) :
    Tendsto u.map (𝓝ˢ params) (𝓝ˢ (box N)) := by
  have ct : Continuous u.map := continuous_fst.prodMk
    (continuous_const.add (u.L.continuous.comp continuous_snd))
  apply ct.tendsto_nhdsSet
  intro w hw
  have hx : ‖w.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hw.2
  refine ⟨hw.1, mem_closedBall_zero_iff.mpr ?_⟩
  calc
    ‖u.p + u.L w.2‖ ≤ ‖u.p‖ + ‖u.L w.2‖ := norm_add_le _ _
    _ ≤ 0.1 + 0.1 * 1 := add_le_add hu.1 ((u.L.le_opNorm _).trans (by gcongr; exact hu.2))
    _ ≤ 1 := by norm_num

lemma recover (hZ : 5 < Z) {s : Shot} {m e} (hs : s.Good m Z e)
    {F : ℝ × V N → Front} (hf : ∀ᶠ w in 𝓝ˢ (box N), Fits δ s a (F w)) :
    Recovery (patterns (view s a ∘ F)) F Z δ a s := by
  intro u hu B j S hS ht k hk b hb hw ε he
  have hz : Z ≤ s.T := hs.time.symm ▸ le_add_of_nonneg_left (sq_nonneg _)
  have post {v} (hv : v ∈ Slice.post) : v ∈ Icc 0 s.T :=
    ⟨(Coarse.post_interval hZ hv).1.le, (Coarse.post_interval hZ hv).2.le.trans hz⟩
  let f := F ∘ u.map
  let d : Cue Param := s.cue
  let track i p := (b i).front 1 d p ((S i).front p)
  have hf' : ∀ᶠ p in 𝓝ˢ params, Fits δ s a (f p) := (tilt hu).eventually hf
  have base : s.cell.Rides d params f (s.cell.finish d f) :=
    hf'.mono fun _ h => ⟨h.1, rfl⟩
  -- Use ordinary cell stability through the shot at fixed spin scale.
  have valid := hs.valid 3 params
  obtain ⟨rides,_,conv⟩ := CellAPI.stable (k := 8) (by decide) hk compact_box hb hw ht (by
    filter_upwards [hS] with i h
    filter_upwards [h.1.rides] with p hp
    rw [← hp.2]
    exact hp.1.final.sphere) valid base
  -- So post convergence gives slice convergence, and then eventual goodness.
  have scr : Screen δ atTop (fun i => slice a ∘ track i) (view s a ∘ f) :=
    ⟨fun p hp => (hf'.self_of_nhdsSet p hp).2, fun p hp =>
      slice_tends (by decide) tendsto_const_nhds (fun v hv => conv p hp v (post hv))⟩
  have near : ∀ᶠ i in atTop, ∀ᶠ p in 𝓝ˢ params,
      (b i).Ride 1 d p ((S i).front p) → (slice a (track i p)).Good δ :=
    around compact_box fun p hp => ((scr.tends p hp).good (by decide) (scr.good p hp)).mono
      fun _ h r => h (slice_sphere _ _) (fun v hv => (r.regular v (Icc_subset_uIcc (post hv))).sphere)
  filter_upwards [hS, rides, near, scr.close he] with i h r g close
  intro z n hn x y c hc hj T C
  refine transfer ?_ close ?_
  · filter_upwards [g,r] with p hp rp using hp rp.1
  -- Finally transfer to the actual joined tank, shifting time.
  obtain ⟨jr,eq⟩ := CellAPI.joined h.1.rides r h.1.plays.good valid.good h.2 hn hc hj
  have ht₀ : 0 < z.cue.T := h.1.plays.good.pos
  filter_upwards [jr, eq] with p rp eqp
  obtain ⟨ride,eqt⟩ := shift rp.1 hc.good.pos.le (-z.cue.T)
  refine ⟨ride.sub (Icc_subset_uIcc ?_), ?_⟩
  · change Z ∈ Icc (-z.cue.T) (-z.cue.T + (z.cue.T+s.T))
    constructor <;> linarith
  · intro v hv
    have hm : z.cue.T + v ∈ Icc 0 (z.cue.T + s.T) :=
      ⟨add_nonneg ht₀.le (post hv).1, by gcongr; exact (post hv).2⟩
    have eq := (eqt _ hm).trans (eqp v (post hv))
    rw [neg_add_cancel_left] at eq
    exact eq.symm

public theorem templates : TemplateAPI where
  make hs _ hm _ _ hZ hδ := by
    filter_upwards [Coarse.steer hs hm hZ hδ] with η h
    obtain ⟨t,n,v,h⟩ := h
    refine ⟨t,n,v,fun ε he => ?_⟩
    filter_upwards [h ε he, self_mem_nhdsWithin] with τ h hp
    intro k hk m s hs hc a ha
    obtain ⟨scr,fit⟩ := fits hZ hk hs hc ha h.1
    filter_upwards [hs, fit, scr.match_near v hp h.2, scr.reg_near] with e hs hf hmatch hr
    exact ⟨_, hr (fun w hw => (hf.self_of_nhdsSet _ hw).2), hmatch, recover hZ hs hf⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
