module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver.Pane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Faint

/-!
# Observation slopes in the wall experiment

ADn3, ADp. We are at a usable station and working on its compact past.
We estimate solutions for steps in the controls, including the short
pulse experiments, then read the induced steps in the records.

There are two levels of approximation to keep distinct:
at finite pulse width we do *not* need that the performance packet is
an actual solution to linear order; we only need small errors for
residuals (and data). And even the step-size asymptotics do *not* ask
for a derivative of the solution operator: we estimate secants,
with a drifting base point. This will give the required ample slopes.

The reader gives the correspondence between the leading spin amplitudes
and the pure jets sent to the record. In particular the spin amplitude
can be recovered linearly: we deduce it using order-zero observations
and passing to the limit in actual secants.

* `Venue.response`: secant comparison on the past, in any step experiment
* `Session`: the setup including a screen
* `Session.tends_sample`: reading secant jets
* `Session.stable`: application to strict stability of the sampled jets
* `Pulse.drift`: indices for steps along pulse directions
* `Pulse.responsive`: application to incoming pulse experiments
* `Pulse.attain`: from these to slope access
* `Pulse.noteRange`: packet asymptotics give jet access & polarization recovery
* `Session.radial`: ample control

End result: StudioAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped VacuumCollapse.Extensions.Matrix PayGrade

open Filter Set Ultra CEFE Sweep
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar

variable {N : ℕ}

/-! ## Secants of partials with moving observation point -/

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι : Type} {l : Filter ι} {x : V 3}
    {f g h : ι → V 3 → G} {f₀ : V 3 → G}
    {y z : ι → V 3} {c : ι → ℝ} {a : G}

private lemma tends_pds (hf : TendsCAt N l f f₀ x) (d : List (Fin 3)) (m : ℕ)
    (le : d.length + m ≤ N) :
    TendsCAt m l (fun i => pds d (f i)) (pds d f₀) x := by
  induction d generalizing m with
  | nil => exact hf.of_le (by simpa using le)
  | cons i d ih =>
      rw [List.length_cons] at le
      exact ((ih (m+1) (by omega)).fderiv_right le_rfl).clm_apply tendsCAt_fixed

private lemma tends_secant
    (hf : TendsCAt N l f f₀ x) (hg : TendsCAt N l g f₀ x)
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hs : Tendsto (fun i => c i • (z i - y i)) l (𝓝 0))
    (he : Faint N l (fun i => c i • (g i - f i) - h i) x)
    (d : List (Fin 3)) (le : d.length+1 ≤ N)
    (ha : Tendsto (fun i => pds d (h i) (y i)) l (𝓝 a)) :
    Tendsto (fun i => c i • (pds d (g i) (z i) - pds d (f i) (y i))) l (𝓝 a) := by
  -- First move the observation point; this effect tends to zero. The other
  -- effect is the partial of the proposed change h, plus an error tending to zero.
  let e i := c i • (g i - f i) - h i
  have te : TendsCAt N l e 0 x := he.atPoint
  have step := (tends_pds hg d 1 le).tendsto_smul_sub hy hz hs
  rw [map_zero] at step
  have t := tendsto_id.prodMk hy
  have err : Tendsto (fun i => pds d (e i) (y i)) l (𝓝 0) := by
    simpa only [pds_zero, Pi.zero_apply] using! (tends_pds te d 1 le).tendsto.comp t
  have tot := step.add (err.add ha)
  rw [zero_add, zero_add] at tot
  refine tot.congr' ?_
  have cd {g : ι → V 3 → G} {g₀} (h : TendsCAt N l g g₀ x) :
      ∀ᶠ i in l, ContDiffAt ℝ d.length (g i) (y i) :=
    t.eventually (h.eventually_contDiffAt (by paygrade [le]) (by simp))
  filter_upwards [cd hf, cd hg, cd te] with i hf hg he
  have hi : h i = c i • (g i - f i) - e i := (sub_sub_cancel ..).symm
  have cd_sec : ContDiffAt ℝ d.length (c i • (g i - f i)) (y i) :=
    (hg.sub hf).const_smul (c i)
  rw [hi, pds_sub cd_sec he, pds_const_smul, pds_sub hg hf, add_sub_cancel,
    ← smul_add, sub_add_sub_cancel]

end

section
open SmoothBranching.Extensions

/-! ## Responses at a Venue -/

/-- Render packets to this accuracy to control jets through N.
The two spare derivatives also cover motion of the observation point. -/
def budget (N : ℕ) := Sweep.price (N+2)

attribute [local fees] budget Sweep.price

lemma funded {L : Lens} (ok : L.mode.Allows N) :
    Foundation.Allows L (budget N) := by paygrade [ok]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {F : Foundation E} {L : Lens} {C : Company E}
    {u : E} {q : V 4}
    {ι : Type} {l : Filter ι} {t : ι → ℝ} {v w : ι → E} {h : ι → Wave}

/-- Small control step, at scale t, with drifting base. -/
structure Motion (l : Filter ι) (u : E) (v w : ι → E) (t : ι → ℝ) : Prop where
  before : Tendsto v l (𝓝 u)
  after : Tendsto w l (𝓝 u)
  tends : Tendsto t l (𝓝[≠] 0)

omit [AddCommGroup E] [Module ℝ E] in
lemma Motion.size (m : Motion l u v w t) : ∀ᶠ i in l, 0 < |t i| ∧ |t i| ≤ 1 := by
  have t' := (m.tends.mono_right nhdsWithin_le_nhds).abs
  rw [abs_zero] at t'
  exact ((m.tends.eventually self_mem_nhdsWithin).mono fun _ h => abs_pos.mpr h).and
    (t'.eventually (ge_mem_nhds one_pos))

/-- Actual effect through the point, approximated at the step scale. -/
structure Response (N : ℕ) (C : Company E) (q : V 4) (l : Filter ι) (u : E)
    (v w : ι → E) (t : ι → ℝ) (h : ι → Wave) : Prop extends Motion l u v w t where
  faint : Faint (N+2) l (fun i => (t i)⁻¹ • (C.y (w i) - C.y (v i)) - drum.extend (h i)) q

def discrepancy (R : Wave → Wave) (C : Company E) (v : E) (t : ℝ) (h : Wave) : Wave :=
  t⁻¹ • (R (C.y v + t • h) - R (C.y v))

-- Change of notation via an abstract operator to keep reductions light.

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
private lemma discrepancy_fades
    {R : Wave → Wave} {p : V 4} (k : ℕ) (b b' : ι → Slice)
    (hd : Faint k l (fun i => discrepancy R C (v i) (t i) (h i)) p) :
    let a : StepData ι := ⟨b, b', t, C.y ∘ v, h⟩
    Faint k l (fun i => (a.t i)⁻¹ • (R (a.w i) - R (a.v i))) p :=
  hd

section
variable [WP] [Propagation] [Seeley.Theory] [Geometry.TubeAPI]

lemma Venue.response (s : Venue F L C u q) (ok : L.mode.Allows N) (m : Motion l u v w t)
    (tiny : ∀ p ∈ past L C u q, Faint (budget N) l (fun i => t i • h i) p)
    (pde : ∀ p ∈ past L C u q,
      Faint (budget N) l (fun i => discrepancy F.P.resid C (v i) (t i) (h i)) p)
    (wall : ∀ p ∈ past L C u q ∩ drum.wall,
      Faint (budget N) l (fun i => discrepancy (readBC (room F)) C (v i) (t i) (h i)) p)
    (bottom : ∀ x, tx 0 x ∈ past L C u q →
      Faint (budget N) l (fun i => F.sec (w i) (v i) (t i) - h i ∘ tx 0) x) :
    Response N C q l u v w t h := by
  refine ⟨m, ?_⟩
  have cap : Sweep.price (N+2) ≤ peak L := by paygrade [ok]
  have range : Sweep.price (N+2) ≤ L.mode.level (span L) := by paygrade [ok]
  have ps : PlaysStep (room F) (past L C u q) C.O (C.y u) (N+2) l
      ⟨F.bottom ∘ v, F.bottom ∘ w, t, C.y ∘ v, h⟩ :=
    ⟨s.site_past (by omega) cap, s.nbd_past, m.size,
     m.before.eventually (s.ev_solution s.control),
     fun _ hx =>
      ((s.rises_bottom hx cap).atPoint.reindex m.before).eventually_contDiffAt le_rfl (by simp),
     fun _ hp => (s.rises hp range).reindex m.before,
     m.after.eventually (s.corners s.memU),
     fun _ hp => tiny _ hp,
     fun _ hp => discrepancy_fades _ (F.bottom ∘ v)
       (F.bottom ∘ w) (R := (room F).P.resid) ((pde _ hp).of_le (Nat.sub_le ..)),
     fun _ hp => discrepancy_fades _ (F.bottom ∘ v) (F.bottom ∘ w) (wall _ hp),
     bottom⟩
  exact ps.compare (m.after.eventually (s.ev_solution s.control)) s.center

lemma Venue.response_zero (s : Venue F L C u q) (ok : L.mode.Allows N) (m : Motion l u v w t)
    (hs : Tendsto (fun i => (t i)⁻¹ • (w i - v i)) l (𝓝 0)) :
    Response N C q l u v w t 0 := by
  refine s.response ok m ?_ ?_ ?_ ?_
  · intro p _
    simp only [Pi.zero_apply, smul_zero]
    exact Faint.zero
  · intro p _
    simp only [Pi.zero_apply, discrepancy, smul_zero, add_zero, sub_self]
    exact Faint.zero
  · intro p _
    simp only [Pi.zero_apply, discrepancy, smul_zero, add_zero, sub_self]
    exact Faint.zero
  · intro x hx
    simp only [Pi.zero_apply, Pi.zero_comp, sub_zero]
    exact s.ready.stable _ (funded ok) _ s.memU m.before m.after m.tends hs _ (s.lit hx)

end

/-! ## Observations -/

variable (F L C u) (S : Screen)

abbrev listen := L.station ∘ S.e

def send (x : V 3) := reader.send (F.P.screenPort L.station S x)
def recv (x : V 3) := reader.recv (F.P.screenPort L.station S x)

def traceSpin (y : Wave) (x : V 3) := (y (listen L S x)).spin

def relay (y : Wave) (x : V 3) := send F L S x (traceSpin L S y x)

abbrev observation := S.read (signal L C u)

/-- The setting for a screen reading. -/
structure Session (x : V 3) : Prop extends Ensemble F L C where
  control : u ∈ C.U
  valid : S.Valid
  screen : x ∈ S.D
  target : S.e x ∈ targets F L

variable {F L C u S} {x : V 3}

private lemma eval_of_faint {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : ι → V 3 → G} {a : G} (he : Faint N l (fun i => f i - g i) x)
    (hg : Tendsto (fun i => g i x) l (𝓝 a)) :
    Tendsto (fun i => f i x) l (𝓝 a) := by
  have hd : Tendsto (fun i => f i x - g i x) l (𝓝 0) :=
    he.atPoint.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  simpa using hd.add hg

lemma Setting.listen_cd (s : Setting F L) (h : CdAt (flat 3) cyl ∞ S.e x) :
    ContDiffAt ℝ ∞ (listen L S) x :=
  cdAt_flat_iff.mp ((s.focus.station_cd _).comp _ h)

/-- Send is smooth even at limiting points (within the triangle).
Check parameters using the reference. -/
lemma Setting.cd_send_at [Gauge.PlateAPI] [ReaderAPI] (s : Setting F L)
    (valid : S.Valid) (hx : x ∈ S.D) (hp : listen L S x ∈ L.B.K) :
    ContDiffAt ℝ ∞ (Solver.send F L S) x := by
  have cd := s.listen_cd (valid.cd.cdAt (valid.isOpen.mem_nhds hx))
  have wall : listen L S x ∈ drum.wall := mem_wall.mpr (s.focus.depth_zero _)
  have hn := (s.ready.exact _ ⟨s.in_band hp, drum.wall_subset_tube wall⟩).2
  have port : ContDiffAt ℝ ∞ (F.P.screenPort L.station S) x :=
    contDiffAt_const.prodMk (((hn.smooth_wall wall).cd.comp _ cd).prodMk
      (cd.jacmat (by simp)))
  exact (reader_valid.screenPort s.base_setup valid hx (s.in_band hp)).cd_send.comp _ port

lemma Setting.tends_relay [Gauge.PlateAPI] [ReaderAPI] (s : Setting F L)
    (valid : S.Valid) (hx : x ∈ S.D) (hp : listen L S x ∈ L.B.K)
    (ht : TendsCAt N (𝓝 u) C.y (C.y u) (listen L S x)) :
    TendsCAt N (𝓝 u) (fun v => relay F L S (C.y v)) (relay F L S (C.y u)) x := by
  have cd := s.listen_cd (valid.cd.cdAt (valid.isOpen.mem_nhds hx))
  exact ((s.cd_send_at valid hx hp).of_le (cast_le_infty _)).tendsCAt.clm_apply
    (((cd.of_le (cast_le_infty _)).tendsCAt.andThen ht).snd)

namespace Session

variable (s : Session F L C u S x)
include s

lemma cdAt : CdAt (flat 3) cyl ∞ S.e x :=
  s.valid.cd.cdAt (s.valid.isOpen.mem_nhds s.screen)

lemma smooth : ContDiffAt ℝ ∞ (listen L S) x :=
  s.listen_cd s.cdAt

lemma wall (y : V 3) : listen L S y ∈ drum.wall :=
  mem_wall.mpr (s.focus.depth_zero _)

lemma ev : ∀ᶠ a in 𝓝 u ×ˢ 𝓝 x, Session F L C a.1 S a.2 :=
  eventually_prod_iff.mpr ⟨_, s.open_control.eventually_mem s.control, _,
    (s.valid.isOpen.eventually_mem s.screen).and
      (s.cdAt.continuousAt.eventually (s.open_targets.eventually_mem s.target)),
    fun {_} h {_} hx => ⟨s.toEnsemble, h, s.valid, hx.1, hx.2⟩⟩

lemma visits (hv : Tendsto v l (𝓝 u)) :
    ∀ᶠ a in l ×ˢ 𝓝 x, Session F L C (v a.1) S a.2 :=
  (hv.prodMap tendsto_id).eventually s.ev

lemma cd_trace {a : Wave} (ha : ContDiffAt ℝ N a (listen L S x)) :
    ContDiffAt ℝ N (traceSpin L S a) x :=
  (ha.comp _ (s.smooth.of_le (cast_le_infty _))).snd

lemma sec_trace (r : Response N C (listen L S x) l u v w t h) :
    Faint (N+2) l (fun i =>
      (t i)⁻¹ • (traceSpin L S (C.y (w i)) - traceSpin L S (C.y (v i))) -
      traceSpin L S (h i)) x := by
  have h := (r.faint.comp (s.smooth.of_le (cast_le_infty _))).post (f := fun _ => State.spin)
    contDiffAt_snd.snd (.of_forall fun _ => rfl)
  refine h.congr (.of_forall fun a => ?_)
  rw [Pi.sub_apply, Drum.extend, drum.collar.extend_eq
    (drum.wall_subset_tube (s.wall _))]
  rfl

variable [Geometry.TubeAPI] [Propagation]

lemma venue_here : Venue F L C u (listen L S x) :=
  s.station s.control s.target

section
variable [Gauge.PlateAPI] [ReaderAPI]

lemma cd_send : ContDiffAt ℝ N (Solver.send F L S) x :=
  (s.cd_send_at s.valid s.screen s.venue_here.center_K).of_le (cast_le_infty _)

lemma fiber : FiberLinearAt N (fun y z => Solver.send F L S y z) x :=
  ⟨fun z => (s.cd_send.comp (x, z) contDiffAt_fst).clm_apply contDiffAt_snd,
    .of_forall fun _ => ⟨map_add _, map_smul _⟩⟩

lemma cd_relay {a : Wave} (ha : ContDiffAt ℝ N a (listen L S x)) :
    ContDiffAt ℝ N (relay F L S a) x :=
  s.cd_send.clm_apply (s.cd_trace ha)

end

variable [Seeley.Theory] [Gauge.PlateAPI]

lemma listener : Listener (listen L S) x := by
  refine ⟨s.smooth, .of_forall fun _ => s.focus.depth_zero _, fun a b he => ?_⟩
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (s.valid.det _ s.screen)))
  apply (s.param s.control).rank s.target
  have eq := jac_comp (M := flat 3) (f := S.e) x ((s.focus.station_cd _).of_le (by decide))
    (s.cdAt.of_le (by decide))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← eq, jac_flat]
  change matCL 4 3 ((matCL 4 3).symm _) a = matCL 4 3 ((matCL 4 3).symm _) b
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact he

variable [CurvatureAPI] [Wall.FGAPI] [ReaderAPI]

lemma reading : reader.Correct (F.P.screenPort L.station S x)
    (traceSpin L S (C.y u) x) (observation L C u S x) :=
  s.correct s.control s.valid s.screen s.target

lemma relay_eq : relay F L S (C.y u) x = observation L C u S x :=
  s.reading.send_eq

lemma recv_eq : recv F L S x (observation L C u S x) = traceSpin L S (C.y u) x :=
  s.reading.recv_eq

lemma sec_observation (r : Response N C (listen L S x) l u v w t h) :
    Faint (N+2) l (fun i =>
      (t i)⁻¹ • (observation L C (w i) S - observation L C (v i) S) -
      relay F L S (h i)) x := by
  refine ((s.sec_trace r).post (s.fiber.cd 0) (.of_forall fun _ => map_zero _)).congr ?_
  filter_upwards [s.visits r.before, s.visits r.after] with _ hv hw
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, ← hv.relay_eq, ← hw.relay_eq,
    relay]

/-- Recovery via *actual* secants, not assuming the packet itself solves any
constraints exactly. Intended at pulse order zero. -/
lemma recover [l.NeBot] (r : Response N C (listen L S x) l u v w t h)
    {A : Spin} (ha : Tendsto (fun i => traceSpin L S (h i) x) l (𝓝 A)) :
    recv F L S x (send F L S x A) = A := by
  have lim := eval_of_faint (s.sec_trace r) ha
  refine tendsto_nhds_unique_of_eventuallyEq
    (((recv F L S x).continuous.tendsto _).comp (((send F L S x).continuous.tendsto _).comp lim))
    lim ?_
  filter_upwards [(r.before.prodMk tendsto_const_nhds).eventually s.ev,
      (r.after.prodMk tendsto_const_nhds).eventually s.ev] with i hv hw
  have ew := hw.relay_eq
  have ev := hv.relay_eq
  unfold relay at ew ev
  simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub,
    ew, ev, hw.recv_eq, hv.recv_eq]

variable [WP]

lemma tends (ok : L.mode.Allows N) :
    TendsCAt (N+2:ℕ) (𝓝 u) (fun v => observation L C v S) (observation L C u S) x :=
  (s.tends_relay s.valid s.screen s.venue_here.center_K
    (s.venue_here.rises s.venue_here.center (by paygrade [ok])).atPoint).congr
    (s.ev.mono fun _ h => h.relay_eq)
    (((tendsto_const_nhds.prodMk tendsto_id).eventually s.ev).mono fun _ h => h.relay_eq)

/-- Whole sampled jet secant, assuming convergence of the relayed bulk jet. -/
lemma tends_sample (ok : L.mode.Allows N) (r : Response N C (listen L S x) l u v w t h)
    {y z : ι → V 3} (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hs : Tendsto (fun i => (t i)⁻¹ • (z i - y i)) l (𝓝 0))
    {n} (cap : n ≤ N) {j : Pages n}
    (ht : Tendsto (fun i => Record.jet n (relay F L S (h i)) (y i)) l (𝓝 j)) :
    Tendsto (fun i => (t i)⁻¹ •
      (sampleJets (signal L C) S n (w i, z i) - sampleJets (signal L C) S n (v i, y i))) l (𝓝 j) :=
  tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun d =>
    tends_secant ((s.tends ok).reindex r.before) ((s.tends ok).reindex r.after)
      hy hz hs (s.sec_observation r) (List.ofFn d) (by rw [List.length_ofFn]; omega)
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht k) d)

lemma stable (n : ℕ) (ok : L.mode.Allows n) : Future.StableAt (sampleJets (signal L C) S n) (u, x) where
  continuousAt := by
    rw [ContinuousAt, nhds_prod_eq]
    exact tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun d =>
      (tends_pds (s.tends ok) (List.ofFn d) 1 (by rw [List.length_ofFn]; omega)).tendsto
  sec hv hw ht hn hs := by
    have step := s.venue_here.response_zero ok
      ⟨hv.fst_nhds, hw.fst_nhds, tendsto_nhdsWithin_iff.mpr ⟨ht, hn⟩⟩ hs.fst_nhds
    refine s.tends_sample ok step hv.snd_nhds hw.snd_nhds hs.snd_nhds le_rfl ?_
    have hr : relay F L S 0 = 0 := funext fun _ => map_zero (send F L S _)
    have zero (w : V 3) : Record.jet n 0 w = 0 :=
      funext fun _ => funext fun _ => by simp only [Record.jet, pds_zero, Pi.zero_apply]
    simp only [Pi.zero_apply, hr, zero]
    exact tendsto_const_nhds

end Session

/-! ## Short pulse experiments -/

namespace Pulse

/-- Index for taking drift/step limits with a pulse fixed, then the pulse limit. -/
abbrev Index (E : Type) := Step × (E × V 3) × ℝ

def drift (u : E) (x : V 3) : Filter (Index E) :=
  pulseFilter.curry (𝓝 (u, x) ×ˢ 𝓝[≠] 0)

def point (i : Index E) : V 3 := i.2.1.2
def base (i : Index E) : E := i.2.1.1
def time (i : Index E) : ℝ := i.2.2

def step (d : Step → E) (i : Index E) : E :=
  base i + time i • d i.1

private lemma curry_ne {X Y : Type} {k : Filter X} {l : Filter Y} [k.NeBot] [l.NeBot] :
    (k.curry l).NeBot := by
  refine ⟨fun e => ?_⟩
  have h : ∀ᶠ _ in k.curry l, False := by rw [e]; exact eventually_bot
  obtain ⟨_, hx⟩ := (eventually_curry_iff.mp h).exists
  exact hx.exists.choose_spec

local instance : pulseFilter.NeBot := curry_ne

local instance : (drift u x).NeBot := curry_ne

/-- Directions for pulsing in the mask, and their bulk response. -/
def Responsive (N : ℕ) (F : Foundation E) (C : Company E) (u : E) (q : V 4)
    (x : V 3) (m : V 3 → ℝ) (packet : Step → Wave) : Prop :=
  ∃ d : Step → E, (∀ i, d i ∈ F.directions m) ∧
    Response N C q (drift u x) u base (step d) time (packet ∘ Prod.fst)

omit [AddCommGroup E] [Module ℝ E] in
private lemma point_limit : Tendsto point (drift u x) (𝓝 x) :=
  tendsto_fst.snd_nhds.comp inner_tendsto

omit [AddCommGroup E] [Module ℝ E] in
private lemma slide_limit :
    Tendsto (fun i => (i.1, base i, time i)) (drift u x) (Foundation.slide u) := by
  have t : Tendsto (fun a => (a.1.1, a.2)) (𝓝 (u, x) ×ˢ 𝓝[≠] (0 : ℝ))
      (𝓝 u ×ˢ 𝓝[≠] 0) := tendsto_fst.fst_nhds.prodMk tendsto_snd
  unfold drift
  exact tendsto_def.mpr fun _ hs => mem_curry_iff.mpr <|
    (mem_curry_iff.mp hs).mono fun _ h => t.eventually h

private lemma motion [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (d : Step → E) :
    Motion (drift u x) u base (step d) time := by
  refine ⟨tendsto_fst.fst_nhds.comp inner_tendsto, ?_, tendsto_snd.comp inner_tendsto⟩
  have per (i : Step) :
      Tendsto (fun j => step d (i, j)) (𝓝 (u, x) ×ˢ 𝓝[≠] 0) (𝓝 u) := by
    rw [show 𝓝 u = 𝓝 (u + (0 : ℝ) • d i) from by rw [zero_smul, add_zero]]
    exact tendsto_fst.fst_nhds.add
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).smul tendsto_const_nhds)
  unfold drift
  exact tendsto_def.mpr fun _ h => mem_curry_iff.mpr (.of_forall fun i => per i h)

variable {b : Script} {A : Spin} {r : ℕ} {m : V 3 → ℝ} {packet : Step → Wave}

omit [AddCommGroup E] [Module ℝ E] in
private lemma discrepancy_play {R : Wave → Wave} {p : V 4}
    (hp : Plays N R (C.y u) packet p) (hr : Rises (N+1) (𝓝 u) C.y (C.y u) p) :
    Faint N (drift u x)
      (fun i => discrepancy R C (base i) (time i) ((packet ∘ Prod.fst) i)) p := by
  let k := 𝓝 (u, x) ×ˢ 𝓝[≠] (0 : ℝ)
  have ht : Tendsto Prod.snd k (𝓝[≠] 0) := tendsto_snd
  have hv : Tendsto (fun i => i.1.1) k (𝓝 u) := tendsto_fst.fst_nhds
  have h := hp ht (hr.reindex hv)
  exact h

/-- Pulse response by combining bottom and bulk approximations. -/
lemma responsive [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [WP] [Propagation] [Seeley.Theory] [Geometry.TubeAPI]
    (s : Venue F L C u q) (ok : L.mode.Allows N) {g : Score}
    (hb : F.Fires L (budget N) u m (g.direct ∘ tx 0) b)
    (hp : Performance (budget N) F.P (past L C u q) (C.y u) g q b A r packet) :
    Responsive N F C u q x m packet := by
  obtain ⟨d, hd, hb⟩ := hb r
  let k := 𝓝 (u, x) ×ˢ 𝓝[≠] (0 : ℝ)
  have ht : Tendsto Prod.snd k (𝓝[≠] 0) := tendsto_snd
  have le : (budget N+1 : ℕ) ≤ L.mode.level (span L) := by paygrade [ok]
  refine ⟨d, hd, s.response ok (motion d) ?_ ?_ ?_ ?_⟩
  · intro p _
    exact faint_steps (ht.mono_right nhdsWithin_le_nhds) (u := packet)
      (.of_forall fun i => (hp.cd i.1).contDiffAt)
  · intro _ h
    exact discrepancy_play (hp.pde _ h) (s.rises h le)
  · intro _ h
    exact discrepancy_play (hp.wall _ h) (s.rises h.1 le)
  · intro y hy
    have hl := (hb y (s.lit hy)).reindex (slide_limit (x := x))
    refine (hl.sub ((hp.bottom y hy).reindex outer_tendsto)).congr (.of_forall fun _ => ?_)
    simp only [Function.comp_apply, Pi.sub_apply, sub_sub_sub_cancel_right]
    rfl

omit [AddCommGroup E] [Module ℝ E] in
private lemma moving {G : Type} [TopologicalSpace G] {f : Step → V 3 → G} {a : G}
    (hc : ∀ i, ContinuousAt (f i) x)
    (ha : Tendsto (fun i => f i x) pulseFilter (𝓝 a)) :
    Tendsto (fun i => f i.1 (point i)) (drift u x) (𝓝 a) := by
  unfold drift
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨O, hO, op, hx⟩ := mem_nhds_iff.mp hs
  exact mem_curry_iff.mpr
    ((ha.eventually (op.eventually_mem hx)).mono fun i hi =>
      (tendsto_fst.snd_nhds.eventually
        ((hc i).eventually (op.eventually_mem hi))).mono fun _ h => hO h)

private lemma jet_cont {f : V 3 → Mat 3 3} (hf : ContDiffAt ℝ N f x) {n} (le : n ≤ N) :
    ContinuousAt (Record.jet n f) x :=
  continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun _ =>
    (hf.pds (m := 0) _ (by
      rw [zero_add, List.length_ofFn]; exact_mod_cast (show k.val ≤ N by omega))).continuousAt

section
variable [WP] [Propagation] [Seeley.Theory] [Geometry.TubeAPI]
    [Gauge.PlateAPI] [Wall.FGAPI] [CurvatureAPI] [ReaderAPI]

lemma attain (s : Session F L C u S x) (ok : L.mode.Allows N)
    (hw : Responsive N F C u (listen L S x) x m packet)
    (hc : ∀ i, ContDiff ℝ (budget N) (packet i))
    {n} (cap : n ≤ N) {j : Pages n}
    (hj : Tendsto (fun i => Record.jet n (relay F L S (packet i)) x) pulseFilter (𝓝 j)) :
    Future.Attain (Submodule.prod (F.directions m) ⊥)
      (sampleJets (signal L C) S n) (u, x) j := by
  obtain ⟨d, hd, hr⟩ := hw
  have jet := moving (u := u)
    (fun i => jet_cont (s.cd_relay (hc i).contDiffAt) (by paygrade [cap])) hj
  have hm := s.tends_sample ok hr point_limit point_limit
    (by simp only [sub_self, smul_zero]; exact tendsto_const_nhds) cap jet
  intro O hO
  unfold drift at hm
  obtain ⟨i, hi⟩ := (mem_curry_iff.mp (tendsto_def.mp hm O hO)).exists
  refine ⟨(d i, 0), ⟨hd i, Submodule.zero_mem _⟩, ?_⟩
  filter_upwards [hi] with z hz
  have e : z.1 + z.2 • (d i, (0 : V 3)) = (step d (i, z), point (i, z)) := by
    apply Prod.ext
    · rfl
    · simp [point]
  rw [e]
  exact hz

end

private lemma notes [PaintAPI] {φ : V 3 → ℝ} {a : ℕ → V 3 → Mat 3 3}
    {f : Step → V 3 → Mat 3 3} {r : ℕ}
    (hp : PaintAt N r φ a f x) (hz : φ x = 0) (n : ℕ) (cap : n ≤ N) :
    ∃ j : Pages n, Notes r (grad φ x) (a 0 x) j ∧
      Tendsto (fun i => Record.jet n (f i) x) pulseFilter (𝓝 j) := by
  choose val hv using fun (k : Fin (n+1)) (l : Fin k.val → Fin 3) =>
    hp.leading hz l (by omega)
  exact ⟨val, ⟨fun k h => funext fun l => (hv k l).2.1 h,
    fun k h l => (hv k l).2.2 h⟩,
    tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun l => (hv k l).1⟩

private lemma painted_zero [PaintAPI] {φ : V 3 → ℝ} {a : ℕ → V 3 → Spin}
    {f : Step → V 3 → Spin}
    (hp : PaintAt N 0 φ a f x) (hz : φ x = 0) :
    Tendsto (fun i => f i x) pulseFilter (𝓝 (a 0 x)) := by
  obtain ⟨_, ht, -, he⟩ := hp.leading hz (k := 0) Fin.elim0 (Nat.zero_le _)
  simpa [he rfl] using ht

/-- A polarization actually read on the station and access at orders through N. -/
def NoteRange (N : ℕ) (F : Foundation E) (L : Lens) (C : Company E) (u : E)
    (S : Screen) (x : V 3) (m : V 3 → ℝ) (ξ : V 3) (A : Spin) : Prop :=
  recv F L S x (send F L S x A) = A ∧
    ∀ n r, n ≤ N → ∃ j, Notes r ξ (send F L S x A) j ∧
      Future.Attain (Submodule.prod (F.directions m) ⊥) (sampleJets (signal L C) S n) (u, x) j

variable [WP] [Propagation] [Seeley.Theory] [Geometry.TubeAPI]
    [Gauge.PlateAPI] [Wall.FGAPI] [CurvatureAPI] [ReaderAPI]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [PaintAPI]

lemma noteRange (s : Session F L C u S x) (ok : L.mode.Allows N) {g : Score}
    (hz : g.direct (listen L S x) = 0)
    (hb : F.Fires L (budget N) u m (g.direct ∘ tx 0) b)
    (hp : ∀ r, ∃ h, Performance (budget N) F.P (past L C u (listen L S x)) (C.y u)
      g (listen L S x) b A r h) :
    NoteRange N F L C u S x m (grad (g.direct ∘ listen L S) x) A := by
  constructor
  · obtain ⟨h, hh⟩ := hp 0
    obtain ⟨a, he, ht⟩ := hh.trace _ _ s.listener rfl
    have hl := painted_zero ht hz
    rw [he] at hl
    obtain ⟨_, -, hr⟩ := responsive (x := x) s.venue_here ok hb hh
    exact s.recover hr (hl.comp outer_tendsto)
  · intro n r cap
    obtain ⟨h, hh⟩ := hp r
    obtain ⟨a, he, ht⟩ := hh.trace _ _ s.listener rfl
    obtain ⟨j, hn, hj⟩ := notes (ht.post s.fiber) hz n (by paygrade [cap])
    rw [he] at hn
    exact ⟨j, hn, attain s ok (responsive s.venue_here ok hb hh) hh.cd cap hj⟩

end Pulse

/-! ## Access on an aperture -/

variable {m : V 3 → ℝ}

private lemma Setting.mask_nhd (s : Setting F L)
    (hm : Box.Mask F.σ m) {z} (hz : m z < L.B.A z) :
    ∀ᶠ y in 𝓝 z, tx 0 y ∈ L.B.K → m y < L.B.A y := by
  by_cases h : tx 0 z ∈ L.B.K
  · have hr := (s.in_band h).2
    rw [depth_tx] at hr
    exact (hm.continuous.continuousAt.eventually_lt
      (s.focus.safe.graph_cd _ hr).continuousAt hz).mono fun _ h _ => h
  · exact ((continuous_const.tx continuous_id).continuousAt.eventually
      (L.B.closed_K.isOpen_compl.eventually_mem h)).mono fun _ h h' => (h h').elim

namespace Venue

lemma scene [Geometry.TubeAPI] [Propagation] [Seeley.Theory]
    (s : Venue F L C u q) (le : N ≤ peak L) : Scene N F.P (past L C u q) (C.y u) where
  sub := (s.drained_past s.control q).sub
  alpha := rfl
  c := rfl
  force := rfl
  sol := (s.site_past le_rfl (by paygrade)).exact
  reg _ h := ⟨(s.regular h).self_of_nhds.of_le le, (s.valid h).reg.self_of_nhds.of_le le⟩

lemma launch (s : Venue F L C u q) (ok : Foundation.Allows L N)
    (hm : Box.Mask F.σ m) {g : Score} {z}
    (hz : tx 0 z ∈ L.B.K → m z < L.B.A z) (pos : 0 < L.B.A z)
    (hg : g.Good (Foundation.issue N) (F.P.metric (C.y u)) (past L C u q) z q) :
    ∃ a, Launch (volume N) z (F.P.cof (C.y u) (tx 0 z)) (grad g.direct (tx 0 z)) a ∧
      ∀ i, F.Fires L N u m (g.direct ∘ tx 0) (a i) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (q 0) := ⟨le_rfl, hg.positive.le⟩
  have start := hg.mem 0 h0
  have hw := (hg.direct_wave 0 h0).self_of_nhds
  rw [hg.start] at start hw
  have hk := past_sub start
  have eq := (s.solve s.control).bottom z
    ⟨subset_of_mem_nhdsSet s.nbd hk, mem_tube.mpr hk.2.1⟩
  have ec : F.P.cof (C.y u) (tx 0 z) = F.cof u z := by
    rw [Foundation.cof, ← eq]
    rfl
  have em : F.P.metric (C.y u) (tx 0 z) = F.metric u z := by
    rw [Foundation.metric, ← eq]
    rfl
  have ht := (s.sol s.control hk).thread
  rw [em] at hw
  rw [ec] at ht ⊢
  exact s.ready.launch _ ok u s.memU z (s.lit start) pos m hm (hz hk) ht _ hw _
    (hg.direct.comp (contDiff_const.tx contDiff_id))
    (funext fun i => pd_tx_right (hg.direct.differentiable (by paygrade) _) i)

end Venue

omit [TopologicalSpace E] in
private lemma independent {A : Part → Spin} (ha : LinearIndependent ℝ A)
    (hr : ∀ i, recv F L S x (send F L S x (A i)) = A i) :
    LinearIndependent ℝ (fun i => send F L S x (A i)) := by
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro c hc
  apply ha
  have h := congrArg (recv F L S x) hc
  simpa only [map_sum, map_smul, hr, map_zero] using h

variable [WP] [Propagation] [Seeley.Theory] [Geometry.TubeAPI]
    [Gauge.PlateAPI] [Wall.FGAPI] [CurvatureAPI] [ReaderAPI]
    [PaintAPI] [ConcertAPI] [PhaseAPI]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma Session.radial (s : Session F L C u S x) (hq : 0 < L.B.gap (listen L S x))
    (hm : Box.Mask F.σ m)
    (hz : m (L.B.foot (C.g u) (listen L S x)) < L.B.A (L.B.foot (C.g u) (listen L S x))) :
    Radial L.mode (Submodule.prod (F.directions m) ⊥) (sampleJets (signal L C) S) (u, x) := by
  intro n ok
  have cap : (Foundation.issue (budget n)+100 : ℕ) ≤ peak L := by paygrade [ok]
  have v := s.venue_here
  obtain ⟨W, op, ne, sendable⟩ :=
    PhaseAPI.emit (Foundation.issue (budget n)) s.focus.safe (s.agrees s.control) s.listener v.center_K
      v.usable.1.2.1 hq (h := F.P.metric (C.y u))
      (fun _ h => ((v.regular_g h).of_le cap).and (s.scale u (past_sub h)))
      (U := {y | tx 0 y ∈ L.B.K → m y < L.B.A y}) (s.mask_nhd hm hz)
  refine ⟨W, ⟨op, ne⟩, ?_⟩
  intro ξ hξ
  obtain ⟨z, hz, pos, g, hg, rfl⟩ := sendable ξ hξ
  obtain ⟨a, ha, hb⟩ := v.launch (funded ok) hm hz pos hg
  obtain ⟨A, hi, hp⟩ := ConcertAPI.play (budget n) (v.scene (by paygrade [cap]))
    (hg.of_le (by paygrade)) ha
  have h0 := (hg.direct_core _ v.center).mpr
    ⟨_, ⟨hg.positive.le, le_rfl⟩, hg.finish⟩
  have notes i := Pulse.noteRange s ok h0 (hb i) (hp i)
  exact ⟨_, independent hi (fun i => (notes i).1), fun i n r _ => (notes i).2 n r⟩

lemma Ensemble.sound (s : Ensemble F L C) : (studio F C).Sound L where
  open_control := s.open_control
  zero := s.zero
  vent := s.ready.vent
  pos := s.ready.positive
  perfect _ hu := s.perfect hu
  start := s.start_g
  tends _ hu := s.tends_g hu
  uniform := s.uniform
  through S valid := by
    refine ⟨fun u => relay F L S (C.y u), ?_, ?_⟩
    · rintro u hu x ⟨hx, hx'⟩
      exact (show Session F L C u S x from ⟨s, hu, valid, hx, hx'⟩).relay_eq
    · intro u hu x hx hx'
      have hp : listen L S x ∈ L.B.K :=
        closure_minimal (t := L.station ⁻¹' L.B.K)
          (fun _ h => (s.station hu h).center_K)
          (s.compact.isClosed.preimage s.focus.station_cd.continuous) hx'
      exact s.tends_relay valid hx hp ((s.tends_low hu _ hp).of_le (by paygrade))
  regular u hu S hS x hx hz :=
    let a : Session F L C u S x := ⟨s, hu, hS, hx, hz⟩
    ⟨TendsCAt.of_forall_nat (by paygrade) fun _ ok =>
      (a.tends ok).of_le (by paygrade), a.stable⟩
  radial u hu S hS x hx hz hq _ hm hf :=
    Session.radial (u := u) (C := C) (F := F) (L := L) (S := S) (x := x)
      ⟨s, hu, hS, hx, hz⟩ hq hm hf
  support _ hu _ hw _ hm hd _ hz := s.support hu hw hm hd hz

end

theorem studioAPI [WP] [Propagation] [Seeley.Theory] [Geometry.TubeAPI]
    [Gauge.PlateAPI] [Wall.FGAPI] [CurvatureAPI] [ReaderAPI]
    [PaintAPI] [ConcertAPI] [PhaseAPI] [FoundationAPI] : StudioAPI where
  build {L} focus := by
    obtain ⟨E, add, mod, top, ha, hs, hm, F, ready⟩ := FoundationAPI.build focus
    have setting : Setting F L := ⟨ready, focus⟩
    obtain ⟨C, h⟩ := setting.exists_ensemble
    exact ⟨E, add, mod, top, ha, hs, hm, studio F C, h.sound⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Record.Solver.studioAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Solver
