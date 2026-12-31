module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureRide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.MarkerPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin.WaveLinRealize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Fusion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Pulse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Beacons and records; proof of the smooth futures theorem

We prove three surjectivity results, in the `Attain` sense (secants, robust to
moving the base control a little).
* The static tidal jet at an arbitrary post-event, arbitrary timelike
  velocity and spacelike measurement vector. At every base control.
* One row of the prescription problem: the curvature jet measurement
  on a ride. At zero control; using inputs raised above any shallower
  depth.
* And, for the sampling comparison on the diagonal line: any finite
  collection of tidal measurements on a ride, at every base control.
Then we construct families of "beacons", markers whose tidal fingerprints
distinguish them from entire regions of other spacetimes.

Applications:

* Put beacons on disjoint tiles covering almost all observer crossings.
  Prove detection (including derivative embedding and locally finite
  distinction, and distinction on samples), and local germ separation — giving Distinction.
* Auxiliary marker patch theorem.
* Deduce the principal conclusion on futures from SmoothFutures using
  persistence through maximalization.
* Finally, prescription: combine triangular fusion with beacon selection,
  using auxiliary rows and a separate marking tile. This gives distinction
  while realizing *every* record in the product balls.

See `makeSmoothAPI` for assembly of the whole smooth futures theorem
and `makeFutureTheorem` for its principal application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Lor Zone PDE Controls _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt
  Lor.flow Lor.Lives Lor.haul

variable {R : TrialSet} {S : Scene}

/-! ## Admissibility of pulses as tests -/

namespace BoxLab

variable {s : BoxLab R S} {v : s.E} {K : Set (V 4)}

lemma sliced (hv : v ∈ s.U) {x} (hx : x ∈ slab (window s.τ)) :
    Sliced (s.g v x) :=
  (s.trial.valid (inner_small hv)).sliced x hx

lemma det (hv : v ∈ s.U) {x} (hx : x ∈ slab (window s.τ)) :
    (s.g v x).det ≠ 0 :=
  (sliced hv hx).det_ne

lemma cdAt (hv : v ∈ s.U) {x} (hx : x ∈ slab (window s.τ)) :
    ContDiffAt ℝ ∞ (s.g v) x :=
  (s.tends hv x hx).contDiffAt

def pack (s : BoxLab R S) (v : s.E) (K : Set (V 4)) (P : Lin.Pack) : Prop :=
  P.Good (window s.τ) K (s.g v) ∧
  P.Secant (window s.τ) K (S.Λ * s.r ^ 2) s.trial.σ (s.g v)

lemma Ready.pack [Lin.Realize] (hs : s.Ready) (hv : v ∈ s.U) (hc : Confined s.τ K) :
    ∃ P, s.pack v K P := by
  have wide := (s.trial.valid (inner_small hv)).wide
  have sub := window_subset_wide (show s.τ ≤ 1 / 2 by linarith only [s.tiny])
  refine Lin.Realize.realize isOpen_window s.trial.σ_ok
    (Future.S.mk_univ (fun _ hx => (cdAt hv hx).contDiffWithinAt) (wide.per.mono sub))
    (fun _ hx => wide.symm _ (sub hx)) (fun _ => det hv) ?_
  intro x hx hk
  obtain ⟨n, hn⟩ := hc.sub ⟨hk, hx⟩
  filter_upwards [(continuousAt_id.add continuousAt_const).tendsto.eventually
    (isOpen_box.eventually_mem hn)] with y hy
  have van := hs.copies hv y ⟨n, box_mono (by norm_num) hy⟩
  rw [s.trial.residual] at van
  exact ⟨congrArg Prod.fst van, congrArg Prod.snd van⟩

lemma mode {P} (hp : s.pack v K P) (hc : Confined s.τ K)
    {h : Jet.Fld} (hh : Future.S (window s.τ) K h) (hs : ∀ x, (h x).IsSymm) :
    s.trial.a.Mode v.val K h
      (fun x => (P.L.wave (s.g v)⁻¹ h x, P.G.act h x)) where
  smooth := hh.cd
  test := s.trial.test hc hh (fun x _ => hs x)
  slope h₁ h₂ h₃ := by
    rw [s.trial.residual]
    exact hp.2 h₁ h₂ h₃ hh (fun x _ => hs x)

lemma test_zero (s : BoxLab R S) : s.trial.a.Test ∅ 0 := by
  refine s.trial.test ⟨isClosed_empty, ?_, by simp, by simp⟩ Future.S.zero (fun _ _ => by simp)
  simp [IsPeriodicSet4, PerSet]

/-! ## Tidal attainment -/

lemma upper {n : ℕ} (W : Submodule ℝ (V n))
    (h : ∀ k : Fin n, ∃ y ∈ W, y k ≠ 0 ∧ ∀ i < k, y i = 0) : W = ⊤ := by
  refine top_unique (fun x _ => ?_)
  have agree (k : ℕ) (hk : k ≤ n) : ∃ y ∈ W, ∀ i : Fin n, i.val < k → x i = y i := by
    induction k with
    | zero => exact ⟨0, W.zero_mem, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hxy⟩ := ih (Nat.le_of_succ_le hk)
      let j : Fin n := ⟨k, hk⟩
      obtain ⟨z, hz, ne, below⟩ := h j
      refine ⟨_, W.add_mem hy (W.smul_mem ((x j - y j) / z j) hz), fun i hi => ?_⟩
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      obtain hi | he := (show i ≤ j from Nat.le_of_lt_succ hi).lt_or_eq
      · rw [below i hi, mul_zero, add_zero]; exact hxy i hi
      · rw [he, div_mul_cancel₀ _ ne, add_sub_cancel]
  obtain ⟨y, hy, hxy⟩ := agree n le_rfl
  exact (show y = x from (funext fun i => hxy i i.isLt).symm) ▸ hy

variable {n : ℕ} {p : JPhase}

lemma tail {g h h' B : Jet.Fld} {φ : V 4 → ℝ}
    (hg : ContDiffAt ℝ ∞ g p.1) (hd : (g p.1).det ≠ 0)
    (hφ : ContDiffAt ℝ ∞ φ p.1) (hx : φ p.1 = 0)
    (hh : ContDiffAt ℝ ∞ h' p.1) (hb : ContDiffAt ℝ ∞ B p.1)
    (he : h =ᶠ[𝓝 p.1] fun y => h' y + φ y ^ (n+3) • B y) :
    dJ n g p h = dJ n g p h' := by
  let H y := φ y ^ (n+3) • B y
  rw [dJ_congr (h' := h' + H) EventuallyEq.rfl he,
    dJ_add (h' := H) hg hd hh ((hφ.pow _).smul hb)]
  apply add_eq_left.mpr
  obtain ⟨lead, lower⟩ := dJ_symbol (v := p.2.1) (e := p.2.2) (h := H)
    (.last n) hg hd hφ hx (a := fun y => φ y • B y) (hφ.smul hb)
    (Eventually.of_forall fun _ => by unfold H; rw [pow_succ, mul_smul]; rfl)
  funext k
  obtain hk | rfl := (Fin.le_last k).lt_or_eq
  · exact lower k hk
  · rw [smul_bil, hx, zero_mul, mul_zero] at lead
    exact lead

lemma rank
    {E Y : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {B : Submodule ℝ E} {F : E → Y} {x : E}
    (hs : Submodule.span ℝ {y | Attain B F x y} = ⊤) :
    ∀ y, Attain B F x y := attain_of_span hs (fun _ h => h)

lemma observable (hv : v ∈ s.U) (hx : p.1 ∈ slab (window s.τ)) :
    s.trial.a.Observable v p (J n) (dJ n (s.g v) p) where
  open_region := isOpen_slab isOpen_window
  reg h := (tendsCAt_J (h _ hx) (det hv hx)).of_le (by decide)
  slope h h' := dJ_secant (h _ hx) (det hv hx) (h' _ hx)

lemma Ready.tidal_mode [Lin.Realize] (hs : s.Ready)
    (hv : v ∈ s.U) (hx : p.1 ∈ patch s.τ) (hd : 0 < depth p.1)
    (hv' : bil (s.g v p.1) p.2.1 p.2.1 < 0) (he : 0 < bil (s.g v p.1) p.2.2 p.2.2)
    (k : Fin (n+1))
    {Z : Set (V 4)} (sub : Z ⊆ patch s.τ) (fin : Z.Finite)
    (apart : ∀ z ∈ Z, Apart s.τ (s.g v) p.1 z) :
    ∃ (ι : Type) (l : Filter ι) (K : Set (V 4)) (h : ι → Jet.Fld)
      (r : ι → V 4 → Mat 4 4 × V 4) (y : V (n+1)),
      l.NeBot ∧ (∀ i, s.trial.a.Mode v.val K (h i) (r i)) ∧
      TendsCOn ∞ l r 0 (slab (window s.τ)) ∧
      TendsCOn 1 l h 0 (slab (window s.τ)) ∧
      (∀ i, dJ n (s.g v) p (h i) = y) ∧
      (∀ i (p' : JPhase), p'.1 ∈ Z → dJ n (s.g v) p' (h i) = 0) ∧
      y k ≠ 0 ∧ ∀ j < k, y j = 0 := by
  obtain ⟨K, φ, hc, tube, tt, disj⟩ := hs.tubes hv _ hx hd _ _ hv' he Z sub fin apart
  obtain ⟨P, hp⟩ := hs.pack hv hc
  obtain ⟨M, symm, hk, ne⟩ := Pulse.exists_polarization tube hp.1 tt
  have cd := cdAt hv tube.mem_q
  have det := det hv tube.mem_q
  have φcd := tube.phi_S.contDiffAt tube.open_I tube.mem_q
  obtain ⟨ι, l, h, A, hcA, hA, hn, hh, hm, he, hsmall, herr⟩ :=
    pulse_symbol tube hp.1 M symm hk (k.val + 2) (by omega) (n + 3)
  let h' y := φ y ^ (k.val + 2) • A y
  obtain ⟨lead, lower⟩ := dJ_symbol (v := p.2.1) (e := p.2.2) (h := h') k
    cd det φcd tube.phi_q hcA EventuallyEq.rfl
  refine ⟨ι, l, K, h, _, _, hn, fun i => mode hp hc (hh i) (hm i), herr, hsmall,
    ?_, ?_, ?_, lower⟩
  · intro i
    obtain ⟨B, hb, eq⟩ := he i
    exact tail cd det φcd tube.phi_q ((φcd.pow _).smul hcA) hb eq
  · intro i p' hz
    have eq := (hh i).van p'.1 (patch_subset_slab (sub hz)) (disjoint_left.mp disj hz)
    rw [dJ_congr (h' := 0) EventuallyEq.rfl eq, dJ_zero]
  · rw [lead, hA, smul_bil, ← grad_dot, ← grad_dot]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num))
      (pow_ne_zero _ tt.1)) (mul_ne_zero (by positivity) ne)

lemma Ready.tidal [Lin.Realize] (hs : s.Ready)
    (hv : v ∈ s.U) (hx : p.1 ∈ patch s.τ) (hd : 0 < depth p.1)
    (hv' : bil (s.g v p.1) p.2.1 p.2.1 < 0) (he : 0 < bil (s.g v p.1) p.2.2 p.2.2) :
    ∀ y, Attain (vertical s.E JPhase) (fun z => J n (s.g z.1) z.2) (v, p) y := by
  refine rank (upper _ ?_)
  intro k
  obtain ⟨ι, l, K, h, r, y, hn, modes, herr, -, eq, -, ne, lower⟩ :=
    hs.tidal_mode hv hx hd hv' he k (empty_subset _) finite_empty (by simp)
  exact ⟨y, Submodule.subset_span
    ((observable hv (patch_subset_slab hx)).attain hv modes eq herr), ne, lower⟩

end BoxLab

/-! ## Moving phases

Extend the mode-transfer argument to moving observations provided
small C¹ metric secants imply the phase motion is negligible.
-/

namespace Controls.Tracking.Observable

variable {E G B P Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω K : Set (V 4)} {C : Controls E} {T : C.Tracking Ω G B}
  {F : (V 4 → G) → P → Y} {dF : (V 4 → G) → Y}
  {Q : Type} [TopologicalSpace Q]
  {phase : C.Space × Q → P} {x : C.Space} {p : Q}

lemma moving_transfer (M : T.Observable x (phase (x, p)) F dF)
    (hx : x ∈ C.inner) (cp : ContinuousAt phase (x, p))
    (correct : ∀ {κ : Type} {m : Filter κ} {u v : κ → C.Space} {q : κ → Q} {b : κ → ℝ},
      Tendsto v m (𝓝 x) → Tendsto u m (𝓝 x) → Tendsto q m (𝓝 p) →
      TendsCOn 1 m (fun j => b j • (T.g (v j).val - T.g (u j).val)) 0 Ω →
      Tendsto (fun j => b j • (phase (v j, q j) - phase (u j, q j))) m (𝓝 0))
    {y : Y} {ι : Type} {l : Filter ι} {h : ι → V 4 → G} {r : ι → V 4 → B}
    (hh : ∀ i, T.Mode x.val K (h i) (r i))
    (hj : ∀ i, dF (h i) = y)
    (hr : TendsCOn ∞ l r 0 Ω)
    (hs : TendsCOn 1 l h 0 Ω)
    {w : ι → C.Space} (hw : ∀ i, (w i).val = T.dD (T.g x.val) (h i))
    {κ : Type} {m : Filter κ} {u : κ → C.Space} {q : κ → Q} {t : κ → ℝ}
    (hu : Tendsto u m (𝓝 x)) (hq : Tendsto q m (𝓝 p))
    (ht : Tendsto t m (𝓝 0)) (hn : ∀ᶠ j in m, t j ≠ 0) :
    let read v q := F (T.g v.val) (phase (v, q))
    Tendsto (fun z => (t z.2)⁻¹ •
      (read (u z.2 + t z.2 • w z.1) (q z.2) - read (u z.2) (q z.2)))
      (l.curry m) (𝓝 y) := by
  have π : Tendsto Prod.snd (l.curry m) m := tendsto_snd.mono_left curry_le_prod
  have pu := cp.tendsto.comp (hu.prodMk_nhds hq)
  have static := M.mode_transfer hx hu pu ht hn hh hj hr hw
  obtain ⟨hv, -, he⟩ := T.track_modes M.open_region hx hu ht hn hh hr hw
  have sec : TendsCOn 1 (l.curry m) (fun z => (t z.2)⁻¹ •
      (T.g (u z.2 + t z.2 • w z.1).val - T.g (u z.2).val)) 0 Ω := by
    intro z hz
    refine (((he z hz).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).add
      ((hs z hz).reindex (tendsto_fst.mono_left curry_le_prod))).congr ?_ ?_
    · filter_upwards [tendsto_fst.eventually (π.eventually hn)]
      rintro ⟨⟨i, j⟩, p⟩ (hne : t j ≠ 0)
      simp only [Pi.smul_apply, Pi.sub_apply,
        ← sub_sub, smul_sub, inv_smul_smul₀ hne, sub_add_cancel]
    exact Eventually.of_forall (fun _ => zero_add (0 : G))
  have slope := correct (b := fun z => (t z.2)⁻¹) hv (hu.comp π) (hq.comp π) sec
  have pv := cp.tendsto.comp (hv.prodMk_nhds (hq.comp π))
  have ha := ((M.reg (T.tends_g hx hv)).tendsto_smul_sub (c := fun z => (t z.2)⁻¹)
    (pu.comp π) pv slope).add static
  simpa only [Function.comp_apply, ← smul_add, map_zero, zero_add, sub_add_sub_cancel] using ha

end Controls.Tracking.Observable

lemma attain_of_curry
    {X Y : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {W : Submodule ℝ X} {f : X → Y} {x : X} {y : Y}
    {ι : Type} (l : Filter ι) [l.NeBot] (w : ι → X) (hw : ∀ i, w i ∈ W)
    (h : ∀ {κ : Type} {m : Filter κ} {u : κ → X} {t : κ → ℝ},
      Tendsto u m (𝓝 x) → Tendsto t m (𝓝 0) → (∀ᶠ j in m, t j ≠ 0) →
      Tendsto (fun z => (t z.2)⁻¹ • (f (u z.2 + t z.2 • w z.1) - f (u z.2)))
        (l.curry m) (𝓝 y)) : Attain W f x y := by
  have hu : Tendsto Prod.fst (𝓝 x ×ˢ 𝓝[≠] (0 : ℝ)) (𝓝 x) := tendsto_fst
  have slope := h hu (tendsto_snd.mono_right nhdsWithin_le_nhds)
    (tendsto_snd.eventually self_mem_nhdsWithin)
  intro U hU
  obtain ⟨i, hi⟩ := (eventually_curry_iff.mp (slope.eventually (eventually_mem_set.mpr hU))).exists
  exact ⟨w i, hw i, hi⟩

/-! ## Row attainment -/

def BoxLab.high (s : BoxLab R S) (b : ℝ) : Submodule ℝ s.E :=
  (raised b).comap (show s.E →ₗ[ℝ] _ from
    { toFun := Space.val, map_add' := Space.val_add, map_smul' := Space.val_smul })

namespace Tile.Ticket

variable {t : Tile R S} {k : t.Ticket} {s : ℝ} {a : Mat 4 4}
  [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] [Lin.Realize]

theorem attain (hit : k.Hit s 0) (ha : Tetrad S.g k.p a)
    {b : ℝ} (hb : b ∈ Icc (0 : ℝ) (1/8)) (hd : b < k.dep s 0) (m : ℕ) :
    ∀ y, Attain (t.s.high b) (k.row a s m) 0 y := by
  let q := k.atPhase a s 0
  let c := t.s.r ^ 2
  have hc : 0 < c := t.s.square_pos
  have hx : q.1 ∈ _ := Tile.slab hit.event_mem
  have cd := BoxLab.cdAt hit.small hx
  have det := Tile.det hit.small hit.event_mem
  have obs : t.s.trial.a.Observable 0 q (coordJet m c) (dRec m c (t.s.g 0) q) :=
    ⟨isOpen_slab isOpen_window, (fun h => JetAPI.smooth hc det (h _ hx)),
      fun h h' => JetAPI.slope hc det (h _ hx) (h' _ hx)⟩
  refine BoxLab.rank (JetAPI.span (q := q) hc cd (BoxLab.sliced hit.small hx) (hit.tetrad ha).1 ?_)
  have deep := t.ready.deep
  rw [← t.s.base] at deep
  filter_upwards [deep b hb.1 q.1 (t.chamber_sub hit.event_mem) hd]
    with p hp M j symm ker trace lo _
  obtain ⟨K, φ, conf, tube, grad, seam⟩ := hp
  obtain ⟨P, pack⟩ := t.ready.pack hit.small conf
  have hk : P.G.symbol q.1 (SmoothBranching.grad φ q.1) M = 0 := by
    rw [pack.1.symbol hx, symmMat_of_isSymm symm, grad, ker, trace, zero_div, zero_smul, sub_self]
  obtain ⟨ι, l, h, A, cdA, lead, hn, hh, hm, he, hs, herr⟩ :=
    pulse_symbol tube pack.1 M symm hk j lo (m + 3)
  have φcd := tube.phi_S.contDiffAt tube.open_I hx
  have modes i := BoxLab.mode pack conf (hh i) (hm i)
  refine ⟨φ, A, φcd, tube.phi_q, grad, cdA, lead, Submodule.subset_span ?_⟩
  let w i : t.s.E := ⟨_, t.s.trial.a.dD_allowed (inner_small hit.small) (modes i).test⟩
  refine attain_of_curry l w (fun i => ?_) ?_
  · change t.s.trial.a.dD (t.s.g 0) (h i) ∈ raised b
    rw [t.s.base]
    exact t.s.trial.support hb seam (modes i).test
  intro κ d u z hu hz hn
  refine obs.moving_transfer (p := ()) (phase := fun v => k.atPhase a s v.1)
    hit.small ((hit.continuous_phase a).tendsto.comp continuous_fst.continuousAt)
    (fun hv hu _ sec => hit.secant_phase hv hu sec a)
    modes ?_ herr hs (w := w) (fun _ => rfl) hu tendsto_const_nhds hz hn
  intro i
  obtain ⟨B, hb, eq⟩ := he i
  exact JetAPI.tail hc cd det φcd tube.phi_q ((φcd.pow _).smul cdA) hb eq

end Tile.Ticket

/-! ## Marker selection -/

/-- Finite-dimensional obstacles to avoid. -/
structure Obstacle where
  X : Type
  [group : NormedAddCommGroup X]
  [space : NormedSpace ℝ X]
  [finite : FiniteDimensional ℝ X]
  read : Readout X

attribute [instance] Obstacle.group Obstacle.space Obstacle.finite

def Obstacle.book (o : Obstacle) : Set (ℕ → ℝ) :=
  {w | ∃ x ∈ o.read.dom, ∀ n i, o.read.value n x i = w i.val}

def Catalogue (A : Set (ℕ → ℝ)) : Prop :=
  ∃ (J : Type) (_ : Countable J) (o : J → Obstacle), A ⊆ ⋃ j, (o j).book

lemma Catalogue.union {A B} (ha : Catalogue A) (hb : Catalogue B) :
    Catalogue (A ∪ B) := by
  obtain ⟨I, _, o, ha⟩ := ha
  obtain ⟨J, _, p, hb⟩ := hb
  refine ⟨I ⊕ J, inferInstance, Sum.elim o p, union_subset (ha.trans ?_) (hb.trans ?_)⟩
  · exact iUnion_subset (fun i x hx => mem_iUnion.mpr ⟨.inl i, hx⟩)
  · exact iUnion_subset (fun j x hx => mem_iUnion.mpr ⟨.inr j, hx⟩)

namespace Tile

variable (t : Tile R S)

def view (v : t.s.E) (p : JPhase) (n : ℕ) : ℝ :=
  J n (t.s.g v) p (Fin.last n)

def hot (v : t.s.E) (p : JPhase) : Prop :=
  0 < depth p.1 ∧ bil (t.s.g v p.1) p.2.1 p.2.1 < 0 ∧ 0 < bil (t.s.g v p.1) p.2.2 p.2.2

def gallery (v : t.s.E) : Set (ℕ → ℝ) :=
  {w | ∃ p, p.1 ∈ t.chamber ∧ t.view v p = w}

def tag (v : t.s.E) : Set (ℕ → ℝ) :=
  {w | ∃ p, p.1 ∈ t.chamber ∧ t.hot v p ∧ t.view v p = w}

lemma hot_open {z : t.s.E × JPhase}
    (hv : z.1 ∈ t.s.U) (hx : z.2.1 ∈ t.chamber) (hk : t.hot z.1 z.2) :
    ∀ᶠ y in 𝓝 z, t.hot y.1 y.2 := by
  have lim := (t.s.tends hv _ (slab hx)).tendsto.comp
    ((continuous_fst.tendsto z).prodMk (continuous_snd.fst.tendsto z))
  have v := continuous_snd.snd.fst.tendsto z
  have e := continuous_snd.snd.snd.tendsto z
  exact (((continuous_depth.comp continuous_snd.fst).tendsto z).eventually
    (eventually_gt_nhds hk.1)).and (((lim.bil v v).eventually (eventually_lt_nhds hk.2.1)).and
    ((lim.bil e e).eventually (eventually_gt_nhds hk.2.2)))

lemma view_stable {z : t.s.E × JPhase}
    (hv : z.1 ∈ t.s.U) (hx : z.2.1 ∈ t.chamber) (n) :
    StableAt (fun y => J n (t.s.g y.1) y.2) z :=
  (BoxLab.observable hv (slab hx)).stable (BoxLab.test_zero _) hv

lemma view_cont {z : t.s.E × JPhase}
    (hv : z.1 ∈ t.s.U) (hx : z.2.1 ∈ t.chamber) :
    ContinuousAt (fun y => t.view y.1 y.2) z :=
  tendsto_pi_nhds.mpr fun n => tendsto_pi_nhds.mp (t.view_stable hv hx n).continuousAt _

/-! ## Sampling a ride

The signature at finitely many post times is submersive too. Keep the
initial phase (position, velocity, measuring axis) arbitrary; work on the
open domain where the ride exists and the readings are "hot" as above.
At each time concentrate an order-two tidal pulse as before, with tube
missing all other sample events (possible because optical functions
strictly order points on timelike curves).
-/

section Sampling

structure Active (s : ℝ) (z : t.s.E × JPhase) : Prop where
  small : z.1 ∈ t.s.U
  lives : t.RunsTo s z
  hot : t.hot z.1 (t.step s z)

variable {t} {s u : ℝ} {z : t.s.E × JPhase}

lemma Active.mem (h : t.Active s z) : (t.step s z).1 ∈ t.chamber :=
  mapsTo_pos h.lives

variable [GeoAPI]

lemma Active.time (h : t.Active s z) (hu : t.RunsTo u z) :
    bil (t.s.g z.1 (t.step u z).1) (t.step u z).2.1 (t.step u z).2.1 < 0 := by
  have r := (t.pilot_regular h.small).two
  have eq := (Lives.normSq_flow hu r).trans (Lives.normSq_flow h.lives r).symm
  have he (s) : (t.s.localG z.1).normSq
      ((t.s.localG z.1).flow t.chamber (stateTangent z.2) s) =
      t.s.r ^ 2 * bil (t.s.g z.1 (t.step s z).1) (t.step s z).2.1 (t.step s z).2.1 :=
    smul_bil ..
  rw [he, he] at eq
  rw [mul_left_cancel₀ t.s.square_pos.ne' eq]
  exact h.hot.2.1

lemma Active.apart (h : t.Active s z) (k : t.Active u z) (ne : s ≠ u) :
    Apart t.s.τ (t.s.g z.1) (t.step s z).1 (t.step u z).1 := by
  intro f hf
  have lives : ∀ a ∈ Icc (min s u) (max s u), t.RunsTo a z :=
    fun _ ha => (life_ordConnected ..).uIcc_subset h.lives k.lives ha
  let g a := f (t.step a z).1
  have d (a) (ha : t.RunsTo a z) : HasDerivAt g
      (grad f (t.step a z).1 ⬝ᵥ (t.step a z).2.1) a := by
    have dx := hasVelAt_flat_iff.mp (Lives.hasVelAt_pos ha (t.pilot_regular h.small).two)
    rw [grad_dot]
    exact ((hf _ (slab (mapsTo_pos ha))).1.differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt a dx
  intro (e : g s = g u)
  have e' : g (min s u) = g (max s u) := by
    rw [min_def, max_def]; split <;> simp [e]
  obtain ⟨a, ha, zero⟩ := exists_deriv_eq_zero (min_lt_max.mpr ne)
    (fun a ha => (d a (lives a ha)).continuousAt.continuousWithinAt) e'
  have l := lives a (Ioo_subset_Icc_self ha)
  rw [(d a l).deriv] at zero
  have mem : (t.step a z).1 ∈ _ := slab (mapsTo_pos l)
  have hg := BoxLab.sliced h.small mem
  rw [← hg.bil_raise_right] at zero
  obtain ⟨_, null, nz⟩ := hf _ mem
  refine hg.bil_ne (h.time l) (by rw [hg.bil_raise, null]) ?_ zero
  rw [← Matrix.mulVec_zero (t.s.g z.1 (t.step a z).1)⁻¹]
  exact (mulVec_injective_iff_det_ne.mpr (by simp [hg.det_ne])).ne nz

variable [ConnectAPI] [ParallelAPI]

lemma Active.stable (h : t.Active s z) : StableAt (t.step s) z where
  continuousAt := by
    have hu := (tends_step h.small h.lives tendsto_id).1.comp
      (tendsto_id.prodMk tendsto_const_nhds)
    exact hu
  sec {ι l u v a} hu hv ht hn sec := by
    have hg := t.s.trial.a.track_small (BoxLab.test_zero _) h.small hu.fst_nhds hv.fst_nhds ht hn
      sec.fst_nhds
    exact secant_step (b := fun i => (a i)⁻¹) h.small h.lives hv hu sec.snd_nhds
      (fun _ hx => (hg _ hx).of_le (by decide))

lemma Active.eventually (h : t.Active s z) : ∀ᶠ w in 𝓝 z, t.Active s w := by
  have cp := continuous_fst.tendsto z
  have lives : ∀ᶠ w in 𝓝 z, t.RunsTo s w :=
    (tendsto_id.prodMk tendsto_const_nhds).eventually (tends_step h.small h.lives tendsto_id).2
  filter_upwards [cp.eventually (t.s.open_U.eventually_mem h.small), lives,
    (cp.prodMk_nhds h.stable.continuousAt).eventually (t.hot_open h.small h.mem h.hot)]
    with w using Active.mk

def sample (t : Tile R S) (s : ℝ) (z : t.s.E × JPhase) : ℝ :=
  t.view z.1 (t.step s z) 0

variable {n : ℕ} {σ : Fin n → ℝ}

lemma sample_stable (h : ∀ i, t.Active (σ i) z) :
    StableAt (fun w i => t.sample (σ i) w) z := by
  have a (i) := (t.view_stable (z := (z.1, t.step (σ i) z)) (h i).small (h i).mem 0).comp
    (p := z) (f := fun w => (w.1, t.step (σ i) w))
    (Moves.id.fst.prod (h i).stable)
  exact ⟨tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (a i).continuousAt _,
    fun hu hv ht hn sec => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp ((a i).sec hu hv ht hn sec) _⟩

variable [Lin.Realize]

lemma sample_attain (hσ : Function.Injective σ) (a : ∀ i, t.Active (σ i) z) :
    ∀ y, Attain (vertical t.s.E JPhase) (fun w i => t.sample (σ i) w) z y := by
  refine BoxLab.rank (BoxLab.upper _ ?_)
  intro k
  let B := (fun j => (t.step (σ j) z).1) '' {j | k ≠ j}
  obtain ⟨ι, l, K, h, r, y, hn, modes, hr, hs, eq, van, ne, -⟩ :=
    t.ready.tidal_mode (a k).small (t.chamber_sub (a k).mem) (a k).hot.1 (a k).hot.2.1
      (a k).hot.2.2 (Fin.last 0)
      (Z := B) (by rintro _ ⟨j, -, rfl⟩; exact t.chamber_sub (a j).mem)
      ((toFinite _).image _) (by
        rintro _ ⟨j, hj, rfl⟩
        exact (a k).apart (a j) (hσ.ne hj))
  let w i : t.s.E := ⟨_, t.s.trial.a.dD_allowed (inner_small (a k).small) (modes i).test⟩
  let y' j : V 1 := if k = j then y else 0
  refine ⟨fun j => y' j 0, Submodule.subset_span ?_, by simpa [y'] using ne,
    fun j hj => by simp [y', hj.ne']⟩
  simp only [mem_ofPred]
  refine attain_of_curry l (fun i => (w i, 0)) (fun _ => rfl) ?_
  intro κ m u b hu hb nz
  refine tendsto_pi_nhds.mpr fun j => ?_
  have hj (i) : dJ 0 (t.s.g z.1) (t.step (σ j) z) (h i) = y' j := by
    unfold y'
    split
    · subst j; exact eq i
    · next hj => exact van i _ ⟨j, hj, rfl⟩
  have obs := BoxLab.observable (n := 0) (p := t.step (σ j) z)
    (a j).small (slab (a j).mem)
  have slope := obs.moving_transfer (p := z.2) (phase := t.step (σ j))
    (a j).small (a j).stable.continuousAt
    (fun hv hu hq sec => secant_step (a j).small (a j).lives
      (hv.prodMk_nhds hq) (hu.prodMk_nhds hq)
      (by simp only [sub_self, smul_zero]; exact tendsto_const_nhds) sec)
    modes hj hr hs (w := w) (fun _ => rfl) hu.fst_nhds hu.snd_nhds hb nz
  simp only [show ∀ (x : t.s.E × JPhase) (s : ℝ) (w : t.s.E),
    x + s • (w, 0) = (x.1 + s • w, x.2) from fun x s w => Prod.ext rfl (by simp)]
  exact tendsto_pi_nhds.mp slope 0

def SparseSamples (t : Tile R S) (Z : Set ℝ) (v : ℝ → t.s.E) : Prop :=
  ∀ s u p q, s ≠ u →
    {τ ∈ Z | t.Active τ (v s, p) ∧ t.Active τ (v u, q) ∧
      t.sample τ (v s, p) = t.sample τ (v u, q)}.Finite

lemma sparse_generic (t : Tile R S) {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᶠ c in residual (t.s.E × t.s.E), t.SparseSamples Z (fun s => c.1 + s • c.2) := by
  have := hZ.to_subtype
  let D (σ : Fin 27 ↪ Z) := {z | ∀ i, t.Active (σ i).val z}
  have : Countable (Fin 27 ↪ Z) := DFunLike.coe_injective.countable
  have gen := eventually_countable_forall.mpr fun σ =>
    Candidate.generic_line (D := D σ)
      (isOpen_iff_mem_nhds.mpr (fun z hz =>
        eventually_all.mpr fun i => (hz i).eventually))
      (fun _ hz => sample_stable hz)
      (fun _ hz => sample_attain (Subtype.val_injective.comp σ.injective) hz)
      (by simp [JPhase, V, Module.finrank_prod])
  filter_upwards [gen] with c hc s u p q ne
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  let σ : Fin 27 ↪ Z := ⟨fun i => ⟨_, (e i).property.1⟩, fun i j h =>
    Fin.ext (e.injective (Subtype.ext (congrArg (fun z : Z => z.val) h)))⟩
  exact hc σ s u p q ne (fun i => (e i).property.2.1) (fun i => (e i).property.2.2.1)
    (funext (fun i => (e i).property.2.2.2))

end Sampling

/-! ## Selecting the beacons -/

/-- Marker based at c. -/
def beacon [Lin.Realize] (c : t.s.E) : Marker t.s.E JPhase :=
  let g (z : t.s.E × JPhase) := (z.1 + c, z.2)
  have mv (z w) : Moves g z w w := by
    have h := Moves.id (p := z) (a := w)
    have m := h.fst.add (Moves.const c)
    rw [add_zero] at m
    exact m.prod h.snd
  let D := {z | (g z).1 ∈ t.s.U ∧ z.2.1 ∈ t.chamber}
  have ho : IsOpen D := (t.s.open_U.preimage (continuous_fst.add continuous_const)).inter
    (t.chamber_open.preimage continuous_snd.fst)
  { dom := D
    open_dom := ho
    value := fun n z => J n (t.s.g (g z).1) z.2
    stable := fun n z h => (t.view_stable (z := g z) h.1 h.2 n).comp (mv z 0)
    primary := {z ∈ D | t.hot (g z).1 z.2}
    open_primary := isOpen_iff_mem_nhds.mpr fun z h =>
      inter_mem (ho.mem_nhds h.1) ((mv z 0).continuousAt.tendsto.eventually
        (t.hot_open h.1.1 h.1.2 h.2))
    sub := fun _ h => h.1
    attain := fun _ z h y =>
      (t.ready.tidal h.1.1 (t.chamber_sub h.1.2) h.2.1 h.2.2.1 h.2.2.2 y).comp
        (G := g) (t.view_stable h.1.1 h.1.2 _) (fun w hw => ⟨w, hw, mv z w⟩) }

/-- Select continuous affine Hilbert cubes of controls, centered near
prescribed controls. Tags (post tidal fingerprints) disjoint from all
fingerprints anywhere on any of the tiles at a distinct label, and also
from a given catalogue. -/
theorem beacons [Lin.Realize] {I : Type} [Countable I] (u : I → Tile R S)
    {A} (ha : Catalogue A)
    (c : ∀ i, (u i).s.E) (hc : ∀ i, c i ∈ (u i).s.U)
    {W : ∀ i, Set (u i).s.E} (hw : ∀ i, W i ∈ 𝓝 (c i))
    {D : ∀ i, Set ((u i).s.E × (u i).s.E)} (hd : ∀ i, D i ∈ residual _) :
    ∃ v : ∀ i, Cube → (u i).s.E, (∀ i, Continuous (v i)) ∧ (∀ i, CubeAffine (v i)) ∧
      (∀ i x, v i x ∈ (u i).s.U ∩ W i) ∧
      (∀ i, (v i 0 - c i, v i 1 - v i 0) ∈ D i) ∧
      (∀ i x, Disjoint ((u i).tag (v i x)) A) ∧
      ∀ i x j y, x ≠ y → Disjoint ((u i).tag (v i x)) ((u j).gallery (v j y)) := by
  obtain ⟨J, _, o, ho⟩ := ha
  have hood (i) : (· + c i) ⁻¹' ((u i).s.U ∩ W i) ∈ 𝓝 0 :=
    (continuousAt_id.add continuousAt_const).tendsto
      (by simpa using inter_mem ((u i).s.open_U.mem_nhds (hc i)) (hw i))
  obtain ⟨f, hf, aff, small, sep, avoid, extra⟩ :=
    select_cube (fun i => (u i).beacon (c i)) (fun j => (o j).read) hood D hd
  refine ⟨fun i x => f i x + c i, (fun i => (hf i).add continuous_const), ?_, small,
    fun i => by simpa using extra i, ?_, ?_⟩
  · intro i x y z r h
    dsimp only
    rw [aff i x y z r h, smul_add, smul_add, add_add_add_comm, ← add_smul, add_sub_cancel,
      one_smul]
  · intro i x
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, hk, rfl⟩ hm
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.mp (ho hm)
    obtain ⟨n, ne⟩ := avoid i x p ⟨⟨(small i x).1, hp⟩, hk⟩ j q hq
    exact ne (funext (fun k => (e n k).symm))
  intro i x j y h
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, hk, rfl⟩ ⟨q, hq, e⟩
  obtain ⟨n, ne⟩ := sep i x p ⟨⟨(small i x).1, hp⟩, hk⟩ j y q ⟨(small j y).1, hq⟩ h
  exact ne (funext (fun k => congrFun e.symm k.val))

/-- For two tiles, having selected the cube of markers on the first, the
condition on a control on the second (avoid the tags of that whole cube)
is Gδ. -/
theorem avoids_isGδ {v : Cube → t.s.E}
    (hv : Continuous v) (hu : ∀ x, v x ∈ t.s.U) (u : Tile R S) :
    IsGδ {w ∈ u.s.U | ∀ x, Disjoint (t.tag (v x)) (u.gallery w)} := by
  let D := {z : Cube × JPhase × JPhase |
    z.2.1.1 ∈ t.chamber ∧ t.hot (v z.1) z.2.1 ∧ z.2.2.1 ∈ u.chamber}
  have ho : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro ⟨x, p, q⟩ ⟨hp, hk, hq⟩
    have f : Continuous (fun z : Cube × JPhase × JPhase => (v z.1, z.2.1)) :=
      (hv.comp continuous_fst).prodMk continuous_snd.fst
    exact inter_mem ((continuous_snd.fst.fst.tendsto _) (t.chamber_open.mem_nhds hp))
      (inter_mem ((f.tendsto _).eventually (t.hot_open (hu x) hp hk))
       ((continuous_snd.snd.fst.tendsto _) (u.chamber_open.mem_nhds hq)))
  have := ho.locallyCompactSpace
  obtain ⟨K, hc, cover⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := D)).mpr inferInstance
  have sub i : K i ⊆ D := cover ▸ subset_iUnion K i
  let G i := {w ∈ u.s.U | ∀ z ∈ K i, t.view (v z.1) z.2.1 ≠ u.view w z.2.2}
  have e : {w ∈ u.s.U | ∀ x, Disjoint (t.tag (v x)) (u.gallery w)} = ⋂ i, G i := by
    ext w
    rw [mem_iInter]
    constructor
    · rintro ⟨hw, d⟩ i
      refine ⟨hw, fun z hz eq => ?_⟩
      obtain ⟨hp, hk, hq⟩ := sub i hz
      exact disjoint_left.mp (d z.1) ⟨_, hp, hk, eq⟩ ⟨_, hq, rfl⟩
    · intro h
      refine ⟨(h 0).1, fun x => disjoint_left.mpr ?_⟩
      rintro _ ⟨p, hp, hk, rfl⟩ ⟨q, hq, eq⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (cover.symm ▸ (show (x,p,q) ∈ D from ⟨hp,hk,hq⟩))
      exact (h i).2 _ hi eq.symm
  rw [e]
  refine IsGδ.iInter fun i => (isOpen_iff_mem_nhds.mpr fun w hw =>
    inter_mem (u.s.open_U.mem_nhds hw.1)
      ((hc i).eventually_forall_of_forall_eventually (fun z hz => ?_))).isGδ
  obtain ⟨hp, -, hq⟩ := sub i hz
  have f := (t.view_cont (z := (v z.1, z.2.1)) (hu _) hp).tendsto.comp
    (((hv.comp continuous_snd.fst).prodMk continuous_snd.snd.fst).tendsto (w, z))
  have g := (u.view_cont (z := (w, z.2.2)) hw.1 hq).tendsto.comp
    ((continuous_fst.prodMk continuous_snd.snd.snd).tendsto (w, z))
  exact (f.prodMk_nhds g) (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds (hw.2 z hz))

theorem catalogue_span {A : Set t.s.E} (ha : A.Countable) :
    Catalogue (⋃ v ∈ t.s.U ∩ (Submodule.span ℝ A : Set t.s.E), t.gallery v) := by
  let J := {T : Finset t.s.E // (T : Set t.s.E) ⊆ A}
  let L (j : J) : (j.val → ℝ) →L[ℝ] t.s.E :=
    ∑ i : j.val, (ContinuousLinearMap.proj i).smulRight i.val
  let o (j : J) : Obstacle := {
    X := (j.val → ℝ) × JPhase
    read := {
      dom := {z | L j z.1 ∈ t.s.U ∧ z.2.1 ∈ t.chamber}
      open_dom := (t.s.open_U.preimage ((L j).continuous.comp continuous_fst)).inter
        (t.chamber_open.preimage continuous_snd.fst)
      value := fun n z => Future.J n (t.s.g (L j z.1)) z.2
      stable := fun n z hz =>
        (t.view_stable (z := (L j z.1, z.2)) hz.1 hz.2 n).comp
          (f := fun w => (L j w.1, w.2)) (p := z)
          (((StableAt.clm (L j)).comp Moves.id.fst).prod Moves.id.snd)
    }
  }
  refine ⟨J, ?_, o, iUnion₂_subset (fun v hv => ?_)⟩
  · have h := (countable_ofPred_finite_subset ha).preimage Finset.coe_injective
    suffices Set.Countable {T : Finset t.s.E | (T : Set t.s.E) ⊆ A} from this.to_subtype
    apply h.mono
    exact fun T h => ⟨T.finite_toSet, h⟩
  obtain ⟨T, sub, sp⟩ := Submodule.mem_span_finite_of_mem_span hv.2
  let j : J := ⟨T, sub⟩
  obtain ⟨a, -, eq⟩ := Submodule.mem_span_finset.mp sp
  let c (i : T) := a i.val
  have e : L j c = v := by
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    exact (T.sum_attach _).trans eq
  rintro _ ⟨p, hp, rfl⟩
  rw [← e] at hv ⊢
  exact mem_iUnion.mpr ⟨j, (c,p), ⟨hv.1, hp⟩, fun _ _ => rfl⟩

end Tile

section

/-! ## Intrinsic fingerprints and separation -/

variable {M : Mfd 4} {g : Lor M} {U : Set M}

def album (g : Lor M) (U : Set M) : Set (ℕ → ℝ) :=
  {w | ∃ x ∈ U, ∃ a b, g.fingerprint x a b = w}

theorem catalogue [CurvatureAPI] (hg : g.Regular ∞ U) :
    Catalogue (album g U) := by
  obtain ⟨C, hc, cover⟩ := TopologicalSpace.isOpen_iUnion_countable _
    (fun x => (M.chart x).open_source)
  let o (x : C) : Obstacle :=
    let ψ := M.chart x.val
    { X := JPhase
      read := {
        dom := Prod.fst ⁻¹' (ψ '' (ψ.source ∩ U))
        open_dom := (ψ.isOpen_image_of_subset_source (ψ.open_source.inter hg.isOpen)
          inter_subset_left).preimage continuous_fst
        value := fun n => J n (M.inChart g.mat ψ)
        stable := by
          rintro n ⟨p, a, b⟩ ⟨y, ⟨hy, mem⟩, (rfl : _ = p)⟩
          have h := (hg.isMetricAt mem).chart hy
          have cd := J_smooth (n := n) (p := (ψ y, a, b)) h.contDiffAt h.det_ne
          exact ⟨cd.continuousAt, fun h₁ h₂ _ _ h₃ => by
            simpa only [map_zero] using
              (cd.tendsCAt.of_le (by decide)).tendsto_smul_sub h₁ h₂ h₃⟩
      } }
  refine ⟨C, hc.to_subtype, o, ?_⟩
  rintro _ ⟨x, mem, a, b, rfl⟩
  obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (cover.symm ▸ (mem_iUnion.mpr ⟨x, M.mem x⟩))
  let ψ := M.chart z
  let A := jac M (flat 4) ψ x
  refine mem_iUnion.mpr ⟨⟨z, hz⟩, (ψ x, A *ᵥ a, A *ᵥ b), ⟨x, ⟨hx, mem⟩, rfl⟩, fun n i => ?_⟩
  have hh : M.IsMetricAt ∞ g.mat (ψ.symm (ψ x)) := (ψ.left_inv hx).symm ▸ hg.isMetricAt mem
  have hd := Matrix.det_ne_zero_of_left_inverse ((M.isChart z).jac_right_inv hx)
  have reg : CdAt M M ∞ id x := (hg.reg.cdAt (hg.isOpen.mem_nhds mem)).of_le (by decide)
  have H := Mfd.J_pullback (n := n) hh (cdAt_chart_symm reg hx) hd (A *ᵥ a) (A *ᵥ b)
  simp only [A, ψ, Mfd.J_flat, (M.chart z).left_inv hx, Matrix.mulVec_mulVec,
    (M.isChart z).jac_left_inv hx, Matrix.one_mulVec] at H
  exact congrFun H i

variable [CurvatureAPI]

lemma Homothety.mem_album {N : Mfd 4} {h : Lor N} {D f c}
    (hf : Homothety M N g.mat h.mat U D f c) (hh : h.Regular ∞ D)
    {x} (hx : x ∈ U) (a b) : g.fingerprint x a b ∈ album h D := by
  have eq : M.pullback N f h.mat =ᶠ[𝓝 x] c ^ 2 • g.mat :=
    (hf.isOpen.eventually_mem hx).mono fun y hy => hf.pull y hy
  have h {n} := Mfd.J_natural (n := n) (hh.isMetricAt (hf.mapsTo hx))
    (hf.cd.cdAt (hf.isOpen.mem_nhds hx)) (hf.det _ hx) hf.pos.ne' eq
  exact ⟨_, hf.mapsTo hx, _, _, funext (fun _ => congrFun (h a b).symm _)⟩

namespace Tile

variable {t : Tile R S} {v : t.s.E}

lemma view_eq (hv : v ∈ t.s.U) {x} (hx : x ∈ t.chamber) (a b) :
    t.view v (x, a, t.s.r • b) = (t.s.localG v).fingerprint x a b := by
  have reg := t.pilot_regular hv
  have hid : CdAt (flat 4) (flat 4) ∞ id x :=
    (reg.reg.cdAt (reg.isOpen.mem_nhds hx)).of_le (by decide)
  funext n
  have nr := t.s.zoom.pos.ne'
  have e := Mfd.J_natural (n := n) (g := t.s.g v) (reg.isMetricAt hx) hid
    (by rw [jac_id, Matrix.det_one]; exact one_ne_zero) nr
    (by rw [Mfd.pullback_id]; exact EventuallyEq.rfl) a (t.s.r • b)
  rw [jac_id, Matrix.one_mulVec, Matrix.one_mulVec, inv_smul_smul₀ nr, Mfd.J_flat] at e
  exact congrFun e _

omit [CurvatureAPI] in
lemma hot_of {x a b} (hd : 0 < depth x)
    (ha : bil ((t.s.localG v).mat x) a a < 0)
    (hb : 0 < bil ((t.s.localG v).mat x) b b) :
    t.hot v (x, a, t.s.r • b) := by
  have e : (t.s.localG v).mat x = t.s.r ^ 2 • t.s.g v x := rfl
  rw [e, smul_bil] at ha hb
  refine ⟨hd, lt_of_not_ge (fun he => ha.not_ge (mul_nonneg t.s.square_pos.le he)), ?_⟩
  dsimp only
  rw [bil_smul_left, bil_smul_right, ← mul_assoc, ← sq]
  exact hb

def Ticket.start (k : t.Ticket) (a : V 4) : JPhase :=
  (k.port.base, k.port.vec, t.s.r • (k.stamp *ᵥ a))

lemma Pass.tide_sample [GeoAPI] [ConnectAPI] [ParallelAPI] {g : Lor S.N} {D}
    (h : t.Pass v g D) {k : t.Ticket} {s a}
    (hit : k.Hit s v) (ha : Rest S.g k.p a) :
    t.Active s (v, k.start a) ∧
    tide ⟨_, g, D⟩ k.p a (k.T + s) = t.sample s (v, k.start a) := by
  rw [← wave_zero, h.wave_eq hit.lives]
  have e : t.step s (v, k.start a) =
      ((t.s.localG v).pos t.chamber k.port s, ((t.s.localG v).flow t.chamber k.port s).vec,
       t.s.r • ((t.s.localG v).haul t.chamber k.port s *ᵥ (k.stamp *ᵥ a))) := by
    rw [← Matrix.mulVec_smul]; rfl
  refine ⟨⟨hit.small, hit.lives, ?_⟩, ?_⟩
  · have r := t.pilot_regular hit.small
    rw [e]
    exact hot_of hit.pos
      (((hit.lives.normSq_flow r.two).trans (k.port_unit hit.small).2).trans_lt (by norm_num))
      (zero_lt_one.trans_eq
        ((hit.lives.rest_haul r _).mpr (k.rest hit.small ha)).2.symm)
  · rw [sample, e, view_eq hit.small (mapsTo_pos hit.lives)]; rfl

lemma Pass.views {g : Lor S.N} {D} (h : t.Pass v g D) {x}
    (hx : x ∈ t.O) (a b) :
    g.fingerprint x a b ∈ t.gallery v ∧
    (x ∉ closure S.M → bil (g.mat x) a a < 0 → 0 < bil (g.mat x) b b →
      g.fingerprint x a b ∈ t.tag v) := by
  have iso := h.iso.toLocalIso
  rw [← iso.map_fingerprint (t.pilot_regular h.small) hx,
    ← view_eq h.small (iso.mapsTo hx)]
  refine ⟨⟨_, iso.mapsTo hx, rfl⟩, fun post ha hb => ⟨_, iso.mapsTo hx, ?_, rfl⟩⟩
  rw [← iso.bil hx] at ha hb
  exact hot_of (not_le.mp ((t.s.closure_side (t.sub hx)).not.mp post)) ha hb

end Tile

omit [CurvatureAPI] in
lemma kretsch_congr {h : Lor M} {x} (eq : g.mat =ᶠ[𝓝 x] h.mat) :
    g.kretsch x = h.kretsch x := by
  unfold Lor.kretsch
  rw [M.riemann_congr eq, eq.eq_of_nhds]

lemma Scene.Basic.catalogue (hs : S.Basic) : Catalogue (album S.g S.M) :=
  Future.catalogue (hs.einstein.toRegular.mono hs.isOpen hs.subset)

namespace Quilt

variable {ι α : Type} (q : Quilt R S ι)

omit [CurvatureAPI] in
lemma pre_mat (v : q.Settings) {x} (hx : x ∈ S.M) :
    (q.g v).mat =ᶠ[𝓝 x] S.g.mat :=
  (q.scene.isOpen.eventually_mem hx).mono fun _ hy => congrArg Cone.g (q.pre v hy)

/-- The tile i is a distinguishing beacon: tags of any one member avoid
the album of any other. -/
def Lit (a : α → q.Settings) (i : ι) : Prop :=
  Pairwise fun z w => Disjoint ((q.t i).tag (a z i)) (album (q.g (a w)) q.D)

lemma lit {a : α → q.Settings} {i : ι}
    (pre : ∀ z, Disjoint ((q.t i).tag (a z i)) (album S.g S.M))
    (pair : ∀ z w, z ≠ w → ∀ j, Disjoint ((q.t i).tag (a z i)) ((q.t j).gallery (a w j))) :
    q.Lit a i := by
  intro z w hzw
  rw [disjoint_left]
  rintro _ ht ⟨x, hx, b, c, rfl⟩
  rcases q.cases hx with hx|⟨j, hj⟩
  · refine disjoint_left.mp (pre z) ht ⟨x, hx, b, c, ?_⟩
    funext n
    unfold fingerprint
    rw [Mfd.J_congr (q.pre_mat _ hx)]
  · exact disjoint_left.mp (pair z w hzw j) ht ((q.pass _ _).views hj b c).1

variable {q} {a : α → q.Settings} {i : ι} {x : S.N}

theorem Lit.no_germ (h : q.Lit a i) (hx : x ∈ (q.t i).O) (post : x ∉ closure S.M)
    {z w : α} {A f c} (mem : x ∈ A)
    (hf : Homothety S.N S.N (q.g (a z)).mat (q.g (a w)).mat A q.D f c) : z = w := by
  by_contra ne
  have good := (q.einstein (a z)).good x (q.tile_sub _ hx)
  obtain ⟨u, hu⟩ := good.exists_time_unit
  obtain ⟨b, hb⟩ := Lor.exists_rest (p := ⟨x,u⟩) good hu
  refine disjoint_left.mp (h ne) (((q.pass _ _).views hx u b).2 post ?_ ?_)
    (hf.mem_album (q.einstein _).toRegular mem _ _)
  · exact hu.2.trans_lt (by norm_num)
  · exact zero_lt_one.trans_eq hb.2.symm

theorem Lit.separated (h : q.Lit a i) (hs : S.Good) (hf : (q.family a).Good)
    (hx : x ∈ (q.t i).O) (hh : x ∈ S.H) :
    Separated S.Λ (q.family a).region where
  einstein := hf.einstein
  connected _ := hf.connected
  strong := hf.strong
  witness z := by
    obtain ⟨p, hp, ne⟩ := hs.witness
    exact ⟨p, q.inc hp, (kretsch_congr (q.pre_mat (a z) hp)).trans_ne ne⟩
  local_sep _ := by
    obtain ⟨p, hp, post⟩ := ((q.t i).post hx hh).exists
    exact ⟨p, q.tile_sub _ hp, fun _ _ _ _ _ mem f _ => h.no_germ hp post mem f⟩
end Quilt

/-! ## Simultaneous markers and detection -/

variable [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI]

lemma Quilt.Lit.detects {ι : Type} {q : Quilt R S ι} {a : Cube → q.Settings}
    {i} (h : q.Lit a i) (hf : (q.family a).Good)
    (hc : Continuous fun z => (a z i).val)
    (ha : CubeAffine fun z => (a z i).val)
    {Z : Set ℝ} (sparse : (q.t i).SparseSamples Z
      (fun s => (a 0 i).val + s • ((a 1 i).val - (a 0 i).val)))
    (k : (q.t i).Ticket) : ∃ δ, Detects (q.family a) k.p k.T δ ∧
      Sampled Z (q.family a) k.p k.T δ := by
  obtain ⟨δ, hd, stay⟩ := k.stay_compact (isCompact_range hc) (by
    rintro _ ⟨z, rfl⟩
    exact (a z i).property)
  have stay z := stay _ (mem_range_self z)
  have win := q.window hf hd stay
  let gx z := q.g (a z)
  have lives z {t} (ht : t ∈ Ioo k.T (k.T + δ)) : (gx z).Lives q.D k.p t :=
    (win.crossing z).lives ⟨(k.cross.pos.trans ht.1).le, ht.2.le⟩
  have reg z : (gx z).Regular ∞ q.D := hf.regular z
  have sep {z w} (ne : z ≠ w) {u} (hu : Rest S.g k.p u) (v)
      {t} (ht : t ∈ Ioo k.T (k.T + δ)) :
      (gx z).wave q.D k.p u t ≠ (gx w).wave q.D k.p v t := by
    have pass := q.pass (a z) i
    have mem := pass.pos_mem (stay z) (Ioo_subset_Icc_self ht)
    have rest : Rest (gx z) k.p u := by
      rw [Rest, (q.pre_mat _ k.cross.base_mem).eq_of_nhds]
      exact hu
    have unit := (win.crossing z).unit t (lives z ht)
    have now := ((lives z ht).rest_haul (reg z) u).mpr rest
    have tag : (gx z).wave q.D k.p u t ∈ (q.t i).tag (a z i) :=
      (pass.views mem _ _).2 (pass.post (stay z) (Ioo_subset_Ioc_self ht))
        (unit.2.trans_lt (by norm_num)) (zero_lt_one.trans_eq now.2.symm)
    exact fun e => disjoint_left.mp (h ne) (e ▸ tag) ⟨_, (lives w ht).pos_mem, _, _, rfl⟩
  have sampled : Sampled Z (q.family a) k.p k.T δ := by
    intro s u ne v w hv hw
    have rare := sparse s u (k.start v) (k.start w) (Subtype.val_injective.ne ne)
    have eq (s : unitInterval) :
        (a 0 i).val + (s : ℝ) • ((a 1 i).val - (a 0 i).val) = (a (fun _ => s) i).val := by
      refine Eq.trans ?_ (ha 1 0 (fun _ => s) s (by simp)).symm
      module
    simp only [eq] at rare
    refine rare.subset ?_
    rintro τ ⟨⟨hz, hτ⟩, e⟩
    have hit z := (stay z).hit (a z i).property (Ioo_subset_Ioc_self hτ)
    obtain ⟨hs, es⟩ := (q.pass _ i).tide_sample (hit (fun _ => s)) hv
    obtain ⟨hu, eu⟩ := (q.pass _ i).tide_sample (hit (fun _ => u)) hw
    exact ⟨hz, hs, hu, es.symm.trans (e.trans eu)⟩
  refine ⟨δ, ?_, sampled⟩
  refine ⟨win, fun z w ne u v hu _ t ht =>
    tide_diff (reg z) (reg w) (lives z ht) (lives w ht) (sep ne hu v ht), ?_⟩
  intro u hu t ht
  change IsEmbedding fun z n => iteratedDeriv n (tide ⟨S.N, gx z, q.D⟩ k.p u) t
  rw [funext (fun z => (lives z ht).wave_eq (reg z) u)]
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · obtain ⟨s, rfl⟩ := exists_add_of_le ht.1.le
    have hs : s ∈ Ioc 0 δ := ⟨(lt_add_iff_pos_right _).mp ht.1, le_of_add_le_add_left ht.2.le⟩
    have hit z := (stay z).hit (a z i).property hs
    rw [funext (fun z => (q.pass (a z) i).wave_eq (hit z).lives u)]
    exact continuous_iff_continuousAt.mpr fun z =>
      ((hit z).continuous_wave _).comp (f := fun z => (a z i).val) hc.continuousAt
  · exact fun _ _ e => not_ne_iff.mp fun ne => sep ne hu u ht e

open Cardinal MeasureTheory

omit [CurvatureAPI] [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] in
lemma cube_card : 𝔠 ≤ #Cube :=
  (mk_Icc_real zero_lt_one).ge.trans
    (mk_le_of_injective (f := fun x _ => x) (fun _ _ e => congrFun e 0))

theorem Equipped.simultaneous [Lin.Realize] [PathTheory] [LimitAPI]
    [ComparisonAPI] [CountAPI] [MaximalAPI]
    {L : Type} [TopologicalSpace L] [MeasurableSpace L] [OpensMeasurableSpace L]
    {μ : Measure L} [NeZero μ] [SFinite μ] {A} {p : L → Tangent S.N}
    (he : Equipped S R) (hs : S.Good) (ha : Full μ A) (hc : ContinuousOn p A)
    (hp : ∀ l ∈ A, ∃ T, S.Cross (p l) T) :
    Simultaneous S R μ A p := by
  intro Z hZ
  choose! T cross using hp
  obtain ⟨q, traps, face, U, sub, full, maps⟩ := he.many hs ha
    (Scene.Cross.continuous_exit he hs.toBasic hc cross) (fun l hl => (cross l hl).atH)
  obtain ⟨v, cont, aff, small, sparse, pre, pair⟩ :=
    Tile.beacons q.t q.scene.catalogue (fun _ => 0) (fun _ => BoxLab.zero_mem _) (fun _ => univ_mem)
      (D := fun i => {z | (q.t i).SparseSamples Z (fun s => z.1 + s • z.2)})
      (fun i => Tile.sparse_generic _ hZ)
  let a (z) : q.Settings := fun i => ⟨v i z, (small i z).1⟩
  have lit i : q.Lit a i := q.lit (pre i) (fun z w ne j => pair _ z j w ne)
  have good := q.good hs traps face a
  refine ⟨q.family a, good, ?_, ?_, ?_, U, sub, full, ?_⟩
  · obtain ⟨x, hx⟩ := face
    obtain ⟨i, hi⟩ := q.face_tile hx
    exact ((lit i).separated hs good hi (q.face_sub hx)).distinction_unit cube_card
  · exact ⟨_, rfl, q.pairwise, fun i => ⟨q.used a i (cont i), aff i⟩⟩
  · rintro z w B f c - ⟨x, mem, hx⟩ hom
    obtain ⟨i, hi⟩ := q.face_tile hx
    obtain ⟨y, ⟨hy, post⟩, inB⟩ := (((q.t i).post hi (q.face_sub hx)).and_eventually
      (hom.isOpen.eventually_mem mem)).exists
    exact (lit i).no_germ hy post inB hom
  · intro l hl
    obtain ⟨i, hi⟩ := q.face_tile (maps hl)
    have sp := sparse i
    simp only [mem_ofPred, sub_zero] at sp
    exact ⟨_, (lit i).detects good (cont i) (aff i) sp ⟨p l, T l, cross l (sub hl), hi⟩⟩

end

/-! ## Auxiliary interior marker patch -/

namespace Tile

variable {t : Tile R S}

lemma kretsch_cont {v} (hv : v ∈ t.s.U) {x} (hx : x ∈ t.chamber) :
    ContinuousAt (fun w => (t.s.localG w).kretsch x) v := by
  have det := ((t.pilot_regular hv).good _ hx).det_ne
  have h := Tile.tends hv x hx
  simp only [kretsch, Mfd.riemann_flat]
  exact Curvature.tends_k det (h.tendsto_apply tendsto_const_nhds)
    ((h.riemann (k := 0) (by decide) det).tendsto_apply tendsto_const_nhds)

lemma Ticket.kretsch [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] [Lin.Realize]
    (k : t.Ticket) {P : t.s.E → Prop} (hp : ∀ᶠ v in 𝓝 0, P v) :
    ∃ c ∈ t.s.U, ∃ x ∈ t.chamber, ∃ ε > 0, 0 < depth x ∧
      ∀ᶠ v in 𝓝 c, P v ∧ ε < |(t.s.localG v).kretsch x - 8 * S.Λ ^ 2 / 3| := by
  obtain ⟨a, ha⟩ := exists_tetrad (t.scene.einstein.good _ (t.scene.subset k.cross.base_mem))
    k.cross.unit
  obtain ⟨δ, hd, ev⟩ := k.stay t.s.zero_mem
  let U := {v | k.Hit δ v ∧ ∀ᶠ w in 𝓝 v, P w}
  have hu : U ∈ 𝓝 0 := (ev.mono fun v h => h.2.hit h.1 ⟨hd, le_rfl⟩).and hp.eventually_nhds
  have hz := (mem_of_mem_nhds hu).1
  have mem := image_mem_of_attain hu
    (fun _ h => (h.1.continuous_row a 0).continuousWithinAt)
    (Ticket.attain hz ha (by exact ⟨le_rfl, by norm_num⟩) hz.pos 0)
  obtain ⟨f, -, dense, eq⟩ := JetAPI.kretsch
  obtain ⟨_, ne, c, ⟨hc, pc⟩, rfl⟩ := dense.inter_nhds_nonempty mem
  have high := abs_pos.mpr ((eq (t.pilot_einstein hc.small) hc.event_mem
    (hc.tetrad ha).1).trans_ne ne)
  obtain ⟨ε, hε, lt⟩ := exists_between high
  exact ⟨_, hc.small, _, hc.event_mem, ε, hε, hc.pos, pc.and
    ((((kretsch_cont hc.small hc.event_mem).sub continuousAt_const).abs).tendsto.eventually
      (eventually_gt_nhds lt))⟩

end Tile

open Cardinal

lemma Equipped.markerPatch [CurvatureAPI] [KAPI] [PathTheory]
    [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] [Lin.Realize]
    (he : Equipped S R) (hs : S.Basic) {x U τ} (hx : x ∈ S.H)
    (ht : S.g.TemporalAt τ x) (hu : U ∈ 𝓝 x) :
    ∃ w : MarkerPatch S.Λ S.g S.M τ, x ∈ w.O ∧ w.O ⊆ U := by
  obtain ⟨q, hit, sub, conn, ev⟩ := he.single hx hu ht
  let t := q.t ()
  obtain ⟨u, good⟩ := (hs.einstein.good _ (hs.horizon hx)).exists_time_unit
  obtain ⟨p, T, cross, arrive⟩ := he.through hs ⟨x,u⟩ hx good
  let k : t.Ticket := ⟨p, T, cross, by rw [pos, arrive]; exact hit⟩
  obtain ⟨c, hc, y, hy, ε, hε, post, near⟩ := k.kretsch ev
  let z := t.s.e.symm y
  have hz : z ∈ t.O := t.back hy
  have out : z ∉ closure S.M := by
    rw [t.s.closure_side (t.sub hz), t.level_back hy]
    exact post.not_ge
  obtain ⟨v, -, -, small, -, pre, pair⟩ := Tile.beacons q.t hs.catalogue
    (W := fun _ => {b | (t.s.metric b).TemporalOn τ t.O ∧
      ε < |(t.s.localG b).kretsch y - 8 * S.Λ ^ 2 / 3|})
    (fun _ => c) (fun _ => hc) (fun _ => near) (D := fun _ => univ) (fun _ => univ_mem)
  let a (b) : q.Settings := fun i => ⟨v i b, (small i b).1⟩
  have lit : q.Lit a () := q.lit (pre ()) (fun z w ne i => pair _ z i w ne)
  obtain ⟨e⟩ := mk_real.le.trans cube_card
  have D : S.M ∪ t.O = q.D := congrArg (S.M ∪ ·) (iUnion_const (ι := Unit) t.O).symm
  refine ⟨{
    O := t.O
    h := fun i => q.g (a (e i))
    p := z
    ε := ε
    isOpen := t.isOpen
    connected := conn
    meet := by
      obtain ⟨_, -, -, sub', y', h', m⟩ := t.attach x hit
      exact ⟨y', m, sub' h'⟩
    einstein := fun i => D.symm ▸ q.einstein _
    agree := fun i => q.pre _
    temporal := fun i => temporal_congr (q.tile _ ()).symm (small () (e i)).2.1
    past := fun i => D.symm ▸ q.past _
    mem := ⟨hz, out⟩
    pos := hε
    high := ?_
    sep := ?_ }, hit, sub⟩
  · intro i
    rw [← KAPI.kretsch_iso (((q.pass _ ()).iso.of_le (by decide)).toLocalIso)
      (t.pilot_regular (small () (e i)).1).two hz, t.right hy]
    exact (small () (e i)).2.2
  · intro i j A f d _ mem hom
    exact e.injective (lit.no_germ hz out mem (D ▸ hom))

lemma Homothety.preserves_k [CurvatureAPI] {M N : Mfd 4} {g : Lor M} {h : Lor N}
    {A D f c} (hf : Homothety M N g.mat h.mat A D f c) (hc : c ^ 2 = 1)
    (hh : h.Regular ∞ D) {x} (hx : x ∈ A) :
    h.kretsch (f x) = g.kretsch x := by
  have eq : M.pullback N f h.mat =ᶠ[𝓝 x] g.mat := (hf.isOpen.eventually_mem hx).mono fun y hy =>
    (hf.pull y hy).trans (by rw [hc, one_smul])
  have det := hf.det _ hx
  have cd := hf.cd.cdAt (hf.isOpen.mem_nhds hx)
  rw [kretsch, kretsch, ← eq.eq_of_nhds, ← M.riemann_congr eq,
    (hh.two.isMetricAt (hf.mapsTo hx)).riemann_pullback (cd.of_le (by decide)) det]
  exact (Curvature.k_pull _ _ det _).symm

lemma panels_open {M : Mfd 4} {g : Lor M} {D H P : Set M}
    (h : g.Panels D H) (ho : IsOpen P) : g.Panels D (P ∩ H) := by
  rintro x ⟨hx, hh⟩
  obtain ⟨f, U, hu, mem, cd, hp⟩ := h x hh
  refine ⟨f, P ∩ U, ho.inter hu, ⟨hx, mem⟩, cd.mono inter_subset_right, ?_⟩
  rintro y ⟨hy, hu⟩
  rw [mem_inter_iff, and_iff_right hy]
  exact hp y hu

public theorem makeMarkerPatchAPI [CurvatureAPI] [KAPI] [PathTheory]
    [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] [Lin.Realize]
    [TrialAPI] [TubeAPI] [TubePlusAPI] [Ein.Evolution] : MarkerPatchAPI where
  get {N Λ g M P H _ _ _} ho sub ein panels mem hx ht hu := by
    obtain ⟨R, hr⟩ := TrialAPI.get
    let S : Scene := ⟨N, M, P, P ∩ H, g, Λ⟩
    have hs : S.Basic :=
      ⟨ho, sub, inter_subset_left, panels_open panels ein.isOpen, ein⟩
    exact (equipped hr hs).markerPatch hs ⟨mem, hx⟩ ht hu
  separated {N Λ g M _} w {α D h e} hn inj conn ein strong sub eq low := by
    have mem : w.p ∈ M ∪ w.O := Or.inr w.mem.1
    have ho : IsOpen (M ∪ w.O) := (w.einstein 0).isOpen
    have high (i) : w.ε < |(h i).kretsch w.p - 8 * Λ ^ 2 / 3| := by
      rw [kretsch_congr ((ho.eventually_mem mem).mono fun _ hx => eq i hx)]
      exact w.high _
    refine ⟨ein, conn, strong, fun i => ⟨w.p, sub i mem, sub_ne_zero.mp
      (abs_pos.mp (w.pos.trans (high i)))⟩, fun i => ⟨w.p, sub i mem, ?_⟩⟩
    intro j A f c _ hp hom scale
    change Homothety N N (h i).mat (h j).mat A (D j) f c at hom
    have hc : c ^ 2 = 1 := mul_right_cancel₀ hn (scale.trans (one_mul _).symm)
    have hfp : f w.p ∈ M ∪ w.O := by
      by_contra hcontra
      have bound := low j _ ⟨hom.mapsTo hp, hcontra⟩
      rw [hom.preserves_k hc (ein j).toRegular hp] at bound
      exact (high i).not_ge bound
    refine inj (w.sep _ _ ((M ∪ w.O) ∩ (A ∩ f ⁻¹' (M ∪ w.O))) f c
      inter_subset_left ⟨mem, hp, hfp⟩ ?_)
    refine ⟨ho.inter (hom.cd.continuousOn.isOpen_inter_preimage hom.isOpen ho),
      hom.cd.mono (fun _ hx => hx.2.1), fun _ hx => hx.2.2,
      fun _ hx => hom.det _ hx.2.1, hom.pos, fun x hx => ?_⟩
    rw [← eq j hx.2.2, ← eq i hx.1]
    exact hom.pull x hx.2.1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.makeMarkerPatchAPI

/-! ## Principal conclusion as a corollary of the simultaneous one -/

open MeasureTheory

variable (sf : SmoothFutures R)
include sf

public lemma Retains.readback {F : Family S Cube} {p : Tangent S.N} {T δ z X f}
    (h : Retains F p T δ z X f) (hr : X.Regular ∞)
    (hp : S.Cross p T) (hd : 0 < δ)
    {e} (he : Axis X (tangentMap S.N X.M f p) e) :
    ∃ v, Rest S.g p v ∧ EqOn (reading X (tangentMap S.N X.M f p) e)
      (tide (F.region z) p v) (Ioo T (T + δ)) := by
  have lives := h.crossing.lives
  have base := hp.base_mem
  have zero := he.2 0 (lives ⟨le_rfl, (add_pos hp.pos hd).le⟩)
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (h.isoEmb.det _ base))) (e 0)
  rw [flow_zero, ← hv] at zero
  refine ⟨v, (h.isoEmb.rest_map base v).mp zero, fun t ht => ?_⟩
  have mem : t ∈ Icc 0 (T + δ) := ⟨(hp.pos.trans ht.1).le, ht.2.le⟩
  have eq := (sf.carriage hr (p := tangentMap S.N X.M f p)
    (h.isoEmb.mapsTo base)).unique he.1 t (lives mem)
  rw [← h.tide_eq v t mem, hv]
  unfold reading
  rw [eq]
  rfl

public lemma Detects.observation {F : Family S Cube} {p : Tangent S.N} {T δ}
    (h : Detects F p T δ) (z : (ℕ → Bool) ↪ Cube)
    {X : (ℕ → Bool) → Region} {f : ∀ i, S.N → (X i).M}
    (hr : ∀ i, (X i).Regular ∞)
    (emb : ∀ i, (F.region (z i)).IsoEmb (X i) ∞ (f i)) :
    Observation S.g S.M p X f := by
  have ride i := h.persists _ _ _ (hr i) (emb i)
  unfold Observation
  rw [h.end_time]
  refine ⟨h.cross.pos, h.life, h.exits, δ, h.pos, fun i => (ride i).crossing, ?_⟩
  intro i j ne e e' he he' t ht
  obtain ⟨v, hv, eq⟩ := (ride i).readback sf (hr i) h.cross h.pos he
  obtain ⟨w, hw, eq'⟩ := (ride j).readback sf (hr j) h.cross h.pos he'
  filter_upwards [h.finite _ _ (z.injective.ne ne) v w hv hw t ht,
    (isOpen_Ioo.eventually_mem ht).filter_mono nhdsWithin_le_nhds]
    with s hne hs
  rw [eq hs, eq' hs]
  exact hne

lemma principal (hs : S.Good) (hz : S.Λ = 0)
    {p : Initial → Tangent S.N} (hc : Continuous p)
    {A : Set Initial} (ha : Typical A)
    (hp : ∀ l ∈ A, ∃ T, S.Cross (p l) T) :
    FutureConclusion S.g S.M p := by
  obtain ⟨F, -, dist, -, -, U, -, full, h⟩ :=
    sf.simultaneous hs (μ := volume) ⟨ha.isOpen, ha.full⟩ hc.continuousOn hp ∅ countable_empty
  rw [hz] at dist
  obtain ⟨e, Y, -, max, pair, sparse⟩ := dist.exists_maximal
  obtain ⟨c⟩ := (small_card (ℕ → Bool)).trans mk_real.ge
  let d : (ℕ → Bool) ↪ Unit × ℝ :=
    ⟨fun i => ((), c i), fun _ _ he => c.injective (congrArg Prod.snd he)⟩
  choose f emb ein conn maximal using fun i => max (d i)
  have reg i := (ein i).toRegular
  refine ⟨fun i => Y (d i), f, ?_, fun _ _ ne => pair (d.injective.ne ne),
    fun N g V => (sparse N g V).preimage d.injective, U, ⟨full.1, full.2⟩, ?_⟩
  · intro i
    obtain ⟨l, hl⟩ := full.2.exists
    obtain ⟨_, _, ride, _⟩ := h l hl
    have r := ride.persists _ _ _ (reg i) (emb i)
    exact ⟨⟨(ein i).ricciFlat, conn i⟩,
      fun Z hZ => maximal i Z hZ.einstein hZ.connected, r.isoEmb, r.proper⟩
  intro l hl
  obtain ⟨_, _, ride, _⟩ := h l hl
  exact ride.observation sf (d.trans e) reg emb

omit sf

public theorem makeFutureTheorem [ObserverAPI] [SmoothAPI] [TrialAPI] :
    FutureTheorem where
  futures {N g M σ P H} dev ext panels witness := by
    let S : Scene := ⟨N, M, P, H, g, 0⟩
    have horizon : H ⊆ P := by rw [← ext.frontier_eq]; exact inter_subset_left
    have hs : S.Good :=
      ⟨⟨dev.isOpen, ext.subset, horizon, panels, ext.vacuum.einstein⟩,
        dev.connected, ext.strong, by simpa only [S, ne_eq, zero_pow (by decide : 2 ≠ 0),
          mul_zero, zero_div] using witness⟩
    have sl : g.InitialSlice σ := ⟨fun x => dev.cd.of_le (by decide) x trivial, dev.spacelike⟩
    have reg := dev.toRegular.two
    have sub := dev.cauchy.subset
    obtain ⟨_, hr⟩ := TrialAPI.get
    refine principal (SmoothAPI.result hr) hs rfl
      (ObserverAPI.isEmbedding_launch sl reg sub dev.embedding).continuous
      ext.observers.typical ?_
    rintro l ⟨T, h⟩
    exact ⟨T, ObserverAPI.launch_unit sl reg sub l, h.pos, h.lives, h.before, h.atH⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.makeFutureTheorem

/-! ## Records

First apply triangular fusion within a single tile. Then do it beside a
marker tile (to get separation). Finally fill in auxiliary times.
-/

open Metric

variable {ι : Type} {T δ : ℝ}

structure Script (T δ : ℝ) (t : ι → ℝ) : Prop where
  when_ : ∀ j, t j ∈ Ioo T (T + δ)
  inj : Function.Injective t
  tends : Tendsto t cofinite (𝓝 T)

lemma Script.order [Infinite ι] {t : ι → ℝ} (ht : Script T δ t) :
    ∃ e : ι ≃ ℕ, ∀ i j, e i < e j → t j < t i :=
  row_order ht.inj (fun i => by
    have h := ht.tends.eventually (eventually_lt_nhds (ht.when_ i).1)
    exact (mem_cofinite.mp h).subset (fun j hj => not_lt.mpr (show t i ≤ t j from hj)))

abbrev Tape (S : Scene) (p : Tangent S.N) (b : Mat 4 4) (t : ι → ℝ)
    (m : ι → ℕ) (r : ι → ℝ) :=
  ∀ j, closedBall (observe (m j) S.ref p b (t j)) (r j)

namespace Tile.Ticket

variable {u : Tile R S} {k : u.Ticket} {b : Mat 4 4}

lemma depth_bound {s} (hit : k.Hit s 0) : k.dep s 0 < 1 / 8 := by
  have h := norm_lt_of_mem_patch (u.chamber_sub hit.event_mem)
  have e (j) := lt_of_abs_lt ((norm_le_pi_norm _ j).trans_lt h)
  unfold dep depth
  linarith only [e 0, e 1, u.s.tiny]

lemma record [Infinite ι] [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] [Lin.Realize]
    {t : ι → ℝ}
    (rg : k.RangeOk δ) (hb : Tetrad S.g k.p b) (ht : Script k.T δ t) (m : ι → ℕ) :
    ∃ C : Set u.s.E, C.Countable ∧
      ∀ G, IsGδ G → u.s.U ∩ Submodule.span ℝ C ⊆ G →
        ∃ (r : ι → ℝ) (s : Tape S k.p b t m r → u.s.E),
          (∀ j, 0 < r j) ∧ Continuous s ∧
          ∀ z, s z ∈ u.s.U ∩ G ∧ k.Stay (s z) δ ∧
            ∀ j, k.row b (t j - k.T) (m j) (s z) = (z j).val := by
  obtain ⟨e, order⟩ := ht.order
  let d j := t j - k.T
  let F j := k.row b (d j) (m j)
  have mem j : d j ∈ Ioc 0 δ := ⟨sub_pos.mpr (ht.when_ j).1,
    sub_le_iff_le_add'.mpr (ht.when_ j).2.le⟩
  have before i j h : d j < d i := sub_lt_sub_right (order i j h) _
  have stay := rg.2.self_of_nhds.2
  have hit j := rg.center (mem j)
  have eq j : F j 0 = observe (m j) S.ref k.p b (t j) := by
    have a := u.pass_zero.observe_eq (hit j).lives b (m j)
    rw [show k.T + d j = t j from add_sub_cancel ..] at a
    exact a.symm
  let n i := e.symm (e i + 1)
  have en i : e (n i) = e i + 1 := e.apply_symm_apply _
  choose c lo hi using fun i => exists_between (show k.dep (d (n i)) 0 < k.dep (d i) 0 from
    stay.mono (Ioc_subset_Icc_self (mem (n i))) (Ioc_subset_Icc_self (mem i))
      (before i _ (by rw [en]; exact Nat.lt_succ_self _)))
  have range i : c i ∈ Icc (0 : ℝ) (1/8) :=
    ⟨((hit _).pos.trans (lo i)).le, ((hi i).trans (depth_bound (hit _))).le⟩
  obtain ⟨C, hc, get⟩ := fusionG (F := F) e rg.2
    (fun j _ h => ((h.2.hit h.1 (mem j)).continuous_row b (m j)).continuousWithinAt)
    (fun i => u.s.high (c i)) (fun i => attain (hit i) hb (range i) (hi i) (m i))
    (fun i => (k.triangular rg (mem (n i)) (lo i) (range i).2).mono (by
      intro z hz changeOk j hij
      have le : d j ≤ d (n i) := by
        obtain h|h := (show e (n i) ≤ e j from (en i).trans_le hij).lt_or_eq
        · exact (before _ _ h).le
        · exact (congrArg d (e.injective h.symm)).le
      exact hz changeOk (d j) ⟨(mem j).1.le, le⟩ b (m j)))
  refine ⟨C, hc, fun G hg sub => ?_⟩
  obtain ⟨r, s, hr, cont, reads⟩ := get G hg (fun _ h => sub ⟨h.1.1, h.2⟩)
  let h (z : Tape S k.p b t m r) (j) : closedBall (F j 0) (r j) :=
    ⟨(z j).val, by rw [eq j]; exact (z j).property⟩
  have ch : Continuous h := continuous_pi fun j =>
    (continuous_apply j).subtype_val.subtype_mk _
  refine ⟨r, s ∘ h, hr, cont.comp ch, fun z => ?_⟩
  obtain ⟨⟨⟨small, ok⟩, good⟩, read⟩ := reads (h z)
  exact ⟨⟨small, good⟩, ok, read⟩

end Tile.Ticket

variable {p : Tangent S.N} {b : Mat 4 4}

structure Play (R : TrialSet) (S : Scene) (p : Tangent S.N) (T δ : ℝ) (b : Mat 4 4)
    (t : ι → ℝ) (m : ι → ℕ) (r : ι → ℝ) : Prop where
  pos : ∀ j, 0 < r j
  play {α : Type} [TopologicalSpace α] (size : #α ≤ 𝔠)
      (f : α → Tape S p b t m r) (hf : Continuous f) :
    ∃ F : Family S α, F.Good ∧ Separated S.Λ F.region ∧ Window F p T δ ∧
      (∀ i j, observe (m j) (F.region i) p b (t j) = (f i j).val) ∧
      ∃ O, Nonempty (Used F R O) ∧ ∀ i, MapsTo ((F.g i).pos F.D p) (Icc T (T + δ)) O

namespace Quilt

lemma play [Infinite ι] [PathTheory] [LimitAPI] [GeoAPI] [ConnectAPI] [ParallelAPI]
    [JetAPI] [CurvatureAPI] [Lin.Realize]
    (q : Quilt R S Bool) (hs : S.Good) (trap : ∀ i, (q.t i).Traps)
    (meet : ((q.t true).O ∩ S.H).Nonempty)
    {k : (q.t false).Ticket} (rg : k.RangeOk δ)
    (hb : Tetrad S.g k.p b) {t : ι → ℝ} (ht : Script k.T δ t) (m : ι → ℕ) :
    ∃ r, Play R S k.p k.T δ b t m r := by
  let u := q.t false
  let w := q.t true
  obtain ⟨C, hc, get⟩ := Tile.Ticket.record rg hb ht m
  obtain ⟨v, cv, -, small, -, pre, pair⟩ := Tile.beacons (fun _ : Unit => w)
    (q.scene.catalogue.union (u.catalogue_span hc))
    (fun _ => 0) (fun _ => w.s.zero_mem) (fun _ => univ_mem)
    (D := fun _ => univ) (fun _ => univ_mem)
  have good := w.avoids_isGδ (cv ()) (fun x => (small () x).1) u
  obtain ⟨r, s, hr, cont, reads⟩ := get _ good (fun a ha =>
    ⟨ha.1, fun x => (pre () x).mono_right (fun j hj => .inr (mem_iUnion₂.mpr ⟨a, ha, hj⟩))⟩)
  refine ⟨r, hr, ?_⟩
  intro α _ size f hf
  obtain ⟨e⟩ := size.trans cube_card
  let a (x : α) : q.Settings
    | false => ⟨s (f x), (reads (f x)).1.1⟩
    | true => ⟨v () (e x), (small () (e x)).1⟩
  have lit : q.Lit a true := by
    refine q.lit (fun x => (pre () (e x)).mono_right subset_union_left) ?_
    intro x y ne i
    cases i with
    | false => exact (reads (f y)).1.2.2 (e x)
    | true => exact pair () _ () _ (e.injective.ne ne)
  obtain ⟨x, hx, hh⟩ := meet
  have ok := q.good hs trap ⟨_, (q.at_face hx).mpr hh⟩ a
  have stay i : k.Stay (a i false) δ := (reads (f i)).2.1
  have pass i := q.pass (a i) false
  refine ⟨_, ok, lit.separated hs ok hx hh, q.window ok rg.1 stay, ?_, u.O,
    ⟨q.used a false (cont.comp hf)⟩, fun i => (pass i).pos_mem (stay i)⟩
  intro i j
  have mem : t j - k.T ∈ Icc 0 δ :=
    ⟨(sub_pos.mpr (ht.when_ j).1).le, sub_le_iff_le_add'.mpr (ht.when_ j).2.le⟩
  have eq := (pass i).observe_eq ((stay i).lives _ mem) b (m j)
  rw [add_sub_cancel] at eq
  exact eq.trans ((reads (f i)).2.2 j)

end Quilt

variable {t : ℕ → ℝ}

lemma Schedule.insert (ht : Schedule T δ t) :
    ∃ u : ℕ → ℝ, Script T δ (Sum.elim t u) ∧ Tendsto u atTop (𝓝[>] T) := by
  let ratio (ij : ℕ × ℕ) := (t ij.1 - T) / (t ij.2 - T)
  have h : ¬ Ioo (0 : ℝ) 1 ⊆ range ratio := fun sub =>
    aleph0_lt_continuum.not_ge ((mk_Ioo_real zero_lt_one).ge.trans
      (mk_le_aleph0_iff.mpr ((countable_range ratio).mono sub)))
  obtain ⟨c, ⟨hc, h1⟩, avoid⟩ := not_subset.mp h
  let u j := T + c * (t j - T)
  have pos j := sub_pos.mpr (ht.2.1 j).1
  have mem j : u j ∈ Ioo T (T + δ) :=
    ⟨(lt_add_iff_pos_right T).mpr (mul_pos hc (pos j)),
     add_lt_add_right ((mul_lt_of_lt_one_left (pos j) h1).trans
       (sub_lt_iff_lt_add'.mpr (ht.2.1 j).2)) T⟩
  have dis i j : t i ≠ u j := fun he =>
    avoid ⟨(i,j), (div_eq_iff (pos j).ne').mpr (by simp [he, u])⟩
  have hu : Tendsto u atTop (𝓝 T) := by
    simpa using tendsto_const_nhds (x := T) |>.add
      ((ht.2.2.sub_const T).const_mul c)
  refine ⟨u, ⟨fun | .inl i => ht.2.1 i | .inr i => mem i, ?_, ?_⟩,
    tendsto_nhdsWithin_iff.mpr ⟨hu, .of_forall (fun i => (mem i).1)⟩⟩
  · rintro (i|i) (j|j) e
    · exact congrArg _ (ht.1 e)
    · exact (dis i j e).elim
    · exact (dis j i e.symm).elim
    · change u i = u j at e
      have eq : t i - T = t j - T := mul_left_cancel₀ hc.ne' (add_left_cancel e)
      exact congrArg _ (ht.1 (by simpa using eq))
  · intro U hU
    have h₁ : t ⁻¹' U ∈ cofinite := Nat.cofinite_eq_atTop.symm ▸ ht.2.2 hU
    have h₂ : u ⁻¹' U ∈ cofinite := Nat.cofinite_eq_atTop.symm ▸ hu hU
    refine (((mem_cofinite.mp h₁).image Sum.inl).union
      ((mem_cofinite.mp h₂).image Sum.inr)).subset ?_
    rintro (i|i) hx
    · exact Or.inl ⟨i, hx, rfl⟩
    · exact Or.inr ⟨i, hx, rfl⟩

lemma modulate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (center : ℕ → E) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    ∃ v : ∀ j, unitInterval → closedBall (center j) (r j), (∀ j, Continuous (v j)) ∧
      ∀ s s', s ≠ s' → ∀ L : E →L[ℝ] ℝ, L ≠ 0 →
        ∃ᶠ j in atTop, L (v j s) ≠ L (v j s') := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E
  let y j := d (Nat.unpair j).1
  let c j := r j / (1 + ‖y j‖)
  have hc j : 0 < c j := div_pos (hr j) (by positivity)
  have mem j (s : unitInterval) : center j + (s.val * c j) • y j ∈ closedBall (center j) (r j) := by
    rw [mem_closedBall, dist_eq_norm_sub, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg s.2.1 (hc j).le)]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (hc j).le s.2.2) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (hc j).le).trans_eq (div_mul_cancel₀ _ (by positivity)))
  refine ⟨fun j s => ⟨_, mem j s⟩, fun j => (continuous_const.add
    ((continuous_subtype_val.mul continuous_const).smul continuous_const)).subtype_mk _, ?_⟩
  intro s s' ne L hL
  have : ∃ i, L (d i) ≠ 0 := by
    by_contra! h
    exact hL (DFunLike.coe_injective
      (hd.equalizer L.continuous continuous_zero (funext h)))
  obtain ⟨i, hi⟩ := this
  refine frequently_atTop.mpr fun n => ⟨Nat.pair i n, Nat.right_le_pair .., ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, y, Nat.unpair_pair]
  exact fun h => ne (Subtype.ext (mul_right_cancel₀ (hc _).ne'
    (mul_right_cancel₀ hi (add_left_cancel h))))

variable [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI]

lemma Window.tide_formula {α : Type} {F : Family S α} (win : Window F p T δ)
    (good : F.Good) (hb : Tetrad S.g p b) {v} (hv : Rest S.g p v) :
    ∃ (L : Readings 0 →L[ℝ] ℝ) (d : ℝ), L ≠ 0 ∧
      ∀ i s, s ∈ Ioo T (T + δ) →
        tide (F.region i) p v s = L (observe 0 (F.region i) p b s) + d := by
  obtain ⟨u, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (det_ne_of_pull_eta hb.1))) v
  have hz : u 0 = 0 := by
    rw [← neg_eq_zero, ← bil_eta_single_zero, ← hb.1, bil_pull, Matrix.mulVec_single_one, hb.2]
    exact hv.1
  obtain ⟨L, d, ne, eq⟩ := JetAPI.tide S.Λ u hz (by rw [← hb.1, bil_pull]; exact hv.2)
  refine ⟨L, d, ne, fun i s hs => ?_⟩
  have lives : (F.g i).Lives F.D p s :=
    (win.crossing i).lives ⟨(win.cross.pos.trans hs.1).le, hs.2.le⟩
  have mem := win.cross.base_mem
  have tet : Tetrad (F.g i) p b :=
    ⟨by rw [show (F.g i).mat _ = _ from congrArg Cone.g (good.pre i mem)]; exact hb.1, hb.2⟩
  have now := lives.tetrad (good.regular i) tet
  have e := eq (good.einstein i) lives.pos_mem now.1
  rw [now.2, ← Matrix.mulVec_mulVec] at e
  exact e

variable [PathTheory] [LimitAPI] [CurvatureAPI] [Lin.Realize]
  [ComparisonAPI] [CountAPI] [MaximalAPI]

lemma Equipped.prescribes (he : Equipped S R) (hs : S.Good) :
    Prescribes S R := by
  intro p T b cross hb
  obtain ⟨q, trap, hit, meet⟩ := he.two hs cross.atH
  let k : (q.t false).Ticket := ⟨p, T, cross, hit⟩
  obtain ⟨δ, rg⟩ := k.exists_range
  refine ⟨δ, rg.1, (q.t false).pass_zero.lives (k := k)
    (rg.center (right_mem_Ioc.mpr rg.1)).lives, fun t ht m => ?_⟩
  obtain ⟨u, script, tend⟩ := ht.insert
  let t' := Sum.elim t u
  let m' := Sum.elim m (fun _ : ℕ => 0)
  obtain ⟨r, play⟩ : ∃ r, Play R S p T δ b t' m' r := q.play hs trap meet rg hb script m'
  obtain ⟨v, cv, detects⟩ := modulate (fun j => observe 0 S.ref p b (u j))
    (fun j => play.pos (.inr j))
  let Y := Records S p b t m (r ∘ Sum.inl)
  let f (x : Y × unitInterval) : Tape S p b t' m' r
    | .inl j => x.1 j
    | .inr j => v j x.2
  have cf : Continuous f := continuous_pi (fun
    | .inl j => (continuous_apply j).comp continuous_fst
    | .inr j => (cv j).comp continuous_snd)
  obtain ⟨F, good, sep, win, reads, used⟩ := play.play (small_card _) f cf
  refine ⟨_, F, fun j => play.pos (.inl j), good, ?_, ?_, used⟩
  · refine sep.distinction _ (small_card _) (fun y => ?_)
    refine (mk_Icc_real zero_lt_one).ge.trans
      (mk_le_of_injective (f := fun s => ⟨(y,s), rfl⟩) ?_)
    exact fun _ _ e => congrArg (fun x => x.val.2) e
  · refine ⟨win, fun i j => reads i (.inl j), ?_⟩
    intro y s s' ne w hw
    obtain ⟨L, d, hL, eq⟩ := win.tide_formula good hb hw
    have at_j z j : tide (F.region (y,z)) p w (u j) = L (v j z) + d :=
      (eq _ _ (script.when_ (.inr j))).trans
        (congrArg (fun a => L a + d) (reads (y,z) (.inr j)))
    refine tend.frequently ((detects s s' ne L hL).mono (fun j h => ?_))
    rw [at_j, at_j]
    exact fun e => h (add_right_cancel e)

/-! ## Smooth futures -/

public theorem makeSmoothAPI [Ein.Evolution] [TubeAPI] [TubePlusAPI] :
    SmoothAPI where
  result hr := {
    simultaneous hs := (equipped hr hs.toBasic).simultaneous hs
    prescribes hs := (equipped hr hs.toBasic).prescribes hs
    carriage hg := hg.carriage
    smooth hg := hg.smooth_tide
    tetrad := exists_tetrad
    through hs := (equipped hr hs.toBasic).through hs.toBasic
    faithful := JetAPI.faithful
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.makeSmoothAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
