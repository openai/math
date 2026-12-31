module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideFolio
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.AudioGeom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Exterior residual estimates

A concert has a controlled slow medium, a controlled wave on it, and
regular settings. We organize the residual estimates at a flat or zoomed
camera. In particular we compare the crude (unweighted) cost of the deleted
residual to the gain we charge to its oscillatory part: after exploiting
the quadratic structure, only two terms need to be paid for by the higher
quality of the wave along the beam.

This gives `Broadcast`, a strong family estimate for our residual.

* The cusp cancellation passes through the mean, so that in the
  sector it agrees to high order with smooth shadows.
* The phase residual pays a ray weight, estimated even on a wider
  beam than needed for the main residual.
* The oscillatory residual pays such a weight on top of the
  natural cusp order.

Restricting and forgetting shadows yields the engine output.
Finally, `Broadcast` is stable under parameter differentiation,
which gives us strong sources `SheetMusic` for the Taylor coefficient
solves.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.Wedge SmoothBranching.Wedge Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next

variable {θ : Turf}

namespace Board

variable (B : Board θ)

def InRange (S : Folio θ) : Prop :=
  Set.EqOn S.m B.τ.tip.env (B.sectorAt S.r.l) ∧
  ∀ i, Set.EqOn (S.dm i) 0 (B.sectorAt S.r.l)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [Cusp.Engine]

structure Concert (z : Hy ℂ) (U : Set P) (S : Hy (P → Folio θ)) : Prop where
  medium : B.Medium U (fun p => (S p).r.l)
  pair : B.MediumPair z U (fun p => (S p).r.l) (fun p i => ((S p).dr i).l)
  spark : B.Spark U (fun p => (S p).r.l) (fun p => (S p).r.w)
  sparkPair : B.SparkPair z U (fun p => (S p).r.l) (fun p i => ((S p).dr i).l)
    (fun p => (S p).r.w) (fun p i => ((S p).dr i).w)
  comet (i : Bool) : B.Comet z U (fun p => (S p).r) (fun p => (S p).dr i)
  freq (p : Hy P) : Ev (p ∈ U) → AllJetAt .base 1 (fun q => (S q).p) p
  m : B.All .base 1 1 U (fun p => (S p).m)
  dm (i : Bool) : B.All .base 1 z U (fun p => (S p).dm i)
  q (i : Bool) : B.All .base 1 z U (fun p => (S p).q i)
  range : Ev (∀ p ∈ U, B.InRange (S p))
  legal : Ev (∀ p ∈ U, (S p).Legal B z)
  beat : ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ y ∈ K, Reduced.Good y) ∧
    Ev (∀ p ∈ U, ∀ x ∈ B.now (S p).r.l, ∀ t : ℝ,
      (S p).r.l.g x + (S p).p • (S p).r.w.amp (x,t) ∈ K)

structure Camera (z : Hy ℂ) (U : Set P) (S : Hy (P → Folio θ))
    (p : Hy P) (ℓ : Hy Lens) : Prop extends B.Concert z U S where
  axle : B.Axle
  mem : Ev (p ∈ U)
  uses : Ev (B.Uses ℓ)

attribute [local irreducible] AllJetAt

namespace Camera
open scoped SmoothBranching.Ultra.Grow

section
omit [Cusp.Engine]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Hy P} {x : Hy Sp} {t c w : Hy ℝ}

lemma curry_t {g : Hy (ℝ → P × Pad → E)}
    (h : TJetAt .base w c g (p,x,t)) :
    TJetAt .base w c (fun s y => g s (y.1.1,y.1.2,y.2)) ((p,x),t) := by
  have k := Ride.centered_id (β := .base) (x := ((p,x),t))
  exact h.comp_centered (x := ((p,x),t)) (f := fun _ y => (y.1.1,y.1.2,y.2))
    (.stationary (k.fst.fst.prodMk (k.fst.snd.prodMk k.snd)))

lemma uncurry_j {g : Hy ((P × Sp) × ℝ → E)}
    (h : AllJetAt .base c g ((p,x),t)) :
    AllJetAt .base c (fun y => g ((y.1,y.2.1),y.2.2)) (p,x,t) := by
  have k := Ride.centered_id (β := .base) (x := (p,x,t))
  exact h.comp_centered (x := (p,x,t)) (f := fun y => ((y.1,y.2.1),y.2.2))
    ((k.fst.prodMk k.snd.fst).prodMk k.snd.snd)

private lemma path_congr {g f : Hy (ℝ → P → E)}
    (hf : TJetAt .base w c f p)
    (cd : ∀ k : ℕ, Ev (ContDiffAt ℝ k (Function.uncurry g) (0,p)))
    (e : Ev (∀ᶠ y in 𝓝 p, (fun s => g s y) =ᶠ[𝓝 0] fun s => f s y)) :
    TJetAt .base w c g p where
  cd := cd
  base := hf.base.congr (e.mono fun he => he.mono fun _ hh => hh.self_of_nhds)
  tan := hf.tan.congr (e.mono fun he => he.mono fun _ hh => hh.deriv_eq)

end

def a (ℓ : Lens) : ℝ := ℓ.r ^ B.baseDrop * ℓ.r⁻¹ ^ 2

def b (ℓ : Lens) : ℝ := ℓ.r⁻¹ ^ 2

def spin (S : P → Folio θ) (ℓ : Lens) (i : Bool) (y : P × Sp) : Spin :=
  (S y.1).spin i (ℓ.cam y.2)

variable {B} {z : Hy ℂ} {U : Set P} {S : Hy (P → Folio θ)}
variable {p : Hy P} {ℓ : Hy Lens}

variable (h : B.Camera z U S p ℓ) (i : Bool)
include h

local notation "w" => (B.fee z ℓ.x)

lemma mic : B.Mic .base U z (fun q => (S q).r.l) (fun q => ((S q).dr i).l) p ℓ :=
  h.medium.mic h.axle h.pair i h.mem h.uses

lemma pos : Ev (0 < ℓ.r) := h.uses.mono fun he => h.axle.r_pos he

lemma posA : Ev (0 < a B ℓ) := h.pos.mono fun hr => by unfold a; positivity
lemma hb : 1 ≲ b ℓ := by
  unfold b
  ugrow [h.axle.r_bound h.uses, h.pos]

lemma ba_eq : Ev (b ℓ * a B ℓ = ℓ.r ^ (B.baseDrop - 4)) := by
  filter_upwards [h.pos] with _ hr
  unfold b a
  rw [Real.rpow_sub hr, Real.rpow_ofNat]
  ring

lemma hba : b ℓ * a B ℓ ≲ 1 := by
  have hd := B.drop_large h.medium.ready.valid
  have hk := (h.mic false).pow_le (show 0 ≤ B.baseDrop - 4 by linarith)
  simp only [Real.rpow_zero] at hk
  ugrow [hk, h.ba_eq]

lemma lit :
    Ev (∀ᶠ u in 𝓝 (p, ℓ.dot), (S u.1).Lit i none (ℓ.cam u.2)) := by
  filter_upwards [h.legal, (h.mic i).near] with _ hl hn
  filter_upwards [hn] with y hy
  exact (hl _ hy.1).lit i hy.2

lemma freqSpin : TJetAt .base w 1 (fun s u => (spin S ℓ i u).p s) (p, ℓ.dot) :=
  Spin.lift_tjet (TJetAt.stationary (h.freq p h.mem)) _

def seat (S : P → Folio θ) (ℓ : Lens) (i : Bool) (s : ℝ) (q : P) (x : Sp) :=
  (S q).Y i (ℓ.cam x) s

variable [FiniteDimensional ℝ P]

lemma ξ :
    TJetAt .base w (b ℓ) (fun s u => (spin S ℓ i u).ξ s) (p,ℓ.dot) := by
  have m := h.mic i
  have hφ : Warped .base w (1 * ℓ.r ^ (0:ℝ)) (seat S ℓ i)
      (fun s q => ((S q).R i s).φ) p ℓ.dot :=
    m.sound (f := fun q => (S q).r.w.φ) (df := fun q => ((S q).dr i).w.φ)
      h.spark.phase (h.sparkPair.phase i)
  simpa only [Real.rpow_zero, one_mul] using!
    m.warp.jCov (φ := fun s q => ((S q).R i s).φ) hφ

lemma v (t : Hy ℝ) :
    TJetAt .base w (a B ℓ) (fun s y => (spin S ℓ i y.1).v s y.2) ((p,ℓ.dot),t) := by
  have m := h.mic i
  have hv := m.soundA (g := fun q => (S q).r.w.amp) (dg := fun q => ((S q).dr i).w.amp)
    h.spark.amp (h.sparkPair.amp i) t
  have hj := m.warp.jFast (v := fun s q => ((S q).R i s).amp) hv
  simp only [one_mul] at hj
  exact curry_t hj

lemma qSpin : TJetAt .base w 1 (fun s u => (spin S ℓ i u).q s) (p,ℓ.dot) := by
  have hq := (h.mic i).all (f := 0) (fun _ _ _ => .zero) (h.q i)
  simpa only [zero_add] using! hq

lemma gauge : Spin.Gauge w (a B ℓ) (b ℓ) (spin S ℓ i) (p,ℓ.dot) where
  na := h.posA.mono fun hr => hr.ne'
  hb := h.hb
  hba := h.hba
  p := h.freqSpin i
  j := ((h.mic i).all h.m (h.dm i)).prodMk
    (h.medium.j2_g h.axle h.pair i h.mem h.uses)
  ξ := h.ξ i
  v := h.v i
  q := h.qSpin i
  safe := by
    obtain ⟨K, hc, hg, hj⟩ := h.medium.valid
    refine fun y hy => hg _ (hy.closed hc.isClosed ?_)
    filter_upwards [h.mem, (h.mic i).inside, hj] with _ hp hx k
    simp only [spin, Folio.spin, Folio.Y_zero, Folio.R_zero]
    exact k p hp _ ⟨_,hx,rfl⟩
  safe' t := by
    obtain ⟨K, hc, hg, hj⟩ := h.beat
    refine fun y hy => hg _ (hy.closed hc.isClosed ?_)
    filter_upwards [h.mem, (h.mic i).inside, hj] with _ hp hx k
    simp only [spin, Folio.spin, Folio.Y_zero, Folio.R_zero]
    exact k p hp _ ⟨_,hx,rfl⟩ t
  proper := (h.lit i).mono fun hl => hl.mono fun _ hl => hl.proper

omit h

structure Glint (B : Board θ) (z : Hy ℂ) (S : Hy (P → Folio θ))
    (p : Hy P) (ℓ : Hy Lens) (i : Bool) : Prop where
  phase : TJetAt .base (B.fee z ℓ.x) (ℓ.r ^ B.phaseShine)
    (fun s u => (spin S ℓ i u).rayPath s) (p,ℓ.dot)
  single (t : Hy ℝ) : TJetAt .base (B.fee z ℓ.x) (ℓ.r ^ B.waveShine)
    (fun s y => (spin S ℓ i y.1).singlePath s y.2) ((p,ℓ.dot),t)

include h in
lemma glint_regular (hr : 1 ≲ ℓ.r) : Glint B z S p ℓ i := by
  have he : ℓ.r ≐ 1 := ⟨h.axle.r_bound h.uses, hr⟩
  have pow (d : ℝ) : 1 ≲ ℓ.r ^ d := by
    obtain ⟨n,hn⟩ := exists_nat_gt d
    have k := (h.mic i).pow_le hn.le
    simp only [Real.rpow_natCast] at k
    exact Bound.trans (by simpa only [one_pow] using hr.pow n) k
  have hb : b ℓ ≲ 1 := by unfold b; ugrow [he]
  have g := h.gauge i
  exact ⟨(g.rayPath hb).mono (Budget.base.of_bound (pow _)),
    fun t => (g.singlePath t).mono (Budget.base.of_bound (h.hba.trans (pow _)))⟩

variable [Reduced.ReducedAPI]

omit [Cusp.Engine] in
private lemma single_alg (t : ℝ) (j : Spin.JJ) (ξ : Cov) (v : Fast (Ten ℝ))
    (hg : Reduced.Good j.2.1.1) :
    Quads.single Reduced.qform t j ξ v =
      t • (Reduced.form.lin j).resid v.1 + (Reduced.form.lin j).transport ξ v.2.1 := by
  rw [Quads.single, Reduced.qform_one,
    ← Form.smoothAt.lin_resid (z := j) (Reduced.form_smoothAt hg),
    Quads.bump, LC.resid_add, LC.resid_smul]
  rfl

def fromBeam (B : Board θ) (S : Folio θ) (x : Sp) (i : Bool) (s t : ℝ) :=
  S.p • echo1 B.τ.tip.env (S.R i s) (S.Y i x s,t) +
    echoT B.τ.tip.env (S.R i s) (S.Y i x s,t)

omit [Cusp.Engine] in
/-- Near any physical point of the core sector, the settings are frozen
in the variation; thus the single-amplitude term is controlled using the
two operators with frozen settings. -/
private lemma single_eq {T : Folio θ} {x : Sp} {t : ℝ} {z : ℂ}
    (ha : B.Axle) (hl : T.Legal B z) (hr : B.InRange T) (hx : x ∈ B.sector) :
    (fun s => (T.spin i x).singlePath s t) =ᶠ[𝓝 0] fun s => fromBeam B T x i s t := by
  have hp := (hl.lit i (ha.sector_sub hx)).proper
  have hg := hp.jc.snd.fst.fst.continuousAt
  have hn : ∀ᶠ s in 𝓝 (0:ℝ), T.Y i x s ∈ B.sectorAt T.r.l := by
    have hf := hl.scroll.lilt.fit
    have hZ : Tendsto (fun s => T.r.l.Z (T.Y i x s)) (𝓝 0) (𝓝 x) := by
      have hc := (hf.Z_cd.continuous.continuousAt.comp
        (T.Y_cd i x).continuousAt).tendsto
      simpa [hf.left _] using! hc
    exact (hZ.eventually (ha.isOpen_sector.eventually_mem hx)).mono fun _ hs =>
      ⟨_, hs, hf.right _⟩
  filter_upwards [hn, hg.tendsto.eventually (Reduced.isOpen_good.eventually_mem hp.good)]
    with s hs good
  have e : T.M i s (T.Y i x s) = B.τ.tip.env (T.Y i x s) := by
    simp only [Folio.M, Pi.add_apply, Pi.smul_apply, hr.1 hs, hr.2 i hs, Pi.zero_apply,
      smul_zero, add_zero]
  rw [Spin.singlePath, single_alg _ _ _ _ good]
  dsimp only [Folio.spin]
  rw [e]
  rfl

include h in
private lemma single_gain (ht : Ev (ℓ.x ∈ B.sector)) {d t : Hy ℝ}
    (hk : TJetAt .base w d
      (fun s y => fromBeam B (S y.1.1) (ℓ.cam y.1.2) i s y.2) ((p,ℓ.dot),t)) :
    TJetAt .base w d (fun s y => (spin S ℓ i y.1).singlePath s y.2) ((p,ℓ.dot),t) := by
  apply path_congr hk ((h.gauge i).singlePath t).cd
  filter_upwards [h.legal, h.range, ht, h.uses, (h.mic i).near]
    with _ hl hr hx he hn
  have hcam : ContinuousAt (fun y => ℓ.cam y.1.2) ((p,ℓ.dot),t) :=
    (h.axle.cam_cd he).continuous.continuousAt.comp continuousAt_fst.snd
  filter_upwards [hcam.tendsto.eventually (h.axle.isOpen_sector.eventually_mem hx),
    continuousAt_fst.tendsto.eventually hn] with y hy hu
  exact single_eq i h.axle (hl _ hu.1) (hr _ hu.1) hy

lemma glint_focus {x : Hy Sp} (h : B.Camera z U S p (B.focus x))
    (hx : Ev (x ∈ B.S.band)) (hr : Ev (B.X x ∈ B.rays 12)) (ht : ‖sp x‖ ≺ 1) :
    Glint B z S p (B.focus x) i := by
  have k := h.comet i p h.mem x hx hr ht
  constructor
  · simpa only [focus_x, fee_X] using! k.phase
  intro t
  apply h.single_gain i
  · filter_upwards [hx] with _ hx
    rw [focus_x]; exact B.band_subset ⟨_, hx, rfl⟩
  simp only [focus_x, fee_X]
  have hp : TJetAt .base (B.fee z x) 1 (fun _ (y : P × Pad) => (S y.1).p) (p,0,t) :=
    Spin.lift_tjet (TJetAt.stationary (h.freq p h.mem)) _
  have hu := hp.smul (k.slow t)
  simp only [one_mul] at hu
  exact curry_t (hu.add (k.fast t))

lemma glint_focus_all {x : Hy Sp} (h : B.Camera z U S p (B.focus x))
    (hx : Ev (x ∈ B.S.band)) (hr : Ev (B.X x ∈ B.rays 12)) :
    Glint B z S p (B.focus x) i := by
  by_cases hb : 1 ≲ (B.focus x).r
  · exact h.glint_regular i hb
  have ht := h.axle.r_tiny h.uses hb
  simp only [focus_x, h.axle.tag_X] at ht
  exact h.glint_focus i hx hr ht

variable {τ : Bool}
variable (hz : τ = false → Ev (z = 1))
include h hz

omit [FiniteDimensional ℝ P] [Reduced.ReducedAPI] [Cusp.Engine] h in
lemma fee_ok : τ = false → Ev (w = 1) := by
  intro hτ
  filter_upwards [hz hτ] with _ h
  simp [h, fee]

omit [Reduced.ReducedAPI] in
lemma mean :
    AllJetAt .base w (fun u => (S u.1).mean τ i (ℓ.cam u.2)) (p,ℓ.dot) := by
  have hg := (h.gauge i).mean (fee_ok hz)
  simp only [mul_one] at hg
  exact hg.congr ((h.lit i).mono fun hn => hn.mono fun _ hk => hk.mean τ)

omit [FiniteDimensional ℝ P] [Reduced.ReducedAPI] hz in
lemma gain {d : ℝ} (hd : d ≤ (B.baseDrop - 4) + (B.baseDrop - 4)) :
    b ℓ * a B ℓ * (b ℓ * a B ℓ) ≲ ℓ.r ^ d := by
  refine Bound.trans (.of_ev_eq ?_) ((h.mic false).pow_le hd)
  filter_upwards [h.pos, h.ba_eq] with _ hr e
  rw [e, Real.rpow_add hr]

lemma diff {d : ℝ} (hd : d ≤ (B.baseDrop - 4) + (B.baseDrop - 4)) :
    AllJetAt .base (w * ℓ.r ^ d)
      (fun u => (S u.1).mean τ i (ℓ.cam u.2) - (S u.1).slow τ i (ℓ.cam u.2))
      (p,ℓ.dot) := by
  refine ((h.gauge i).mean_slow (fee_ok hz)).mono (by ugrow [h.gain hd]) |>.congr ?_
  exact (h.lit i).mono fun hn => hn.mono fun _ hk => congrArg₂ (· - ·) (hk.mean τ) (hk.slow τ)

omit [FiniteDimensional ℝ P] [Reduced.ReducedAPI] in
lemma phase (hg : Glint B z S p ℓ i) :
    AllJetAt .base (w * ℓ.r ^ B.phaseShine)
      (fun u => (S u.1).phase τ i (ℓ.cam u.2)) (p,ℓ.dot) :=
  (tap_jet hg.phase (fee_ok hz)).congr
    ((h.lit i).mono fun hn => hn.mono fun _ hk => hk.phase τ)

omit [Reduced.ReducedAPI] in
lemma wave_glint (hg : Glint B z S p ℓ i)
    (hd : B.waveShine ≤ (B.baseDrop - 4) + (B.baseDrop - 4)) (t : Hy ℝ) :
    AllJetAt .base (w * ℓ.r ^ B.waveShine)
      (fun u => (S u.1).wave τ i (ℓ.cam u.2.1,u.2.2)) (p,ℓ.dot,t) := by
  have hk := (h.gauge i).wave (fee_ok hz) (h.gain hd) t (hg.single t)
  refine uncurry_j (g := fun y => (S y.1.1).wave τ i (ℓ.cam y.1.2,y.2)) (hk.congr ?_)
  filter_upwards [h.lit i] with _ hn
  filter_upwards [continuousAt_fst.tendsto.eventually hn] with y hy
  exact hy.wave τ _

end Camera

section Quiet
omit [Cusp.Engine]

def Off (w : ℝ) (x : Sp) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ B.E ∧ y ∉ B.rays w

def Lights (w : ℝ) (S : Folio θ) : Prop :=
  B.Shine w S.r.l S.r.w ∧ ∀ i, B.Shine w S.r.l (S.dr i).w

variable {B} {w : ℝ} {S : Folio θ} {x : Sp}

lemma Off.inside (h : B.Off w x) : x ∈ B.E :=
  h.self_of_nhds.1

lemma Off.eventually (h : B.Off w x) : ∀ᶠ y in 𝓝 x, B.Off w y :=
  eventually_eventually_nhds.mpr h

lemma Off.quiet (ho : B.Off w x) (hf : B.Fitted S.r.l)
    (hl : B.Lights w S) (i) :
    S.Quiet i x := by
  have ht : Tendsto S.r.l.Z (𝓝 (S.r.l.Y x)) (𝓝 x) := by
    simpa [ContinuousAt, hf.left _] using hf.Z_cd.continuous.continuousAt (x := S.r.l.Y x)
  filter_upwards [ht.eventually ho] with y hy t
  simpa only [hf.right _] using And.intro (hl.1 _ hy.1 hy.2 t) (hl.2 i _ hy.1 hy.2 t)

lemma Off.wave {z : ℂ} (ho : B.Off w x) (hf : S.Legal B z)
    (hl : B.Lights w S) (τ i t) :
    S.wave τ i (x,t) = 0 :=
  (hf.lit i ho.inside).wave_quiet τ (ho.quiet hf.scroll.lilt.fit hl i) t

lemma Off.mean [Reduced.ReducedAPI] {z : ℂ} (ho : B.Off w x) (hf : S.Legal B z)
    (hl : B.Lights w S) (τ i) :
    S.mean τ i x = S.slow τ i x :=
  (hf.lit i ho.inside).mean_quiet τ (ho.quiet hf.scroll.lilt.fit hl i)

lemma Axle.off_two (ha : B.Axle) (hx : x ∈ B.E) (hr : x ∉ B.rays 12) : B.Off 2 x :=
  ha.off_rays hx hr (by norm_num) (by norm_num)

end Quiet

variable {B} {z : Hy ℂ} {U : Set P} {S : Hy (P → Folio θ)}
variable {p : Hy P} {ℓ : Hy Lens}

lemma Concert.lights (h : B.Concert z U S) :
    Ev (∀ q ∈ U, B.Lights 2 (S q)) := by
  filter_upwards [h.spark.shine, h.sparkPair.shine] with _ hu hv q hq
  exact ⟨hu q hq,hv q hq⟩

lemma Camera.wave_off (h : B.Camera z U S p ℓ) (ho : Ev (B.Off 2 ℓ.x))
    (τ i) (t : Hy ℝ) :
    AllJetAt .base (B.fee z ℓ.x * ℓ.r ^ B.waveShine)
      (fun u => (S u.1).wave τ i (ℓ.cam u.2.1,u.2.2)) (p,ℓ.dot,t) := by
  refine AllJetAt.zero.congr ?_
  filter_upwards [ho, h.legal, h.toConcert.lights, h.mem, h.uses] with _ ho hg hl hp he
  have h1 : ∀ᶠ u in 𝓝 (p,ℓ.dot,t), u.1 ∈ U :=
    continuousAt_fst.tendsto.eventually (h.medium.motion.isOpen.eventually_mem hp)
  have h2 : ∀ᶠ u in 𝓝 (p,ℓ.dot,t), B.Off 2 (ℓ.cam u.2.1) :=
    ((h.axle.cam_cd he).continuous.continuousAt.comp continuousAt_snd.fst).tendsto.eventually
      ho.eventually
  filter_upwards [h1,h2] with u hu hx using hx.wave (hg _ hu) (hl _ hu) τ i _

section
omit [Cusp.Engine]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {β : Budget} {w : Hy (ℝ → ℝ)} {f : Hy (P → Sp → E)}

lemma Axle.out (ha : B.Axle)
    (h : JointDomain β U B.S.domain w (fun p => f p ∘ B.X)) :
    JointDomain β U B.sector w f := by
  intro p hp x hx
  have hj := ha.unX_jet β (hx.mono fun h => ha.E_sp (ha.sector_sub h))
  have hh := h p hp _ (hx.mono fun h => ha.mem_sector.mp h)
  have hg := hh.comp_centered (x := (p,x)) (f := fun a => (a.1, B.unX a.2))
    (Ride.centered_id.fst.prodMk (jet_const_family p hj))
  simpa [ha.X_unX] using! hg

lemma Axle.into (ha : B.Axle)
    (h : JointDomain β U B.sector w f) :
    JointDomain β U B.S.domain w (fun p => f p ∘ B.X) := by
  intro p hp x hx
  have hj := (ha.X_ride (β := β) (w := 1) hx).centered.base
  exact (h p hp (B.X x) (hx.mono fun h => ⟨_, h, rfl⟩)).comp_centered (x := (p,x))
    (f := fun a => (a.1, B.X a.2)) (Ride.centered_id.fst.prodMk (jet_const_family p hj))

end

def pitch (θ : Turf) (τ : Bool) : ℝ := if τ then (θ.prominence : ℝ) - 1 else θ.prominence + 3

def gain (B : Board θ) := (B.baseDrop - 4) + (B.baseDrop - 4)

structure Boxoffice (B : Board θ) : Prop extends B.Axle where
  pitch (τ) : pitch θ τ ≤ B.gain
  wave : B.waveShine ≤ B.gain

namespace Concert

variable (h : B.Concert z U S) (ha : B.Boxoffice)
include h ha

lemma flat (hp : Ev (p ∈ U)) {x : Hy Sp} (hx : Ev (x ∈ B.flat)) :
    B.Camera z U S p (Lens.flat x) :=
  ⟨h, ha.toAxle, hp, hx.mono fun h => uses_flat h⟩

lemma focus (hp : Ev (p ∈ U)) {x : Hy Sp} (hx : Ev (x ∈ B.S.band)) :
    B.Camera z U S p (B.focus x) :=
  ⟨h, ha.toAxle, hp, hx.mono fun h => uses_focus h⟩

variable {τ : Bool} (hz : τ = false → Ev (z = 1)) (i : Bool)
variable [FiniteDimensional ℝ P] [Reduced.ReducedAPI]

include hz

omit [Reduced.ReducedAPI] in
lemma mean :
    JointDomain .base U B.flat (fare B.P z) (fun p => (S p).mean τ i) :=
  fun _ hp _ hx => (h.flat ha hp hx).mean i hz

lemma diff_band :
    JointBand .base U B.S (fare B.P z) (pitch θ τ)
      (fun p => ((S p).mean τ i - (S p).slow τ i) ∘ B.X) := by
  intro p hp x hx
  simpa only [focus_x, fee_X] using! (h.focus ha hp hx).diff i hz (ha.pitch _)

lemma phase :
    B.RaySound .base 1 z U 12 B.phaseShine (fun p => (S p).phase τ i) where
  flat p hp x hx := by
    have c := h.flat ha hp (hx.mono fun h => h.1)
    simpa [Lens.flat] using! c.phase i hz (c.glint_regular i .rfl)
  band _ hp _ hx hr := by
    have c := h.focus ha hp hx
    simpa only [focus_x, fee_X, one_mul] using!
      c.phase i hz (c.glint_focus_all i hx hr)

lemma wave :
    B.SoundA .base 1 z U B.waveShine (fun p => (S p).wave τ i) where
  flat _ hp _ hx t := by
    have c := h.flat ha hp hx
    simpa [Lens.flat] using! c.wave_glint i hz (c.glint_regular i .rfl) ha.wave t
  band _ hp x hx t := by
    have c := h.focus ha hp hx
    rcases ultra.eventually_or.1 (show Ev (B.X x ∈ B.rays 12 ∨ _) from
      Eventually.of_forall fun _ => em _) with hr | hr
    · simpa only [focus_x, fee_X, one_mul] using!
        c.wave_glint i hz (c.glint_focus_all i hx hr) ha.wave t
    · have hk : Ev (B.Off 2 (B.focus x).x) :=
        ((c.mic i).inside.and hr).mono fun h =>
          Axle.off_two ha.toAxle h.1 (by simpa using h.2)
      simpa only [focus_x, fee_X, one_mul] using! c.wave_off hk τ i t

lemma diff :
    JointPure .base U B.S (fare B.P z) (pitch θ τ)
      (fun p => ((S p).mean τ i - (S p).slow τ i) ∘ B.X) where
  band := h.diff_band ha hz i
  lower := by
    filter_upwards [h.legal, h.lights] with _ hg hl p hp x hx
    have ha := ha.toAxle
    have hc : x ∈ B.collar := Or.inl hx
    have ho := ha.off_two (ha.collar_E hc) (ha.collar_off hc 12)
    exact sub_eq_zero.mpr (ho.mean (hg p hp) (hl p hp) τ i)

section
omit [Reduced.ReducedAPI] [FiniteDimensional ℝ P]

omit hz in
lemma q_joint :
    JointDomain .base U B.S.domain (fare B.P z)
      (fun p => (S p).q i ∘ (S p).r.l.Y ∘ B.X) := by
  apply ha.toAxle.into (f := fun p => (S p).q i ∘ (S p).r.l.Y)
  intro p hp x _
  have hj := Motion.centered_Y (f := fun p => (S p).r.l.ξ) (h.medium.motion.jet_ξ hp x)
  refine (h.q i p hp ((S p).r.l.Y x)).comp_centered (x := (p,x))
    (f := fun a => (a.1, (S a.1).r.l.Y a.2)) hj |>.mono (.of_ev_eq ?_)
  filter_upwards [h.medium.motion.fit, hp] with _ hf hp
  simp [fee, (hf _ hp).Y_time]

variable [Capsule.ForwardAPI]

lemma shadow :
    JointDomain .base U B.sector (fare B.P z) (fun p => (S p).shadow τ i) := by
  have hu := h.medium.ready.region.open_
  have hd : Ev (IsOpen B.S.domain) := .of_forall ha.sector_valid.isOpen_domain
  apply ha.toAxle.out
  cases τ with
  | false =>
    refine h.medium.ready.forward.F₀.mono ?_ |>.congr hu hd ?_
    · intro _ _
      exact .of_ev_eq ((hz rfl).mono fun h => by simp [h])
    filter_upwards [h.medium.motion.fit, h.range] with _ hf hr p hp
    exact (ha.toAxle.F₀ (hf p hp) (hr p hp).1).symm
  | true =>
    have hh := (h.medium.ready.forwardD (h.pair.variation i)).F₀
    refine (hh.sub (h.q_joint ha i)).congr hu hd ?_
    filter_upwards [h.medium.motion.fit, h.pair.proper, h.range] with _ hf hv hr p hp
    exact (ha.toAxle.dF₀ (hf p hp) (hr p hp).1 ((hv p hp).fit i) ((hr p hp).2 i) _).symm

lemma slow :
    JointPure .base U B.S (fare B.P z) (pitch θ τ)
      (fun p => ((S p).slow τ i - (S p).shadow τ i) ∘ B.X) := by
  have hu := h.medium.ready.region.open_
  have hs := ha.sector_valid.wvalid
  have a := ha.toAxle
  cases τ with
  | false =>
    refine (h.medium.high a).mono ?_ |>.congr hu hs ?_
    · intro _ _
      exact .of_ev_eq ((hz rfl).mono fun h => by simp [h])
    filter_upwards [h.medium.motion.fit, h.range, h.medium.wave a] with _ hf hr hw p hp
    intro x hx
    exact congrArg₂ (· - ·) (a.F_wave (hf p hp) (hr p hp).1 (hw p hp) hx).symm
      (a.F₀ (hf p hp) (hr p hp).1 hx).symm
  | true =>
    refine (h.medium.highD a h.pair i).congr hu hs ?_
    filter_upwards [h.medium.motion.fit, h.pair.proper, h.range,
      h.medium.wave a, h.medium.dwave a h.pair] with _ hf hv hr hw hd p hp
    have hf := hf p hp
    have hv := (hv p hp).fit i
    have hr := hr p hp
    intro x hx
    have e := a.dF_wave hf hr.1 (hw p hp) hv (hr.2 i) (hd p hp i) ((S p).q i) hx
    have k := congrArg₂ (· - ·) e.symm
      (a.dF₀ (p := (S p).r.l.pages) (dp := ((S p).dr i).l.pages) hf hr.1 hv (hr.2 i)
        ((S p).q i) hx).symm
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right] at k
    exact k

end

variable [Capsule.ForwardAPI]

lemma soft :
    (B.soft z (pitch θ τ) B.sector).family .base 1 U
      (fun p => ((S p).mean τ i, (S p).shadow τ i)) := by
  have e : JointPure .base U B.S (fare B.P z) (pitch θ τ)
      (fun p => ((S p).mean τ i - (S p).shadow τ i) ∘ B.X) := by
    apply ((h.diff ha hz i).add (h.slow ha hz i)).congr h.medium.ready.region.open_
      ha.sector_valid.wvalid
    exact .of_forall fun _ _ _ _ => (sub_add_sub_cancel ..).symm
  rw [soft_family]
  simp only [one_mul]
  exact ⟨h.mean ha hz i, h.shadow ha hz i, e.band,
    e.lower.mono fun he p hp _ hx => sub_eq_zero.mp (he p hp hx)⟩

end Concert

end Board

/-- Full sounding of the residual. -/
abbrev Timbre := Duo Soft × Duo Scalar × Duo Carrier

namespace Folio

def timbre (S : Folio θ) (τ : Bool) : Timbre :=
  (fun i => (S.mean τ i, S.shadow τ i), S.phase τ, S.wave τ)

end Folio

namespace Board

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (B : Board θ)

/-- The exceptional gains in all parts of a residual family. -/
structure Broadcast (z : Hy ℂ) (U : Set P) (d : ℝ) (a : Hy (P → Timbre)) : Prop where
  soft : (B.softPair z d B.sector).family .base 1 U (fun p => (a p).1)
  mean (i) : B.Sound .base 1 z U 0 (fun p => ((a p).1 i).1)
  phase (i) : B.RaySound .base 1 z U 12 B.phaseShine (fun p => (a p).2.1 i)
  wave (i) : B.SoundA .base 1 z U B.waveShine (fun p => (a p).2.2 i)
  echo_phase : Ev (∀ p ∈ U, Repeats z (tx B.P 0) (B.rays 12) (a p).2.1)
  echo_wave : Ev (∀ p ∈ U, Repeats z (tx B.P 0, 0) (padded B.E) (a p).2.2)

abbrev Solo (z : ℂ) (U : Set P) (d : ℝ) (a : P → Timbre) := B.Broadcast z U d a

variable {B} {z : Hy ℂ} {U : Set P} {τ : Bool}

section

variable [Cusp.Engine] {S : Hy (P → Folio θ)}

theorem Concert.broadcast [FiniteDimensional ℝ P] [Reduced.ReducedAPI] [Capsule.ForwardAPI]
    (h : B.Concert z U S) (ha : B.Boxoffice) (hz : Ev (τ = false → z = 1)) :
    B.Broadcast z U (pitch θ τ) (fun p => (S p).timbre τ) := by
  have hz' : τ = false → Ev (z = 1) := fun ht => hz.mono fun h => h ht
  refine ⟨⟨fun i => h.soft ha hz' i, ?_⟩, ?_, fun i => h.phase ha hz' i,
    fun i => h.wave ha hz' i, ?_, ?_⟩
  · filter_upwards [h.legal, hz] with _ hg ht p hp
    exact ⟨(hg p hp).mean ht, fun x _ => (hg p hp).shadow ht x trivial⟩
  · intro i
    constructor
    · intro p hp x hx
      simpa only [one_mul] using! h.mean ha hz' i p hp x hx
    · intro p hp x hx
      simpa only [focus_x, fee_X, feeBand, Real.rpow_zero, mul_one, one_mul] using!
        (h.focus ha hp hx).mean i hz'
  · filter_upwards [h.legal, hz] with _ hg ht p hp x hx
    exact (hg p hp).phase ht x hx.1
  · filter_upwards [h.legal, hz] with _ hg ht p hp using (hg p hp).wave ht

end

lemma aj_cd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → F} {p : P} {w : Hy ℝ}
    (h : AllJetAt .base w f p) : ContDiffAt ℝ ∞ f p :=
  contDiffAt_infty.mpr fun k => ev_const.mp (h k).cd

open Engine.Rig

private lemma gate_congr {k : ℕ} {g f : ℝ → ℝ → Ten ℝ}
    (h : Gated k f) (he : g =ᶠ[𝓝 0] f) : Gated k g := by
  obtain ⟨E,I,J,K,V,F,m,z,hc,hg,ht⟩ := h
  refine ⟨E,I,J,K,V,F,m,z,hc,hg,?_⟩
  filter_upwards [ht,he] with y hy he
  rwa [he]

/-- Finite-ray families of bounded trigonometric degree have a finite gate
for their oscillatory residual. -/
lemma Concert.shape [Cusp.Engine] [Reduced.ReducedAPI]
    {S : ℝ → Folio θ} {U : Set ℝ} {z : ℂ}
    (h : B.Concert z U S) (ha : B.Boxoffice) (hz : τ = false → z = 1)
    (h0 : 0 ∈ U) (i : Bool)
    {k : ℕ} (hk : ∀ᶠ y in 𝓝 0, (S y).Degree B (some k))
    {x : Sp} (hx : x ∈ B.E) (hq : (S 0).Quiet i x) :
    Shape k (fun y t => (S y).wave τ i (x,t)) := by
  obtain ⟨ℓ,he,rfl⟩ := exists_uses hx
  have c : B.Camera z U S 0 ℓ :=
    ⟨h, ha.toAxle, .of_forall h0, .of_forall he⟩
  have hl : ∀ᶠ y in 𝓝 0, (S y).Lit i (some k) ℓ.x := by
    filter_upwards [hk,h.medium.motion.isOpen.eventually_mem h0] with y hy hu
    exact (ev_const.mp h.legal _ hu).lit_degree hy i hx
  constructor
  · intro t
    have w := h.wave ha (fun h => .of_forall (hz h)) i
    have j := aj_cd (w.uses (.of_forall h0) (.of_forall he) t)
    exact j.comp ((0:ℝ),t) (f := fun y => (y.1, ℓ.dot, y.2))
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  · filter_upwards [hl] with y hy
    simp only [hy.wave]
    exact hy.proper.mean_wave τ
  · have g := Spin.Gauge.gate (p := fun y => (y,ℓ.dot)) (c.gauge i)
      (contDiffAt_id.prodMk contDiffAt_const)
      (hl.mono fun _ h => h.proper) hq.v τ
    exact gate_congr g (hl.mono fun _ h => funext (h.wave τ))

end Board
namespace Board

open Engine
variable {B : Board θ}

variable (B)

/-! ## Defect outputs -/

open Classical in
def dropAt (x : Sp) : ℝ :=
  if x ∈ B.band then (B.focus (B.unX x)).r else 1

lemma Axle.dropAt {B : Board θ} (h : B.Axle) {ℓ} (he : B.Uses ℓ) : B.dropAt ℓ.x = ℓ.r := by
  rw [Board.dropAt]
  rcases he with (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · rw [Lens.flat_x, ite_eq_right hx.2]
    rfl
  rw [focus_x, ite_eq_left (show B.X y ∈ B.band from ⟨_, hy, rfl⟩), h.unX_X]

def weight (z : ℂ) : Weight where
  mean := B.fee z
  phase x := B.fee z x * B.dropAt x ^ B.phaseShine
  wave y := B.fee z y.1 * B.dropAt y.1 ^ B.waveShine

def closeView (f : GlobalK.View) : GlobalK.View :=
  (B.E.indicator f.1, (B.rays 10).indicator f.2.1, (padded B.E).indicator f.2.2)

def render (d : Defect) : GlobalK.View :=
  let f : TenField := fun x => circleMean (fun t => d.1 (x, t))
  B.closeView (f, d.2, d.1 - f ∘ Prod.fst)

def views (τ : Bool) (S : Folio θ) : Output :=
  fun i => B.render (S.front τ i)

section
variable (τ : Bool) (S : Folio θ) (i : Bool)

lemma views_mean {x} (hx : x ∈ B.E) :
    (B.views τ S i).1 x = S.mean τ i x := Set.indicator_of_mem hx _

lemma views_phase {x} (hx : x ∈ B.rays 10) :
    (B.views τ S i).2.1 x = S.phase τ i x := Set.indicator_of_mem hx _

lemma views_wave {x} (hx : x ∈ B.E) (t) :
    (B.views τ S i).2.2 (x, t) = S.wave τ i (x, t) :=
  Set.indicator_of_mem (show (x, t) ∈ padded B.E from hx) _

lemma views_sum {x} (hx : x ∈ B.E) (t) :
    (B.views τ S i).1 x + (B.views τ S i).2.2 (x, t) = (S.front τ i).1 (x, t) := by
  rw [views_mean _ _ _ _ hx, views_wave _ _ _ _ hx]
  exact add_sub_cancel _ _

end

def hears (a : Timbre) : Output :=
  fun i => B.closeView ((a.1 i).1, a.2.1 i, a.2.2 i)

lemma views_eq (τ : Bool) (S : Folio θ) : B.views τ S = B.hears (S.timbre τ) :=
  rfl

lemma rays_twelve : B.rays 10 ⊆ B.rays 12 :=
  fun _ h => ⟨h.1,h.2.1,h.2.2.trans (by norm_num)⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma at_second {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v w : Hy ℝ} {p : Hy P} {x : Hy X} {f : Hy (P × X → F)}
    (h : AllJetAt .base v f (p,x)) (hw : Ev (v = w)) :
    AllJetAt .base w (fun q => f (q,x)) p :=
  (h.comp_centered (x := p) (f := fun q => (q,x))
    (Ride.centered_id.prodMk (by simp; exact .zero))).mono (.of_ev_eq hw)

private lemma in_bounds {X F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : Set X) {v : Hy ℝ} {p : Hy P} {x : Hy X} {f : Hy (P → X → F)}
    (h : Ev (x ∈ D) → AllJetAt .base v (fun q => f q x) p) :
    AllJetAt .base v (fun q => D.indicator (f q) x) p := by
  rcases ultra.eventually_or.1 (show Ev (x ∈ D ∨ _) from Eventually.of_forall fun _ => em _) with hx | hx
  · exact (h hx).congr (hx.mono fun _ h => .of_forall fun _ => Set.indicator_of_mem h _)
  exact AllJetAt.zero.congr (hx.mono fun _ h => .of_forall fun _ => Set.indicator_of_notMem h _)

variable {B} {z : Hy ℂ} {U : Set P} {d : ℝ} {a : Hy (P → Timbre)}

namespace Broadcast

variable (h : B.Broadcast z U d a) (ha : B.Axle) (i : Bool)
  {p : Hy P} (hp : Ev (p ∈ U))
include h hp

lemma hears_mean (x : Hy Sp) :
    AllJetAt .base ((B.weight z).mean x) (fun q => (B.hears (a q) i).1 x) p := by
  apply in_bounds B.E
  intro hx
  obtain ⟨ℓ,he,ek⟩ := exists_lens hx
  refine (at_second ((h.mean i).uses hp he) ?_).congr ?_
  · exact ek.mono fun e => by simp [weight, e]
  exact ek.mono fun e => .of_forall fun _ => congrArg _ e.symm

include ha

lemma hears_phase (x : Hy Sp) :
    AllJetAt .base ((B.weight z).phase x) (fun q => (B.hears (a q) i).2.1 x) p := by
  apply in_bounds (B.rays 10)
  intro hx
  obtain ⟨ℓ,he,ek⟩ := exists_lens (hx.mono fun h => h.1)
  have hr : Ev (ℓ.x ∈ B.rays 12) :=
    (hx.and ek).mono fun ⟨h,e⟩ => e.symm ▸ B.rays_twelve h
  refine (at_second ((h.phase i).uses hp he hr) ?_).congr ?_
  · exact (he.and ek).mono fun ⟨h,e⟩ => by simp [weight, ← e, ha.dropAt h]
  exact ek.mono fun e => .of_forall fun _ => congrArg _ e.symm

lemma hears_wave (x : Hy Pad) :
    AllJetAt .base ((B.weight z).wave x) (fun q => (B.hears (a q) i).2.2 x) p := by
  apply in_bounds (padded B.E)
  intro hx
  obtain ⟨ℓ,he,ek⟩ := exists_lens (show Ev (x.1 ∈ B.E) from hx)
  refine (at_second ((h.wave i).uses hp he x.2) ?_).congr ?_
  · exact (he.and ek).mono fun ⟨h,e⟩ => by simp [weight, ← e, ha.dropAt h]
  exact ek.mono fun e => .of_forall fun _ => congrArg _ (Prod.ext e.symm rfl)

end Broadcast

lemma Broadcast.hears_output (ha : B.Axle)
    (h : B.Broadcast z (Metric.ball 0 1) d a)
    (hl : Ev (B.Solo z (Metric.ball 0 1) d a)) :
    Rig.SmoothOutput (B.weight z) (fun p => B.hears (a p)) where
  smooth := by
    filter_upwards [hl] with _ h p hp i
    exact ⟨fun x => aj_cd (h.hears_mean i (.of_forall hp) x),
      fun x => aj_cd (h.hears_phase ha i (.of_forall hp) x),
      fun x => aj_cd (h.hears_wave ha i (.of_forall hp) x)⟩
  mean i x _ hp := h.hears_mean i hp x
  phase i x _ hp := h.hears_phase ha i hp x
  wave i x _ hp := h.hears_wave ha i hp x

lemma zero_shape (k : ℕ) : Rig.Shape k 0 where
  smooth _ := contDiffAt_const
  mean := .of_forall fun _ => circleMean_zero
  gated := ⟨ℝ, inferInstance, inferInstance, inferInstance, 0, 0, 0, 0,
    contDiffAt_const, fun _ => ⟨rfl, contDiffAt_const⟩,
    .of_forall fun _ => ⟨.zero, fun _ => (zero_add _).symm⟩⟩

lemma Concert.views_shape [Cusp.Engine] [Reduced.ReducedAPI]
    {S : ℝ → Folio θ} {U : Set ℝ} {z : ℂ} {τ : Bool}
    (h : B.Concert z U S) (ha : B.Boxoffice) (hz : τ = false → z = 1)
    (h0 : 0 ∈ U) (i : Bool)
    {k : ℕ} (hk : ∀ᶠ y in 𝓝 0, (S y).Degree B (some k))
    (hq : ∀ x ∈ B.E, (S 0).Quiet i x) (x) :
    Rig.Shape k (fun y t => (B.views τ (S y) i).2.2 (x,t)) := by
  by_cases hx : x ∈ B.E
  · simp only [B.views_wave _ _ _ hx]
    exact h.shape ha hz h0 i hk hx (hq _ hx)
  have hw (y t) : (B.views τ (S y) i).2.2 (x,t) = 0 :=
    Set.indicator_of_notMem (show (x,t) ∉ padded B.E from hx) _
  simp only [hw]
  exact zero_shape k

end Board

/-! ## Differentiating the sounding -/

namespace Board

variable {B : Board θ} {z : Hy ℂ} {U : Set ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : Hy ℝ}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f g : Hy (ℝ × X → E)} {w v : Hy ℝ} {x : Hy X}

private lemma aj_near (h : AllJetAt .base w f (p,x)) :
    Ev (∀ᶠ y in 𝓝 (p,x), HasDerivAt (fun t => f (t,y.2)) (fderiv ℝ f y (1,0)) y.1) := by
  filter_upwards [(h 1).cd] with _ hc
  filter_upwards [hc.eventually (by decide)] with y hy
  exact (hy.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt (f := fun t => (t,y.2))
    y.1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ y.2))

private lemma aj_diff (h : AllJetAt .base w f (p,x)) :
    Ev (DifferentiableAt ℝ (fun t => f (t,x)) p) :=
  (aj_near h).mono fun h => h.self_of_nhds.differentiableAt

private lemma aj_deriv (h : AllJetAt .base w f (p,x)) :
    AllJetAt .base w (fun y => deriv (fun t => f (t,y.2)) y.1) (p,x) := by
  have hj := h.fderiv.clm_apply_const (c := (1,0)) (.const _)
  simp only [one_mul] at hj
  exact hj.congr ((aj_near h).mono fun h => h.mono fun _ h => h.deriv)

private lemma aj_dsub
    (h : AllJetAt .base w (fun y => f y - g y) (p,x))
    (hf : AllJetAt .base v f (p,x)) :
    AllJetAt .base w
      (fun y => deriv (fun t => f (t,y.2)) y.1 - deriv (fun t => g (t,y.2)) y.1) (p,x) := by
  refine (aj_deriv h).congr ?_
  filter_upwards [aj_near h, aj_near hf] with _ hd h
  filter_upwards [hd,h] with y hd h
  have hg : DifferentiableAt ℝ (fun t => g (t,y.2)) y.1 := by
    simpa only [sub_sub_cancel] using h.differentiableAt.fun_sub hd.differentiableAt
  exact (deriv_sub h.differentiableAt hg).symm

end

private lemma repeat_deriv {X : Type} [Add X] {v : X} {D : Set X}
    {f : Hy (ℝ → Duo (X → E))} (hu : IsOpen U)
    (he : Ev (∀ p ∈ U, Repeats z v D (f p)))
    (hc : ∀ (i : Bool) (p : Hy ℝ), Ev (p ∈ U) → ∀ x : Hy X, Ev (x ∈ D) →
      Ev (DifferentiableAt ℝ (fun t => f t i x) p)) :
    Ev (∀ p ∈ U, Repeats z v D (fun i x => deriv (fun t => f t i x) p)) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [hp, hx, he, hc false p hp x hx, hc true p hp x hx] with _ hp hx he hf ht
  have k := turns_fderiv (f := fun i t => f t i x) (g := fun i t => f t i (x+v))
    ((hu.eventually_mem hp).mono fun _ h => he _ h x hx)
    (fun i => by cases i <;> assumption)
  exact k.clm (ContinuousLinearMap.apply ℝ E 1)

variable {d : ℝ}

lemma Sound.par_diff {f : Hy (ℝ → Sp → E)} (h : B.Sound .base 1 z U d f)
    (hp : Ev (p ∈ U)) {x : Hy Sp} (hx : Ev (x ∈ B.E)) :
    Ev (DifferentiableAt ℝ (fun t => f t x) p) := by
  obtain ⟨ℓ,he,ek⟩ := exists_lens hx
  filter_upwards [ek, aj_diff (h.uses hp he)] with _ e hc
  rwa [← e]

lemma RaySound.par_diff {w : ℝ} {f : Hy (ℝ → Sp → E)} (h : B.RaySound .base 1 z U w d f)
    (hp : Ev (p ∈ U)) {x : Hy Sp} (hx : Ev (x ∈ B.rays w)) :
    Ev (DifferentiableAt ℝ (fun t => f t x) p) := by
  obtain ⟨ℓ,he,ek⟩ := exists_lens (hx.mono fun h => h.1)
  have hr : Ev (ℓ.x ∈ B.rays w) :=
    (hx.and ek).mono fun ⟨h,e⟩ => e.symm ▸ h
  filter_upwards [ek, aj_diff (h.uses hp he hr)] with _ e hc
  rwa [← e]

lemma SoundA.par_diff {f : Hy (ℝ → Pad → E)} (h : B.SoundA .base 1 z U d f)
    (hp : Ev (p ∈ U)) {x : Hy Pad} (hx : Ev (x ∈ padded B.E)) :
    Ev (DifferentiableAt ℝ (fun t => f t x) p) := by
  obtain ⟨ℓ,he,ek⟩ := exists_lens (show Ev (x.1 ∈ B.E) from hx)
  filter_upwards [ek, aj_diff (h.uses hp he x.2)] with _ e hc
  rwa [show x = (ℓ.x,x.2) from Prod.ext e.symm rfl]

end

def rise (a : ℝ → Timbre) (p : ℝ) : Timbre :=
  (fun i =>
    (fun x => deriv (fun t => ((a t).1 i).1 x) p,
     fun x => deriv (fun t => ((a t).1 i).2 x) p),
   fun i x => deriv (fun t => (a t).2.1 i x) p,
   fun i x => deriv (fun t => (a t).2.2 i x) p)

variable {a : Hy (ℝ → Timbre)} {d : ℝ}

theorem Broadcast.deriv (h : B.Broadcast z U d a) (hu : IsOpen U) :
    B.Broadcast z U d (rise a) where
  soft := by
    have hf i := (B.soft_family.mp (h.soft.1 i))
    constructor
    · intro i
      obtain ⟨f,g,r,l⟩ := hf i
      refine (B.soft_family (f := fun p => (rise a p).1 i)).mpr ?_
      refine ⟨fun _ hp _ hx => aj_deriv (f _ hp _ hx),
        fun _ hp _ hx => aj_deriv (g _ hp _ hx), ?_, ?_⟩
      · intro p hp x hx
        exact aj_dsub (r p hp x hx) ((h.mean i).band p hp x hx)
      · filter_upwards [l] with _ l p hp x hx
        exact EventuallyEq.deriv_eq ((hu.eventually_mem hp).mono fun _ h => l _ h hx)
    · have m := repeat_deriv hu (h.soft.2.mono fun h p hp => (h p hp).1)
        (fun i _ hp _ hx => (h.mean i).par_diff hp hx)
      have s := repeat_deriv hu (h.soft.2.mono fun h p hp => (h p hp).2)
        (fun i _ hp _ hx => aj_diff ((hf i).2.1 _ hp _ hx))
      filter_upwards [m,s] with _ m s p hp using ⟨m p hp,s p hp⟩
  mean i :=
    ⟨fun _ hp _ hx => aj_deriv ((h.mean i).flat _ hp _ hx),
     fun _ hp _ hx => aj_deriv ((h.mean i).band _ hp _ hx)⟩
  phase i :=
    ⟨fun _ hp _ hx => aj_deriv ((h.phase i).flat _ hp _ hx),
     fun _ hp _ hx hr => aj_deriv ((h.phase i).band _ hp _ hx hr)⟩
  wave i :=
    ⟨fun _ hp _ hx t => aj_deriv ((h.wave i).flat _ hp _ hx t),
     fun _ hp _ hx t => aj_deriv ((h.wave i).band _ hp _ hx t)⟩
  echo_phase := repeat_deriv hu h.echo_phase (fun i _ hp _ => (h.phase i).par_diff hp)
  echo_wave := repeat_deriv hu h.echo_wave (fun i _ hp _ => (h.wave i).par_diff hp)

open Engine

def riff (n : ℕ) (a : ℝ → Timbre) (p : ℝ) : Timbre :=
  (fun i =>
    (fun x => iteratedDeriv n (fun t => ((a t).1 i).1 x) p,
     fun x => iteratedDeriv n (fun t => ((a t).1 i).2 x) p),
   fun i x => iteratedDeriv n (fun t => (a t).2.1 i x) p,
   fun i x => iteratedDeriv n (fun t => (a t).2.2 i x) p)

lemma riff_zero (a : ℝ → Timbre) : riff 0 a = a := by
  funext p
  simp only [riff, iteratedDeriv_zero]

lemma riff_succ (n : ℕ) (a : ℝ → Timbre) : riff (n+1) a = rise (riff n a) := by
  funext p
  simp only [rise, riff, iteratedDeriv_succ]

lemma Broadcast.riff (h : B.Broadcast z U d a) (hu : IsOpen U) (n) :
    B.Broadcast z U d (riff n a) := by
  induction n with
  | zero => simpa only [riff_zero]
  | succ n ih => simpa only [riff_succ] using ih.deriv hu

private lemma ind_iter {X R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (n : ℕ) (S : Set X) (a : ℝ → X → R) :
    S.indicator (fun x => iteratedDeriv n (fun t => a t x) 0) =
      (fun x => iteratedDeriv n (fun t => S.indicator (a t) x) 0) := by
  funext x
  by_cases hx : x ∈ S
  · simp [hx]
  · simp [hx]

lemma hears_riff (B : Board θ) (a : ℝ → Timbre) (n) :
    B.hears (riff n a 0) = Rig.ydiff n (fun p => B.hears (a p)) := by
  funext i
  exact Prod.ext (ind_iter _ _ _) (Prod.ext (ind_iter _ _ _) (ind_iter _ _ _))

private lemma ind_mul {X R : Type} [AddCommGroup R] [Module ℝ R]
    (S : Set X) (c : ℝ) (f : X → R) : S.indicator (c • f) = c • S.indicator f := by
  funext x
  by_cases hx : x ∈ S <;> simp [hx]

lemma hears_smul (B : Board θ) (c : ℝ) (a : Timbre) :
    B.hears (c • a) = c • B.hears a := by
  funext i
  exact Prod.ext (ind_mul _ _ _) (Prod.ext (ind_mul _ _ _) (ind_mul _ _ _))

def pageScreen (B : Board θ) (z : Hy ℂ) (d : ℝ) : Screen Timbre :=
  (B.softPair z d B.sector).prod ((B.phaseScreen z).prod (B.waveScreen z))

lemma pageScreen_valid (B : Board θ) (z : Hy ℂ) (d : ℝ) : (B.pageScreen z d).Valid :=
  .prod (B.softPair_valid ..) (.prod (B.phaseScreen_valid z) (B.waveScreen_valid z))

lemma Broadcast.page (h : B.Broadcast z U d a) :
    (B.pageScreen z d).family .base 1 U a :=
  ⟨h.soft,
   ⟨fun i => rayScore_family.mpr (h.phase i), h.echo_phase⟩,
   ⟨fun i => scoreA_family.mpr (h.wave i), h.echo_wave⟩⟩

abbrev BroadcastPage (B : Board θ) (z : ℂ) (U : Set ℝ) (d : ℝ) (a : ℝ → Timbre) :=
  (B.pageScreen z d).family .base 1 U a

structure Encore (B : Board θ) (z : Hy ℂ) (U : Set ℝ) (d : ℝ) (a : Hy (ℝ → Timbre)) : Prop where
  hi : B.Broadcast z U d a
  lo : Ev (B.Solo z U d a)
  sharp {w : ℝ} : 0 < w → Ev (∀ p ∈ U, ∀ i, B.BeamLit w ((a p).2.2 i))

lemma Encore.page (h : B.Encore z U d a) :
    (B.pageScreen z d).FamilyOk .base 1 U a := by
  have k : Ev (B.BroadcastPage z U d a) := h.lo.mono fun h => h.page
  exact ⟨h.hi.page, k⟩

lemma Encore.riff (h : B.Encore z U d a) (hu : IsOpen U) (n : ℕ) :
    B.Encore z U d (riff n a) where
  hi := h.hi.riff hu n
  lo := h.lo.mono fun h => h.riff hu n
  sharp hw := by
    filter_upwards [h.sharp hw] with _ hs p hp i x hx hr t
    have e : (fun q => (a q).2.2 i (x,t)) =ᶠ[𝓝 p] 0 :=
      (hu.eventually_mem hp).mono fun _ h => hs _ h i x hx hr t
    simp [Board.riff, e.iteratedDeriv_eq]

structure SheetMusic (B : Board θ) (z : Hy ℂ) (d : ℝ) (n : ℕ)
    (S : Hy Output) (T : Hy Timbre) : Prop where
  eq : Ev (S = B.hears T)
  mean : (B.softPair z d B.sector).Ok B.ω.sub 1 T.1
  low : n = 2 → (B.softPair z d B.sector).Ok B.ω.slim 1 T.1
  phase : B.PhaseSource z T.2.1
  wave : B.WaveSource z n T.2.2

lemma hears_mean_at (B : Board θ) (a : Timbre) (i) {x} (hx : x ∈ B.E) :
    (B.hears a i).1 x = (a.1 i).1 x := Set.indicator_of_mem hx _

lemma hears_phase_at (B : Board θ) (a : Timbre) (i) {x} (hx : x ∈ B.rays 10) :
    (B.hears a i).2.1 x = a.2.1 i x := Set.indicator_of_mem hx _

lemma hears_wave_at (B : Board θ) (a : Timbre) (i) {x} (hx : x ∈ B.E) (t) :
    (B.hears a i).2.2 (x,t) = a.2.2 i (x,t) :=
  Set.indicator_of_mem (show (x,t) ∈ padded B.E from hx) _

theorem Encore.sheet_music (h : B.Encore z U d a) (hu : IsOpen U) (h0 : 0 ∈ U)
    {n : ℕ} {c : Hy ℝ} (hc : c ≲[B.ω.sub] 1) (hl : n = 2 → c ≲[B.ω.slim] 1)
    {S : Hy Output}
    (he : Ev (S = c • Rig.ydiff n (fun p => B.hears (a p))))
    (hm : ∃ k, Ev (∀ i x, Musical k n (fun t => (S i).2.2 (x,t)))) :
    ∃ T, B.SheetMusic z d n S T := by
  let T : Hy Timbre := c • Board.riff n a 0
  have e : Ev (S = B.hears T) := by simpa only [T, hears_smul, hears_riff] using he
  have v := B.pageScreen_valid z d
  have j := h.riff hu n
  have ok {β} (hb : c ≲[β] 1) : (B.pageScreen z d).Ok β 1 T :=
    v.smul_one (v.mono (v.slice j.page (.of_forall h0)) (Budget.base_le _) .rfl) hb
  simp only [pageScreen, Screen.ok_prod] at ok
  obtain ⟨m,p,w⟩ := ok hc
  refine ⟨T,e,m,fun hh => (ok (hl hh)).1,p,w,?_,?_⟩
  · obtain ⟨k,hk⟩ := hm
    refine ⟨k,?_⟩
    filter_upwards [e,hk] with _ e hk i x hx
    simpa only [e, B.hears_wave_at _ _ hx] using hk i x
  · intro b hb
    filter_upwards [j.sharp hb] with _ hs i x hx hr t
    exact smul_eq_zero_of_right (c : ℝ) (hs _ h0 i x hx hr t)

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
