module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.InsideBalcony
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideAccent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.PlateauScreen
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.After
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Process
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Reading profiles after saturation

See the mixer and balcony for playing small families and for
structural agreement with overlap encoding. Here we collect
consequences for the families we'll be interested in **after** recursion:

* Data for a recording are a rehearsal with improved rates in its fast
  components. This can be used either for decoding a family (with dummy
  variation) or decoding a family with a response to a linear problem.
* We show how to get the rates through into the estimates on the
  decoded waves by rescaling **only the fast parts** in such a family;
  this is an exact operation when viewed on film.
* Accordingly, the profiles meet even the tighter requirements of
  `Roll`. And get the listening data for later processing.
* Get overlap confirmations from the balcony.
* `Playback` and WKB defects. At value level we have tests from recursion.
  Recover vanishing in profile estimates (`Pale`) using carousel
  interpolation, including to full wave exponent; this also gives the
  extra accuracy for the angular derivative. Phase: it's helpful to do a
  smooth cutoff tuned to the ray bundle.
* `Session`, `Dub`: rates input gets us this whole analysis,
  and the leading term conclusions of `Accent`.
* Applying these results to `Tour`: see `Recording`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Metric Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK

section
open scoped VacuumCollapse.Extensions.Matrix

variable {θ : Turf} {B : Board θ}

-- Tools for scaling sound estimates.

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {β : Budget} {a c : Hy ℝ} {z : Hy ℂ} {U : Set X} {d : ℝ}

lemma record_scaled {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Hy X} {y : Hy Y} {w : Hy ℝ} {f g : Hy (X × Y → R)}
    (h : AllJetAt .base (1 * w) f (p, y))
    (hc : c ≲[β] a) (hu : IsOpen U) (hp : Ev (p ∈ U))
    (he : Ev (∀ q ∈ U, ∀ u, g (q, u) = c • f (q, u))) :
    AllJetAt β (a * w) g (p, y) := by
  simp only [one_mul] at h
  apply ((h.mono_budget β.base_le).const_smul hc).congr
  filter_upwards [hp, he] with _ hp he
  exact (continuous_fst.continuousAt.eventually (hu.eventually_mem hp)).mono
    fun v hv => he _ hv _

lemma Sound.record {f g : Hy (X → Sp → R)}
    (h : B.Sound .base 1 z U d f) (hc : c ≲[β] a) (hu : IsOpen U)
    (he : Ev (∀ p ∈ U, g p = c • f p)) :
    B.Sound β a z U d g where
  flat _ hp _ hx := record_scaled (h.flat _ hp _ hx) hc hu hp (by
    filter_upwards [he] with _ h q hq u
    exact congrFun (h q hq) u)
  band _ hp _ hx := record_scaled (h.band _ hp _ hx) hc hu hp (by
    filter_upwards [he] with _ h q hq u
    exact congrFun (h q hq) _)

lemma SoundA.record {f g : Hy (X → Pad → R)}
    (h : B.SoundA .base 1 z U d f) (hc : c ≲[β] a) (hu : IsOpen U)
    (he : Ev (∀ p ∈ U, g p = c • f p)) :
    B.SoundA β a z U d g where
  flat _ hp _ hx _ := record_scaled (h.flat _ hp _ hx _) hc hu hp (by
    filter_upwards [he] with _ h q hq u
    exact congrFun (h q hq) u)
  band _ hp _ hx _ := record_scaled (h.band _ hp _ hx _) hc hu hp (by
    filter_upwards [he] with _ h q hq u
    exact congrFun (h q hq) _)

lemma Sound.record_sub {f g : Hy (X → Sp → R)}
    (h : B.Sound β a z U d f) (k : B.Sound β a z U d g) :
    B.Sound β a z U d (fun p => f p - g p) where
  flat _ hp _ hx := (h.flat _ hp _ hx).sub (k.flat _ hp _ hx)
  band _ hp _ hx := (h.band _ hp _ hx).sub (k.band _ hp _ hx)

end

-- Scaling identities at fixed slow profile.

section

variable {l : Lilt θ} (h : B.Fitted l)
variable (dl : Lilt θ) (φ : Scalar) (f g : FlashRaw B.count)
variable {c : ℝ} (hc : c ≠ 0)
include h hc

lemma scale_film_amp :
    (B.reveal φ l f).amp ∘ l.YA = c • ((B.reveal φ l (c⁻¹ • f)).amp ∘ l.YA) := by
  rw [h.reveal_amp, h.reveal_amp]
  change _ = c • B.carrierFilm l (c⁻¹ • f.2)
  rw [map_smul, smul_inv_smul₀ hc]

lemma scale_film_phase :
    (B.reveal φ l f).φ ∘ l.Y - φ =
      c • ((B.reveal φ l (c⁻¹ • f)).φ ∘ l.Y - (B.reveal φ l 0).φ ∘ l.Y) := by
  rw [h.reveal_phase, h.reveal_phase, h.reveal_phase]
  change _ = c • ((φ + (c⁻¹ • f.1.1)) - (φ + 0))
  rw [add_zero, add_sub_cancel_left, add_sub_cancel_left, smul_inv_smul₀ hc]

lemma scale_film_damp :
    l.followA dl (B.reveal φ l f).amp (B.dReveal φ l dl f g).amp =
      c • l.followA dl (B.reveal φ l (c⁻¹ • f)).amp
        (B.dReveal φ l dl (c⁻¹ • f) (c⁻¹ • g)).amp := by
  rw [h.dReveal_amp, h.dReveal_amp]
  have t : B.dCarrierFilm l dl (c⁻¹ • f).2 (c⁻¹ • g).2 = c⁻¹ • B.dCarrierFilm l dl f.2 g.2 :=
    (B.dCarrierFilm_pair_linear l dl).map_smul c⁻¹ (f.2, g.2)
  rw [t, smul_inv_smul₀ hc]

lemma scale_film_dphase :
    l.follow dl (B.reveal φ l f).φ (B.dReveal φ l dl f g).φ =
      c • l.follow dl (B.reveal φ l (c⁻¹ • f)).φ
        (B.dReveal φ l dl (c⁻¹ • f) (c⁻¹ • g)).φ := by
  rw [h.dReveal_phase, h.dReveal_phase]
  exact (smul_inv_smul₀ hc g.1.1).symm

end

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (B) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates B.nCols)

structure Speed (x : Hy (X → B.Ink)) (v : Hy (X → Duo B.Ink)) (c : Hy ℝ) : Prop where
  pos : Ev (0 < c)
  small : c ≺ 1
  pace : c ≲[B.ω.slim] B.ω.a
  fast : (B.fastSource .straight).FamilyOk .base c (ball 0 6) (fun q _ => (x q).2)
  variation : (B.fastSource m).FamilyOk .base c (ball 0 6) (fun q i => (v q i).2)

/-- Data at final rates. -/
structure Recordable (x : Hy (X → B.Ink)) (v : Hy (X → Duo B.Ink)) : Prop where
  base : ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧
    (B.slowSource .straight).FamilyOk .base ε (ball 0 6) (fun q _ => (x q).1)
  tangent : (B.slowSource m).FamilyOk .base 1 (ball 0 6) (fun q i => (v q i).1)
  speed : ∃ c : Hy ℝ, B.Speed m x v c
  credit : (Credit.test B.nCols).FamilyOk .base 1 (ball 0 6) (fun q => (v q false).3)

structure Recording [Tracks] [Cusp.Engine] (x : Hy (X → B.Ink)) (v : Hy (X → Duo B.Ink)) : Prop where
  seat : B.Seating φ
  amp : B.Amplifier o φ m L
  cheap : Cheap (P := X) L 6 (fun _ => B.ω.a ^ 4)
  data : B.Recordable m x v

def Ink.volume (c : ℝ) (x : B.Ink) : B.Ink :=
  .mk x.1 (c • x.2) x.3

def Ink.hush (x : B.Ink) : B.Ink := .mk x.1 0 x.3

variable {B o φ m L} {x : Hy (X → B.Ink)} {v : Hy (X → Duo B.Ink)}

namespace Recordable

variable (h : B.Recordable m x v)
include h

lemma rehearsal : B.Rehearsal m 6 x v := by
  obtain ⟨c, r⟩ := h.speed
  refine ⟨h.base, h.tangent, ?_, ?_, h.credit⟩
  · exact (B.fast_valid _).fmono r.fast le_rfl (Budget.base.of_bound r.small.bound)
  · exact (B.fast_valid _).fmono r.variation le_rfl (Budget.base.of_bound r.small.bound)

lemma hush :
    B.Rehearsal m 6 (fun q => Ink.hush B (x q)) (fun q i => Ink.hush B (v q i)) :=
  ⟨h.base, h.tangent, (B.fast_valid _).fzero, (B.fast_valid _).fzero, h.credit⟩

/-- Turn up the volume! This lets us use decoding as usual, at scale 1,
then recover estimates at scale `a` for wave data (and their variations).
By the identities above. -/
lemma loud {c : Hy ℝ} (r : B.Speed m x v c) :
    B.Rehearsal m 6 (fun q => Ink.volume B c⁻¹ (x q)) (fun q i => Ink.volume B c⁻¹ (v q i)) := by
  have t : c⁻¹ * c ≲[Budget.base] 1 :=
    .of_ev_eq (r.pos.mono fun a => inv_mul_cancel₀ a.ne')
  have u : c⁻¹ ≲[Budget.base] c⁻¹ := .refl _
  refine ⟨h.base, h.tangent, ?_, ?_, h.credit⟩
  · exact (B.fast_valid _).fmono ((B.fast_valid _).fconst_smul r.fast u) le_rfl t
  · exact (B.fast_valid _).fmono ((B.fast_valid _).fconst_smul r.variation u) le_rfl t

end Recordable

lemma Root.start {pg : Page} (h : B.Root pg (o.run 0)) :
    B.Start φ (o.run 0) (B.scroll o φ 0) where
  slow := rfl
  amp := fun _ _ => congrFun (zero_scroll_amp (B := B) (o := o) (φ := φ)) _
  phase := fun _ _ => congrFun (zero_scroll_phase (φ := φ) h.bedrock) _

section

variable [Tracks] [Cusp.Engine]
variable [FiniteDimensional ℝ X]

namespace Recording

variable (h : B.Recording o φ m L x v)
include h

lemma dispatch : B.Dispatch o φ m (ball 0 6) x v :=
  h.amp.dispatch (by norm_num) h.data.rehearsal

section

variable [Sample.API]

lemma showpiece : B.StageShow m.z (ball 0 6) (B.showpiece o φ m L (fun _ => B.ω.a ^ 4) x v) :=
  h.amp.run (by norm_num) h.data.rehearsal h.cheap

lemma roll : B.Roll φ (ball 0 6) (fun q => B.scroll o φ (x q)) := by
  have s := h.showpiece
  obtain ⟨c, r⟩ := h.data.speed
  have loud := (h.amp.dispatch (by norm_num) (h.data.loud r)).flashes.spark
  have hushed := (h.amp.dispatch (by norm_num) h.data.hush).flashes.spark
  have hm := h.dispatch.hums.medium
  refine ⟨?_, hm.valid, ?_, hm.lilt, ?_, ?_⟩
  · exact s.hi.legal.mono fun a p hp => (a p hp).scroll
  · intro w hw
    exact h.dispatch.flashes.shine w hw h.data.rehearsal.fast
  · apply loud.amp.record r.pace isOpen_ball
    filter_upwards [r.pos, hm.proper] with _ hr hfit p hp
    exact scale_film_amp (hfit p hp).fit φ (x p).2 hr.ne'
  · apply (loud.phase.record_sub hushed.phase).record r.pace isOpen_ball
    filter_upwards [r.pos, hm.proper] with _ hr hfit p hp
    exact scale_film_phase (hfit p hp).fit φ (x p).2 hr.ne'

lemma roll_pair : B.RollPair m.z (ball 0 6) (fun p => B.scroll o φ (x p))
    (fun p => B.dscroll o φ m.z (x p) (v p)) := by
  obtain ⟨c, r⟩ := h.data.speed
  have loud := (h.amp.dispatch (by norm_num) (h.data.loud r)).both.spark
  have hp := h.dispatch.hums.medium.proper
  refine ⟨?_, ?_, h.dispatch.pair.medium.lilt, ?_, ?_⟩
  · exact h.showpiece.hi.legal.mono fun a p hp => (a p hp).pair
  · intro w hw
    exact h.dispatch.both.shine w hw h.data.rehearsal.fast h.data.rehearsal.variation
  · intro i
    apply (loud.amp i).record r.pace isOpen_ball
    filter_upwards [r.pos, hp] with _ hr hfit p hp
    exact scale_film_damp (hfit p hp).fit ((B.dscroll o φ m.z (x p) (v p) i).l)
      φ (x p).2 (v p i).2 hr.ne'
  · intro i
    apply (loud.phase i).record r.pace isOpen_ball
    filter_upwards [r.pos, hp] with _ hr hfit p hp
    exact scale_film_dphase (hfit p hp).fit ((B.dscroll o φ m.z (x p) (v p) i).l)
      φ (x p).2 (v p i).2 hr.ne'

omit h [Tracks] [Cusp.Engine] [Sample.API] in
lemma edge {K : Key} (a : K.Core) : K.Range (8 * K.fleet.L) :=
  ⟨le_rfl, mul_lt_mul_of_pos_right (by norm_num) a.geometry.L_pos⟩

variable {p : Hy X} (hp : Ev (p ∈ ball (0 : X) 6))
include hp

lemma edge_root (i : Fin B.count) :
    Ev (Set.EqOn (B.key.realize B.ω.a (Ink.view (x p))) ((B.scroll o φ (x p)).rep.eval B.ω.K)
      (B.key.overlap i (8 * B.key.fleet.L))) := by
  have t := h.amp.balcony h.seat (by norm_num) h.data.rehearsal h.cheap
  filter_upwards [hp, t, B.ω.a_pow] with _ hp ht he
  exact (ht p hp).realize (edge h.seat.core) he

lemma edge_pair (i : Fin B.count) (j : Bool) :
    Ev (Set.EqOn (B.key.variation B.ω.a (Ink.view (x p)) (Ink.view (v p j)))
      (dEval B.ω.K (B.scroll o φ (x p)).rep (B.dscroll o φ m.z (x p) (v p) j).rep)
      (B.key.overlap i (8 * B.key.fleet.L))) := by
  have t := h.amp.balcony h.seat (by norm_num) h.data.rehearsal h.cheap
  filter_upwards [hp, t, B.ω.a_pow, B.ω.K_pos] with _ hp ht he hk
  exact (ht p hp).variation h.seat.toAxle (edge h.seat.core) j he hk.ne'

end

lemma pages :
    Ev (SmoothNotes (ball 0 6) (fun p => (B.scroll o φ (x p)).l.pages)) := by
  filter_upwards [h.dispatch.hums.std] with _ hm p hp j y
  exact aj_cd (hm.lilt.pages p (.of_forall hp) j y)

lemma radio :
    B.Radio (ball 0 6) (fun p => B.limitsOf (x p).2) (fun p => (x p).2.2.2) := by
  obtain ⟨_, r⟩ := h.data.speed
  exact h.amp.decodes.radio (weak_of_flash r.fast) r.small

end Recording

end

/-! ## Interpolation of smallness -/

variable {z : Hy ℂ} {a : Hy ℝ} {U : Set X}

/-- Judging a recording requires also a ray mask and gain thresholds. -/
structure Sash (B : Board θ) (j : Beam) : Prop where
  axle : B.Axle
  silver : B.Silver j
  wears : Ray.Wears B.fleet j
  phase : -1 ≤ B.phaseShine
  wave : B.baseDrop ≤ B.waveShine

variable {j : Beam}

namespace Sash

def dye (t : ℝ) := Real.smoothTransition (19 - 2 * t)

lemma dye_cd : ContDiff ℝ ∞ dye :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

def dyed (j : Beam) (f : Scalar) : Scalar := fun y => dye (j.ρ y) * f y

variable (h : B.Sash j)
include h

lemma lane {x} (hx : x ∈ B.E) {w : ℝ} (hw : w ≤ 13) :
    j.ρ x < w ↔ x ∈ B.rays w := by
  have hf := h.axle.core.geometry.subset (subset_closure hx.1)
  exact (h.wears.lt hf hw).trans (and_iff_right hx).symm

variable {ℓ : Hy Lens} (he : Ev (B.Uses ℓ))
include he

lemma dyed_axis : AllJetAt .base 1 (fun y => j.ρ (ℓ.cam y)) ℓ.dot := by
  rcases split_uses he with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
  · exact (h.silver.mask.1 _ hx).shift_ev (e.mono fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩)
  · exact (h.silver.mask.2 _ hx).shift_ev (e.mono fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩)

lemma dyed_in (hw : Ev (ℓ.x ∈ B.rays 9)) :
    Ev (∀ᶠ y in 𝓝 ℓ.dot, dye (j.ρ (ℓ.cam y)) = 1) := by
  filter_upwards [he, hw, (h.dyed_axis he 0).cd] with _ he hw hc
  have g : j.ρ ℓ.x < 9 := (h.lane (h.axle.used he) (by norm_num)).mpr hw
  exact (hc.continuousAt.eventually (gt_mem_nhds g)).mono fun _ hy =>
    Real.smoothTransition.one_of_one_le (by linarith only [hy])

lemma dyed_off (hw : Ev (ℓ.x ∉ B.rays 10)) :
    Ev (∀ᶠ y in 𝓝 ℓ.dot, dye (j.ρ (ℓ.cam y)) = 0) := by
  filter_upwards [he, hw, (h.dyed_axis he 0).cd] with _ he hw hc
  have g : 10 ≤ j.ρ ℓ.x := not_lt.mp ((h.lane (h.axle.used he) (by norm_num)).not.mpr hw)
  have g' : 9.5 < j.ρ ℓ.x := lt_of_lt_of_le (by norm_num) g
  exact (hc.continuousAt.eventually (lt_mem_nhds g')).mono fun _ hy =>
    Real.smoothTransition.zero_of_nonpos (by linarith only [hy])

lemma dye_jet (p : Hy X) :
    AllJetAt .base 1 (fun u => dye (j.ρ (ℓ.cam u.2))) (p, ℓ.dot) := by
  have k := h.dyed_axis he
  have b := Budget.bound_base.mp k.val
  obtain ⟨C, _, hb⟩ := b
  have hb' : Ev (j.ρ (ℓ.cam ℓ.dot) ∈ closedBall 0 C) :=
    hb.mono fun g => mem_closedBall_zero_iff.mpr (by simpa using g)
  have t : AllJetAt .base 1 (fun y => dye (j.ρ (ℓ.cam y))) ℓ.dot :=
    k.comp_left (.of_compact (isCompact_closedBall ..) (fun _ _ => dye_cd.contDiffAt) hb')
  exact AllJetAt.comp_centered (f := Prod.snd) (x := (p, ℓ.dot)) t
    (Ride.centered_id (x := (p, ℓ.dot))).snd

omit he

lemma dyed_sound {f : Hy (X → Scalar)} {d : ℝ}
    (hf : B.RaySound .base 1 z U 12 d f) :
    B.Sound .base 1 z U d (fun p => dyed j (f p)) := by
  apply sound_of_uses
  intro p hp l hl
  by_cases hr : Ev (l.x ∈ B.rays 10)
  · have t := (h.dye_jet hl p).mul (hf.uses hp hl (hr.mono fun a => B.rays_twelve a))
    simp only [one_mul] at t ⊢
    exact t
  · apply AllJetAt.zero.congr
    filter_upwards [h.dyed_off hl (ev_not.mpr hr)] with _ g
    exact (continuousAt_snd.eventually g).mono fun u hu => by simp only [dyed, hu, zero_mul]

/-- A point test through the indicator can also use the dye. -/
lemma dyed_closed {x} (hx : x ∈ B.E) (f : Scalar) :
    ‖dyed j f x‖ ≤ ‖(B.rays 10).indicator f x‖ := by
  by_cases g : x ∈ B.rays 10
  · rw [Set.indicator_of_mem g, dyed, norm_mul]
    have he : ‖dye (j.ρ x)‖ ≤ 1 := by
      rw [dye, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact mul_le_of_le_one_left (norm_nonneg _) he
  · have gr : 10 ≤ j.ρ x := not_lt.mp ((h.lane hx (by norm_num)).not.mpr g)
    rw [dyed, dye, Real.smoothTransition.zero_of_nonpos (by linarith only [gr]), zero_mul, norm_zero]
    exact norm_nonneg _

end Sash

lemma through_all_powers {r s : Hy ℝ} (w : Scale) (hp : Ev (0 < s))
    (hv : ∀ k : ℕ, r ≲[w.sub] w.a ^ k * s) : r ≺[w.poly] s := by
  intro g
  obtain ⟨n, hn⟩ := w.poly_iff.mp g
  have small : s ≲[w.sub] w.a * s := calc
    s ≲[w.sub] w.K ^ n * r := .of_abs_le (by
      filter_upwards [hn, w.K_pos] with _ hn hk
      rwa [abs_mul, abs_of_pos (pow_pos hk n)])
    _ ≲[w.sub] w.K ^ n * (w.a ^ (4 * n + 1) * s) := .mul (.refl _) (hv _)
    _ ≲[w.sub] w.a * s := .of_ev_eq (by
      filter_upwards [w.K_pos, w.a_pow] with _ hk ha
      rw [pow_succ, pow_mul, ha, inv_pow, mul_assoc, mul_inv_cancel_left₀ (pow_pos hk _).ne'])
  apply w.a_sub
  ugrow [small, hp]

open Engine

/-- All-orders recursion tests. At this point, still for point values only. -/
def Vanishes (B : Board θ) (z : Hy ℂ) (τ : Bool) (S : Hy (X → Folio θ)) : Prop :=
  ∀ p : Hy X, Ev (p ∈ ball 0 6) → ∀ k : ℕ,
    Rig.Bound (B.weight z) B.ω.sub (B.ω.a ^ k) (B.views τ (S p))

variable {τ : Bool} {S : Hy (X → Folio θ)}

namespace Vanishes

variable (g : B.Vanishes z τ S) (h : B.Sash j)

section

variable (i : Bool)
variable (p : Hy X) (hp : Ev (p ∈ ball (0 : X) 6)) (ℓ : Hy Lens) (he : Ev (B.Uses ℓ))

include h he in
lemma tick (d : ℝ) : Ev (0 < B.fee z ℓ.x * ℓ.r ^ d) :=
  he.mono fun e => mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (h.axle.r_pos e) _)

omit [NormedSpace ℝ X]
include g h hp he

lemma mean_value :
    ‖(S p).mean τ i ℓ.x‖ ≺[B.ω.poly] B.fee z ℓ.x * ℓ.r ^ (0 : ℝ) := by
  refine through_all_powers _ (tick h ℓ he _) fun k => ?_
  simp only [Real.rpow_zero, mul_one]
  have h1 := (g p hp k).mean i ℓ.x
  refine Budget.Bound.trans (.of_ev_eq ?_) h1
  filter_upwards [he] with _ e
  rw [B.views_mean _ _ _ (h.axle.used e)]

lemma wave_value (t : Hy ℝ) :
    ‖(S p).wave τ i (ℓ.x, t)‖ ≺[B.ω.poly] B.fee z ℓ.x * ℓ.r ^ B.waveShine := by
  refine through_all_powers _ (tick h ℓ he _) fun k => ?_
  have h1 := (g p hp k).wave i (ℓ.x, t)
  refine Budget.Bound.trans (.of_ev_eq ?_) (h1.trans (.of_ev_eq ?_))
  · filter_upwards [he] with _ e
    rw [B.views_wave _ _ _ (h.axle.used e)]
  · filter_upwards [he] with _ e
    rw [← h.axle.dropAt e]
    rfl

lemma dyed_value :
    ‖Sash.dyed j ((S p).phase τ i) ℓ.x‖ ≺[B.ω.poly] B.fee z ℓ.x * ℓ.r ^ B.phaseShine := by
  refine through_all_powers _ (tick h ℓ he _) fun k => ?_
  have h1 := (g p hp k).phase i ℓ.x
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (h1.trans (.of_ev_eq ?_))
  · exact he.mono fun e => h.dyed_closed (h.axle.used e) _
  · filter_upwards [he] with _ e
    rw [← h.axle.dropAt e]
    rfl

end

-- The three applications.

variable [FiniteDimensional ℝ X] [CarouselAPI]
variable (hz : ‖z‖ ≐ 1)
  (b : B.Broadcast z (ball (0 : X) 6) (pitch θ τ) (fun p => (S p).timbre τ))
  (i : Bool)

include g h hz b

lemma mean :
    ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[B.ω.poly] 1 ∧
      B.Sound B.ω.poly a z (ball (0 : X) 6) 0 (fun p => (S p).mean τ i) := by
  refine h.axle.sound_interp hz (by norm_num) ?_ (g.mean_value h i)
  exact sound_of_uses fun p hp l hl =>
    ((b.mean i).uses hp hl).mono_budget (Budget.base_le _)

lemma wave :
    ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[B.ω.poly] 1 ∧
      B.SoundA B.ω.poly a z (ball (0 : X) 6) B.waveShine (fun p => (S p).wave τ i) := by
  refine h.axle.soundA_interp hz (by norm_num) ?_ (g.wave_value h i)
  exact soundA_of_uses fun p hp l hl t =>
    ((b.wave i).uses hp hl t).mono_budget (Budget.base_le _)

lemma dyed :
    ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[B.ω.poly] 1 ∧
      B.Sound B.ω.poly a z (ball (0 : X) 6) B.phaseShine (fun p => Sash.dyed j ((S p).phase τ i)) := by
  refine h.axle.sound_interp hz (by norm_num) ?_ (g.dyed_value h i)
  exact sound_of_uses fun p hp l hl =>
    ((h.dyed_sound (b.phase i)).uses hp hl).mono_budget (Budget.base_le _)

end Vanishes

/-! ## Extracting the full front -/

section

open Branching.WJ SmoothBranching.WJ
open Function (uncurry)

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Compute the angular derivative from the non-mean remainder,
even if that remainder is read after precomposition. -/
lemma angle_eq {cam : Sp → Sp} {f : X → Pad → R} {m : X → Sp → R}
    {p : X} {y : Sp} {t : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (p, cam y, t))
    (hw : DifferentiableAt ℝ (fun u : X × Pad =>
      f u.1 (cam u.2.1, u.2.2) - m u.1 (cam u.2.1)) (p, y, t)) :
    dTheta (f p) (cam y, t) =
      fderiv ℝ (fun u : X × Pad => f u.1 (cam u.2.1, u.2.2) - m u.1 (cam u.2.1))
        (p, y, t) (0, 0, 1) := by
  have g : DifferentiableAt ℝ (f p) (cam y, t) :=
    hf.comp (f := fun b => (p, b)) _ ((differentiableAt_const p).prodMk differentiableAt_id)
  have d := g.hasFDerivAt.comp_hasDerivAt (f := fun s => (cam y, s)) (f' := (0, 1)) t
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  exact (d.sub_const (m p (cam y))).unique
    (hw.hasFDerivAt.comp_hasDerivAt (f := fun s => (p, y, s)) (f' := (0, 0, 1)) t
      ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))))

variable {β : Budget} {c d : ℝ} {f : Hy (X → Pad → R)} {m : Hy (X → Sp → R)}

lemma angle_sound [FiniteDimensional ℝ X] (h : B.Axle)
    (hf : B.SoundA β a z U c f)
    (hw : B.SoundA β a z U d (fun p y => f p y - m p y.1)) :
    B.SoundA β a z U d (fun p => dTheta (f p)) := by
  apply soundA_of_uses
  intro p hp l hl t
  have wave := hw.uses hp hl t
  refine (wave.fderiv.map
    (ContinuousLinearMap.apply ℝ R ((0, 0, 1) : X × Pad))).congr ?_
  have g := (((h.warp_cam β 1 p hl).pad t).raw_base (g := f) (hf.uses hp hl t) 1).cd
  filter_upwards [hl, g, (wave 1).cd] with _ hl hg hd
  have hc : ContinuousAt (fun u : X × Pad => (u.1, l.cam u.2.1, u.2.2)) (p, l.dot, t) :=
    continuousAt_fst.prodMk
      (((h.cam_cd hl).continuous.continuousAt.comp continuousAt_snd.fst).prodMk continuousAt_snd.snd)
  filter_upwards [hc.eventually (hg.eventually (by simp)), hd.eventually (by simp)]
    with u hf hw
  exact angle_eq (cam := l.cam) (f := f) (m := m)
    (hf.differentiableAt (by simp)) (hw.differentiableAt (by simp))

lemma plus_mean_sound (hw : B.SoundA β a z U d (fun p y => f p y - m p y.1))
    (hm : B.Sound β a z U d m) :
    B.SoundA β a z U d f := by
  apply soundA_of_uses
  intro p hp l hl t
  have md := AllJetAt.comp_centered (x := (p, l.dot, t)) (f := fun u : X × Pad => (u.1, u.2.1))
    (hm.uses hp hl)
    ((Ride.centered_id (x := (p, l.dot, t))).fst.prodMk
      (Ride.centered_id (x := (p, l.dot, t))).snd.fst)
  exact ((hw.uses hp hl t).add md).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel _ _).symm))

variable {e : Hy ℝ}

lemma record_mono_tick (h : B.Axle) {l : Hy Lens} (hl : Ev (B.Uses l))
    (ha : a ≲[β] e) (hd : d ≤ c) :
    a * (B.fee z l.x * l.r ^ c) ≲[β] e * (B.fee z l.x * l.r ^ d) :=
  ha.mul (.mul (.refl _) (.of_le
    (hl.mono fun q => Real.rpow_nonneg (h.r_pos q).le _)
    (hl.mono fun q => Real.rpow_le_rpow_of_exponent_ge (h.r_pos q) (h.r_le q) hd)))

lemma SoundA.record_mono (hf : B.SoundA β a z U c f) (h : B.Axle)
    (ha : a ≲[β] e) (hd : d ≤ c) :
    B.SoundA β e z U d f :=
  soundA_of_uses fun _ hp _ hl t =>
    (hf.uses hp hl t).mono (record_mono_tick h hl ha hd)

end

lemma two_fades {β : Budget} {r s : Hy ℝ}
    (rp : Ev (0 < r)) (r1 : r ≺[β] 1) (sp : Ev (0 < s)) (s1 : s ≺[β] 1) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ t ≺[β] 1 ∧ r ≲[β] t ∧ s ≲[β] t := by
  rcases β.total r s with h | h
  · exact ⟨_, sp, s1, h, .refl _⟩
  · exact ⟨_, rp, r1, .refl _, h⟩

/-- From all-orders point testing to the full `Pale` guarantee.
Uses also the high regularity available to us (even without small tests).
Take advantage of the three separate interpolation results and only then
reassemble, including for extra weight gain on ∂θ. -/
lemma Vanishes.pale [CarouselAPI] [FiniteDimensional ℝ X]
    (g : B.Vanishes z τ S) (h : B.Sash j) (hz : ‖z‖ ≐ 1)
    (b : B.Broadcast z (ball (0 : X) 6) (pitch θ τ) (fun p => (S p).timbre τ))
    (i : Bool) :
    ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[B.ω.poly] 1 ∧
      B.Pale z (ball 0 6) a (fun p => (S p).front τ i) := by
  obtain ⟨_, mp, m1, hm⟩ := g.mean h hz b i
  obtain ⟨_, wp, w1, hw⟩ := g.wave h hz b i
  obtain ⟨_, dp, d1, hd⟩ := g.dyed h hz b i
  obtain ⟨_, cp, c1, mc, wc⟩ := two_fades mp m1 wp w1
  obtain ⟨a, ap, a1, ca, da⟩ := two_fades cp c1 dp d1
  have wave : B.SoundA B.ω.poly a z (ball 0 6) B.baseDrop
      (fun p => (S p).wave τ i) :=
    hw.record_mono h.axle (wc.trans ca) h.wave
  have mn : B.Sound B.ω.poly a z (ball 0 6) 0 (fun p => (S p).mean τ i) :=
    sound_of_uses fun _ hp _ hl =>
      (hm.uses hp hl).mono ((mc.trans ca).mul (.refl _))
  have total : B.SoundA B.ω.poly a z (ball 0 6) 0 (fun p => ((S p).front τ i).1) :=
    plus_mean_sound (m := fun p => (S p).mean τ i)
      (wave.record_mono h.axle (.refl _) (by unfold baseDrop; positivity)) mn
  refine ⟨a, ap, a1, total, ?_, angle_sound (m := fun p => (S p).mean τ i) h.axle total wave⟩
  refine raySound_of_uses fun p hp l hl hr => ?_
  apply ((hd.uses hp hl).mono (record_mono_tick h.axle hl da h.phase)).congr
  filter_upwards [h.dyed_in hl hr] with _ g
  filter_upwards [continuousAt_snd.eventually g] with u hu
  change _ = _ * ((S u.1).front τ i).2 (l.cam u.2)
  rw [hu, one_mul]

lemma Pale.front_congr {f g : Hy (X → Defect)}
    (h : B.Pale z U a f) (e : Ev (g = f)) :
    B.Pale z U a g where
  del := soundA_of_uses fun _ hp _ hl t =>
    (h.del.uses hp hl t).congr (e.mono fun e => by rw [e])
  eik := raySound_of_uses fun _ hp _ hl hr =>
    (h.eik.uses hp hl hr).congr (e.mono fun e => by rw [e])
  angle := soundA_of_uses fun _ hp _ hl t =>
    (h.angle.uses hp hl t).congr (e.mono fun e => by rw [e])

-- Fold the varied environment for the `PressPair` bridge
-- (avoids expensive conversion across an addition).

def variationEnv (B : Board θ) (p : ℝ) (s : Scroll θ) (d : Duo (Scroll θ))
    (act : Duo EnvFn) (i : Bool) :=
  denv B.τ.scene p s.rep (d i).rep + act i

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

lemma setting_congr {f g : Hy (X → EnvFn)}
    (h : B.All .base 1 z U f) (e : Ev (g = f)) : B.All .base 1 z U g :=
  fun p hp y => (h p hp y).congr (e.mono fun e => by
    change (Function.uncurry (α := X) g) =ᶠ[𝓝 (p, y)] Function.uncurry (α := X) f
    rw [e])

variable [Tracks] [Cusp.Engine]

/-- A recording with final defect certification. -/
structure Playback (B : Board θ) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates B.nCols)
    (x : Hy (X → B.Ink)) (v : Hy (X → Duo B.Ink)) : Prop extends B.Recording o φ m L x v where
  sash : ∃ j, B.Sash j
  vanishes : B.Vanishes m.z m.tangent (B.showpiece o φ m L (fun _ => B.ω.a ^ 4) x v)

namespace Playback

variable [FiniteDimensional ℝ X] [CarouselAPI] [Sample.API]
variable [EAlg.Reduced.ReducedAPI] [Wedge.Capsule.ForwardAPI]

lemma pale (h : B.Playback o φ m L x v) (i : Bool) :
    ∃ a : Hy ℝ, Ev (0 < a) ∧ a ≺[B.ω.poly] 1 ∧ B.Pale m.z (ball 0 6) a
      (fun p => (B.showpiece o φ m L (fun _ => B.ω.a ^ 4) x v p).front m.tangent i) := by
  obtain ⟨_, j⟩ := h.sash
  have b := h.showpiece.hi.broadcast h.seat.toBoxoffice h.amp.admits.unit
  exact h.vanishes.pale j (cost h.amp.admits.allowed) b i

lemma press (h : B.Playback o φ .straight L x v) :
    B.Press (ball 0 6) (fun p => B.scroll o φ (x p))
      (fun p => env B.τ.scene B.ω.K⁻¹ (B.scroll o φ (x p)).rep) where
  setting := setting_congr h.showpiece.hi.m (by
    filter_upwards [B.ω.a_pow] with _ t; rw [← t]; rfl)
  pale := by
    obtain ⟨a, ap, a1, e⟩ := h.pale false
    exact ⟨a, ap, a1, e.front_congr (by filter_upwards [B.ω.a_pow] with _ t; rw [← t]; rfl)⟩

lemma press_pair (h : B.Playback o φ m L x v) (ht : m.tangent = true) :
    B.PressPair m.z (ball 0 6) (fun p => B.scroll o φ (x p))
      (fun p => B.dscroll o φ m.z (x p) (v p))
      (fun p => env B.τ.scene B.ω.K⁻¹ (B.scroll o φ (x p)).rep)
      (fun p => B.variationEnv B.ω.K⁻¹ (B.scroll o φ (x p)) (B.dscroll o φ m.z (x p) (v p))
        (B.ω.a ^ 4 • L.act))
      (fun p => L.ask (B.ω.a ^ 4) (v p false).3) where
  setting i := setting_congr (h.showpiece.hi.dm i) (by
    filter_upwards [B.ω.a_pow] with _ t; rw [← t]; rfl)
  pale i := by
    obtain ⟨a, ap, a1, e⟩ := h.pale i
    exact ⟨a, ap, a1, e.front_congr (by filter_upwards [B.ω.a_pow] with _ t; rw [← t, ht]; rfl)⟩

end Playback
end

/-! ## Getting this playback and the leading terms -/

open Engine

variable {θ : Turf} {B : Board θ}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section

variable {R : Type} [AddCommGroup R] [Module ℝ R]
variable {G : Screen R} (g : G.Valid)
variable {f : Hy (X → R)} {w : Scale}

include g

lemma cut_fast (h : G.FamilyOk w.sub (w.a ^ 2) (ball 0 6) f) :
    G.FamilyOk .base w.a (ball 0 6) f := by
  obtain ⟨_, c, -, k⟩ := g.ftight h (wide_sub _).loose
  exact g.fmono k le_rfl (by ugrow [w.a_sub, c])

lemma cut_slow (h : G.FamilyOk w.slim (w.a ^ 2) (ball 0 6) f) :
    ∃ ε : Hy ℝ, ε ≺ w.σ ∧ G.FamilyOk .base ε (ball 0 6) f := by
  obtain ⟨_, c, -, k⟩ := g.ftight h (wide_slim _).loose
  exact ⟨_, by ugrow [w.σ_eq, w.a_pos, w.L_slim, c], k⟩

lemma restore {u : Hy (X → R)}
    (h : G.FamilyOk w.slim (w.a ^ 2) (ball 0 6) (fun q => f q - w.σ • u q))
    (hu : G.FamilyOk .base 1 (ball 0 6) u) :
    G.FamilyOk .base w.σ (ball 0 6) f := by
  obtain ⟨_, e, k⟩ := cut_slow g h
  have t := g.fconst_smul hu (.refl w.σ)
  simp only [mul_one] at t
  exact g.fcongr (g.fadd (g.fmono k le_rfl (Budget.base.of_bound e.bound)) t)
    (.of_forall (funext fun _ => (sub_add_cancel _ _).symm))

end

lemma small_song (w : Scale) : w.σ ≺ 1 := by ugrow [w.σ_sub, w.a_sub]

structure TrackBed (B : Board θ) (x : Hy (X → B.Ink)) : Prop where
  slow : (B.slowSource .straight).FamilyOk .base B.ω.σ (ball 0 6) (fun q _ => (x q).1)
  fast : (B.fastSource .straight).FamilyOk B.ω.slim B.ω.a (ball 0 6) (fun q _ => (x q).2)

lemma TrackBed.focus {x : Hy (X → B.Ink)} (h : B.TrackBed x)
    {p : Hy X} (hp : Ev (p ∈ ball (0 : X) 6)) :
    B.TrackBed (X := X) (fun _ => x p) :=
  ⟨(B.slow_valid _).family ((B.slow_valid _).slice h.slow hp),
   (B.fast_valid _).family ((B.fast_valid _).slice h.fast hp)⟩

variable {o : Organ θ} {φ : Scalar} {m : Mode} {L : Rates B.nCols}

lemma TrackBed.recordable {x : Hy (X → B.Ink)} (h : B.TrackBed x)
    {v : Hy (X → Duo B.Ink)}
    (hs : (B.slowSource m).FamilyOk .base 1 (ball 0 6) (fun q i => (v q i).1))
    (hf : (B.fastSource m).FamilyOk .base B.ω.a (ball 0 6) (fun q i => (v q i).2))
    (hc : (Credit.test B.nCols).FamilyOk .base 1 (ball 0 6) (fun q => (v q false).3)) :
    B.Recordable m x v where
  base := ⟨_, B.ω.σ_pos, small_song _, h.slow⟩
  tangent := hs
  credit := hc
  speed := by
    obtain ⟨C, c, p, k⟩ := (B.fast_valid _).ftight h.fast (wide_slim _).loose
    refine ⟨_, ?_, ?_, ?_, k, (B.fast_valid _).fmono hf le_rfl ?_⟩
    all_goals ugrow [B.ω.slim_le, B.ω.a_pos, B.ω.a_sub, c, p]

variable [Tracks] [Cusp.Engine]

/-- Fixed setup for either the main session or dubbing. -/
structure Booth (B : Board θ) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates B.nCols) : Prop where
  seat : B.Seating φ
  amp : B.Amplifier o φ m L
  cost : L.cost ≲[B.ω.sub] 1
  sash : ∃ j, B.Sash j

lemma Booth.play (h : B.Booth o φ m L)
    {x : Hy (X → B.Ink)} {v : Hy (X → Duo B.Ink)}
    (d : B.Recordable m x v)
    (g : B.Vanishes m.z m.tangent (B.showpiece o φ m L (fun _ => B.ω.a ^ 4) x v)) :
    B.Playback o φ m L x v := by
  refine ⟨⟨h.seat, h.amp, ?_, d⟩, h.sash, g⟩
  exact ⟨_, B.ω.a_pos, B.ω.a_sub.strict, twin_scalar _ (by ugrow [B.ω.a_sub, h.cost])⟩

/-- Nonlinear family after recursion. Rates and information on the
initial kick and on slower column data. -/
structure Session (B : Board θ) (o : Organ θ) (φ : Scalar) (L : Rates B.nCols)
    (k : Hy (X → Duo B.Ink)) (c : Hy (X → Duo (Slow θ)))
    (r : Hy (X → Duo B.Ink)) : Prop extends B.Booth o φ .straight L where
  kick : (B.fastSource .straight).FamilyOk B.ω.slim 1 (ball 0 6)
    (fun p _ => (k p false).2)
  off : Ev (∀ p, (k p false).1 = 0)
  col : (B.slowSource .straight).FamilyOk .base 1 (ball 0 6) c
  col_zero : Ev (c 0 = 0)
  rate (n : ℕ) : (B.rig o φ .straight L).FamilyRate B.ω k
    (fun p => B.alto .straight (c p) 0 0) n r

namespace Session

variable {k : Hy (X → Duo B.Ink)} {c : Hy (X → Duo (Slow θ))}
variable {r : Hy (X → Duo B.Ink)}
variable (h : B.Session o φ L k c r)
include h

lemma subtract :
    (B.slowSource .straight).FamilyOk B.ω.slim (B.ω.a ^ 2) (ball 0 6)
      (fun p _ => (r p false).1 - B.ω.σ • c p false) := by
  have a := (h.rate 0).slow 6
  rw [Nat.cast_ofNat] at a
  unfold rig space slowInk at a
  rw [Screen.familyOk_and, Screen.familyOk_pull] at a
  refine (B.slow_valid _).fcongr a.1 ?_
  filter_upwards [h.off] with _ he
  funext p i
  change _ = (r p false).1 - B.ω.a • (k p false).1 - B.ω.σ • c p false
  rw [he p, smul_zero, sub_zero]

lemma bed : B.TrackBed (fun p => r p false) where
  slow := restore (u := fun p _ => c p false) (B.slow_valid _)
    h.subtract (Accent.slow_dup h.col false)
  fast := by
    have a := (h.rate 0).amp 6
    rw [Nat.cast_ofNat] at a
    have e : (B.fastSource .straight).FamilyOk B.ω.sub (B.ω.a ^ 2) (ball 0 6)
        (fun p _ => (r p false).2 - B.ω.a • (k p false).2) :=
      (space_family.mp a).2.1
    have g := B.fast_valid .straight
    have d := g.fmono (cut_fast g e) B.ω.slim.base_le (.refl _)
    have s := g.fconst_smul h.kick (.refl B.ω.a)
    simp only [mul_one] at s
    exact g.fcongr (g.fadd d s)
      (.of_forall (funext fun p => funext fun _ => (sub_add_cancel _ _).symm))

lemma play : B.Playback o φ .straight L (fun p => r p false) (fun _ => 0) := by
  refine h.toBooth.play (h.bed.recordable (B.slow_valid _).fzero (B.fast_valid _).fzero
    (Credit.valid _).fzero)
    fun p hp n => (h.rate n).defect p ?_
  exact ⟨6, by norm_num, hp.mono fun a => by
    simpa using (mem_ball_zero_iff.mp a).le⟩

/-- In the straight mode we only kept channel zero of the raw
column. But the slow decoder's tangent may use BOTH channels.
We artificially supply a second channel here. -/
lemma ahead [FiniteDimensional ℝ X] :
    B.Ahead (ball 0 6) (o.run 0) (fun p => o.run (r p false).1)
      (fun p => o.drun 1 0 (c p) false) := by
  obtain ⟨_, t⟩ := h.amp.tuned
  have g := B.slow_valid .straight
  obtain ⟨_, e, f⟩ := cut_slow g h.subtract
  let d : Hy (X → Duo (Slow θ)) := fun p i =>
    if i then ((r p false).1 - B.ω.σ • c p false) + B.ω.σ • c p true else (r p false).1
  refine Accent.ahead_run (r := d) t h.seat.toAxle B.ω.σ_pos (small_song _)
    e h.amp.admits.allowed h.col h.col_zero (g.fcongr f ?_) false
  exact .of_forall (funext fun p => funext fun
    | false => rfl
    | true => add_sub_cancel_right _ _)

end Session

/-- Linearized solve after recursion. The family is constant (the
background taken at one point). With no new input at first order. -/
structure Dub (B : Board θ) (o : Organ θ) (φ : Scalar) (m : Mode) (L : Rates B.nCols)
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Badge B.Ink) (x : Hy B.Ink) (v : Hy (Duo B.Ink)) :
    Prop extends B.Booth o φ m L where
  tangent : m.tangent = true
  quiet : Ev (b.kick = 0)
  bed : B.TrackBed (X := Y) (fun _ => x)
  rate (n : ℕ) : (B.rig o φ m L).Rate B.ω b n (fun _ => x) v

namespace Dub

variable {b : Badge B.Ink} {x : Hy B.Ink} {v : Hy (Duo B.Ink)}
variable (h : B.Dub o φ m L X b x v)
include h

lemma raw :
    (Credit.test B.nCols).Ok B.ω.sub (B.ω.a ^ 2) (v false).3 ∧
    (B.slowSource m).Ok B.ω.sub (B.ω.a ^ 2) (fun i => (v i).1) ∧
    (B.fastSource m).Ok B.ω.sub (B.ω.a ^ 2) (fun i => (v i).2) := by
  have hv : (B.space m).screen.Ok B.ω.sub (B.ω.a ^ 2) v :=
    (B.space_ok m).valid.congr (h.rate 0).amp
      (h.quiet.mono fun e => by rw [e, smul_zero, sub_zero])
  obtain ⟨⟨hs, hc⟩, hf, _⟩ := space_screen.mp hv
  refine ⟨Credit.ok.mpr hc, ?_⟩
  simpa [Mode.feed, Mode.channel, h.tangent] using And.intro hs hf

lemma vanishes :
    B.Vanishes m.z m.tangent (B.showpiece (P := X) o φ m L (fun _ => B.ω.a ^ 4)
      (fun _ => x) (fun _ => v)) := by
  intro p hp k
  have d := (h.rate k).defect
  dsimp only [rig, mix] at d
  simpa only [Board.bed, part, h.tangent, ite_true, showpiece] using d

lemma play :
    B.Playback (X := X) o φ m L (fun _ => x) (fun _ => v) := by
  refine h.toBooth.play (h.bed.recordable ?_ ?_ ?_) h.vanishes
  · have g := B.slow_valid m
    exact g.fmono (cut_fast g (g.family h.raw.2.1)) le_rfl
      (Budget.base.of_bound B.ω.a_sub.strict.bound)
  · have g := B.fast_valid m
    exact cut_fast g (g.family h.raw.2.2)
  · have g := Credit.valid B.nCols
    exact g.fmono (cut_fast g (g.family h.raw.1)) le_rfl
      (Budget.base.of_bound B.ω.a_sub.strict.bound)

variable {c : Hy (Duo (Slow θ))}

lemma subtract (hc : Ev (∀ i, (b.col i).1 = c i)) :
    (B.slowSource m).Ok B.ω.slim (B.ω.a ^ 2) (fun i => (v i).1 - B.ω.σ • c i) := by
  have s := ModeReady.space_slow.mp (h.rate 0).slow
  apply (B.slow_valid _).congr s.1
  filter_upwards [hc, h.quiet] with _ hc e
  funext i
  rw [e, smul_zero, sub_zero, ← hc i]
  simp only [Mode.feed, Mode.channel, h.tangent, ite_true]
  rfl

lemma ahead [FiniteDimensional ℝ X] (hc : Ev (∀ i, (b.col i).1 = c i))
    (cv : (B.slowSource m).Ok .base 1 c) :
    B.AheadPair m.z (ball (0 : X) 6) (o.run 0) (fun _ => o.run x.1)
      (fun _ => o.drun m.z x.1 (fun i => (v i).1))
      (fun _ => o.drun m.z 0 c) := by
  have g := B.slow_valid m
  obtain ⟨_, e, r⟩ := cut_slow (X := X) g (g.family (h.subtract hc))
  obtain ⟨_, t⟩ := h.amp.tuned
  have hs : B.slowPair m.pin m.z θ.prominence = B.slowSource m := by
    simp [slowSource, Mode.depth, h.tangent]
  refine Accent.ahead_pair t h.seat.toAxle B.ω.σ_pos (small_song _) e
    h.amp.admits.allowed h.bed.slow ?_ ?_
  · rw [hs]; exact g.family cv
  · rw [hs]; exact r

end Dub

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
