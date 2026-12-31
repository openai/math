module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Strings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Parallel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Harmony -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Hush -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Scanner -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Z -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test

-- internal

/-!
# Local linearity by listening to beat frequencies

Chaining all parts of the listening argument.
See Beat.Harmony for the fixed-field part. Here is the experiment.

* `Duet.aim`, `Duet.resounds`: ask for the mark polarizations.
* `Trip.Itinerary.extend`: arrange single frequencies off resonance
  along the listening arc.
* `Hall.listen`: put together the interference/transport calculation
  and the scanner lemma; this gives the resonant vanishing.
* `StageOK.silence`: arrange all inputs to `listen`.
* `StageOK.aff`: main conclusion (the dark field is linear here).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak

open ER Set
open Source (Config)
open Veil (Pt)
open scoped Accelerate FastAdditive

-- begin internal

section
variable {u : Dark} {φ ψ : ScalF} {x : ST} {z : Z} {V : 𝒲 VecF}
variable {C : Config} {s : Station C} {R : ℝ} {m : Mode}

/-! ## Seed polarizations

Request the targets representing our polarization `mark`
(in physical units) with the chosen ratio on each probe
(as `wave`). The hit conditions then give fixed principal
amplitudes, equal at the event to `mark` up to gauge.
Hence a nonzero gleam, as required to hear a signal.
-/

def markTarget (x : ST) (a : ℝ) (b : Mat 4) : Target :=
  ⟨a, (size x)⁻¹ • pack b⟩

section
open scoped TensRing
variable {a : ℝ} {k : ST} {b : Mat 4}

lemma markTarget_unpack (hs : b.Symm) :
    unpack (markTarget x a b).amplitude = (size x)⁻¹ • b := by
  change (size x)⁻¹ • unpack (pack b) = _
  rw [unpack_pack_eq hs]

def Venue.pair (h : Venue u z) : GPair ℝ :=
  ⟨phys u.g z.1, (phys u.g z.1).inv,
    (phys_metric h.temporal).symm.self_of_nhds, h.sym,
    Mat.mm_inv_sum (phys_metric h.temporal).det⟩

lemma markTarget_valid (h : Venue u z) (n : a ≠ 0) (hs : b.Symm)
    (e : lor h.pair (a • k) b = 0) :
    (markTarget z.1 a b).Valid (u.g z.1) k := by
  refine ⟨n, (smul_eq_zero.mp (Eq.trans ?_ e)).resolve_left n⟩
  have p : unpack (invTen (u.g z.1)) = (tensor u.g z.1).inv :=
    unpack_pack_eq (tensor_symm _ _).inv
  funext i
  simp only [Venue.pair, lor, ER.Raw.symC, ER.Raw.mv, ER.Raw.tr, GPair.sharp, Diff.mv,
    Diff.trace, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, p, markTarget_unpack hs, phys_inv, half]
  tens_ring [hs]

def ofTen (x : ST) (t : Ten ℂ) : M4 ℂ :=
  (size x : ℂ) • unpack t

lemma markTarget_match (n : a ≠ 0) (hs : b.Symm) {t : Ten ℂ}
    (h : (markTarget x a b).Match k t) :
    ∃ w, ofTen x t = mmap Complex.ofReal b + polar (vmap Complex.ofReal (a • k)) w := by
  obtain ⟨w, rfl⟩ := h
  refine ⟨((size x : ℂ) / a * half) • w, ?_⟩
  have s : (size x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr size_ne
  have j : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n
  funext i l
  change (size x : ℂ) * (↑(unpack (markTarget x a b).amplitude i l) + unpack (pack _) i l) = _
  rw [markTarget_unpack hs, unpack_pack]
  simp only [mmap, polar, vmap, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  push_cast
  field_simp

end

lemma gleam_ofReal {m : Mat 4} {t : ST} {k : Bool → ST} {b : Bool → Mat 4} {B : Bool → M4 ℂ}
    (h : ∀ c, ∃ w, B c = mmap Complex.ofReal (b c) + polar (vmap Complex.ofReal (k c)) w) :
    gleam (mmap Complex.ofReal m) (vmap Complex.ofReal t)
        (fun c => vmap Complex.ofReal (k c)) B =
      Complex.ofReal (gleam m t k b) := by
  rw [gleam, (h false).choose_spec, (h true).choose_spec, sheen_add_polar, sheen_add_polar]
  symm
  have p := (hom_still Complex.ofRealHom).pass.gleam (u := m) (t := t) (k := k) (b := b)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  exact p

variable {r : Trip} {ξ η Ψ : Bool → ScalF} {a : Bool → ℝ} {F ε : ℝ}
  {K : Scale} {l : Step K} {v : ℋ (Cube Dark)}

lemma Pitch.germ {k : V4 (A K {x})} {m n}
    (p : Pitch φ k m n) (e : φ =ᶠ[𝓝 x] ψ) : Pitch ψ k m n := by
  obtain ⟨_, _, _, q⟩ := Pitch.get K (S := {x}) (φ := ψ) (by
    rw [nhdsSet_singleton]
    exact SmoothNear.germ (by simpa using p.reg) e)
  obtain ⟨rfl, rfl, rfl⟩ := p.unique q (by rwa [nhdsSet_singleton])
  exact q

namespace Duet
variable (d : Duet s u r V ξ a)

abbrev note (_ : Duet s u r V ξ a) i := grad4 (weighted ξ a i) r.event
abbrev beat (_ : Duet s u r V ξ a) := grad4 (joint (weighted ξ a)) r.event
abbrev house := d.valid.venue.pair

lemma key i : d.note i = a i • grad4 (ξ i) r.event :=
  grad_scale (d.bow i).reg.self_of_nhds _

lemma null : r.z.q u.G ⬝ᵥ d.house.sharp (r.z.q u.G) = 0 := d.valid.venue.q_null

lemma resonant : d.beat ⬝ᵥ d.house.sharp (r.z.q u.G) = 0 := d.ring.flat

def seed i := mark d.house (r.z.q u.G) d.beat (d.note i)

lemma detuned i : d.note i ⬝ᵥ d.house.sharp (r.z.q u.G) ≠ 0 := by
  rw [d.key, smul_dotProduct]
  exact mul_ne_zero (d.nz i) (d.skew i)

lemma lit : gleam d.house.u (d.house.sharp (r.z.q u.G)) d.note d.seed ≠ 0 := by
  unfold seed
  rw [gleam_mark d.null d.resonant]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (d.detuned _)) (pow_ne_zero _ (d.detuned _))) (by norm_num))
    (pow_ne_zero _ d.ring.loud)

lemma sym i : Mat.Symm (d.seed i) := mark_sym _ _ _ _

def target i := markTarget r.event (a i) (d.seed i)

lemma aim (hs : StageOK s R m u) : r.Aims s d.target := by
  intro i
  rw [← hs.metric, d.freq]
  apply markTarget_valid d.valid.venue (d.nz i) (d.sym i)
  rw [← d.key]
  exact mark_lor d.null d.resonant _

lemma resounds (g : ∀ i, weighted ξ a i =ᶠ[𝓝 r.event] Ψ i)
    (e : r.Matched s η)
    (wave : Waveforms s m r d.target η F ε K l.δ v.metric) :
    Resounds u l v Ψ r.z := by
  intro M w p q
  have k i : Ψ i =ᶠ[𝓝 r.event] (d.target i).wave • η i :=
    (g i).symm.trans ((d.matching η e i).mono fun _ f => congrArg (a i • ·) f)
  choose t match_ seeds using fun i =>
    (p.single_mode i).seeds ((q.pitch i).germ (k i)) (wave.hit i)
  refine ⟨fun i => ofTen r.event (t i), ?_, seeds⟩
  have f i : grad4 (Ψ i) r.z.1 = d.note i := grad_congr (g i).symm
  unfold chime
  simp_rw [f]
  rw [gleam_ofReal (b := d.seed)]
  · exact Complex.ofReal_ne_zero.mpr d.lit
  · intro c
    rw [d.key, grad_congr (d.matching _ e c)]
    exact markTarget_match (d.nz c) (d.sym c) (match_ c)

end Duet

/-! ## Choosing demodulating phases

Extend a local phase so that its derivative along the listener never
vanishes. First extend the scalar function on the curve with this property.
-/

open scoped ContDiff

lemma extend_positive_product {f : ℝ → ℝ} {t : ℝ}
    (h : SmoothNear f t) (n : f t ≠ 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 t] g ∧ ∀ y, g y ≠ 0 := by
  have p := mul_self_pos.mpr n
  have q : ∀ᶠ y in 𝓝 t, 0 < f y * f t :=
    (h.self_of_nhds.continuousAt.mul continuousAt_const).eventually (lt_mem_nhds p)
  obtain ⟨a, w, e⟩ := exists_test_one isCompact_singleton
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (h.and q)))
  refine ⟨fun y => a y * (a y * f y) + (1 - a y)^2 * f t,
    (w.mul fun _ k => w.smooth.contDiffAt.mul k.1).smooth.add
      (((contDiff_const.sub w.smooth).pow 2).mul contDiff_const),
    (e t rfl).mono (fun y k => by simp [k]), fun y => ?_⟩
  by_cases k : a y = 0
  · simpa [k] using n
  have b := mul_pos (sq_pos_of_ne_zero k) (w.mem k).2
  have r := add_pos_of_pos_of_nonneg b (mul_nonneg (sq_nonneg (1 - a y)) p.le)
  intro j
  apply r.ne'
  linear_combination f t * j

lemma extend_univariate {f : ℝ → ℝ} {t : ℝ}
    (h : SmoothNear f t) (n : deriv f t ≠ 0) :
    ∃ g, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 t] g ∧ ∀ y, deriv g y ≠ 0 := by
  have p : SmoothNear (deriv f) t :=
    h.mono fun _ r => r.derivWithin (by simp)
  obtain ⟨a, w, e, b⟩ := extend_positive_product p n
  let g y := (∫ s in t..y, a s) + f t
  have c := w.continuous
  have d y : HasDerivAt g (a y) y :=
    (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable t y)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).add_const _
  have dg := funext fun y => (d y).deriv
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun y => (d y).differentiableAt, by rwa [dg]⟩,
    ?_, by rwa [dg]⟩
  filter_upwards [(tendsto_const_nhds.uIcc tendsto_id).eventually (h.and e).smallSets] with y k
  unfold g
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) ?_ (c.intervalIntegrable t y),
    sub_add_cancel]
  intro x hx
  obtain ⟨r, j⟩ := k _ hx
  exact (r.diff le_top).hasDerivAt.congr_deriv j

lemma extend_voice {t : ℝ} {γ : ℝ → ST}
    (h : SmoothNear γ t) (time : ∀ y, γ y 0 = y)
    (p : SmoothNear φ (γ t)) (n : deriv (φ ∘ γ) t ≠ 0) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ φ =ᶠ[𝓝 (γ t)] ψ ∧ ∀ y, deriv (ψ ∘ γ) y ≠ 0 := by
  have r : SmoothNear (φ ∘ γ) t :=
    ((h.self_of_nhds.continuousAt.eventually p).and h).mono fun _ e => e.1.comp _ e.2
  obtain ⟨g, w, e, b⟩ := extend_univariate r n
  have k : ContDiff ℝ ∞ (fun x : ST => g (x 0)) := by fun_prop
  have tc : Tendsto (fun x : ST => x 0) (𝓝 (γ t)) (𝓝 t) := by
    simpa only [ContinuousAt, time] using (continuous_apply 0).continuousAt (x := γ t)
  obtain ⟨a, u, v⟩ := exists_test_one isCompact_singleton
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (p.and (tc.eventually e))))
  let ψ x := a x * (φ x - g (x 0)) + g (x 0)
  have s : ψ ∘ γ = g := by
    funext y
    by_cases j : a (γ y) = 0
    · simp [ψ, time, j]
    · have q := (u.mem j).2
      simp only [Function.comp_apply, time] at q
      simp [ψ, time, q]
  exact ⟨ψ, (u.mul fun _ r => r.1.sub k.contDiffAt).smooth.add k,
    (v _ rfl).mono (fun _ l => by simp [ψ, l]), by rwa [s]⟩

lemma Venue.note (h : Venue u z) (φ : ScalF) :
    fderiv ℝ φ z.1 (z.ray u.G).1 * tangent u.g z 0 = vibrance u φ z := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, tangent_ray h.temporal h.nz, fderiv_eq_sum]
  simp [vibrance, grad4, dotProduct, mul_comm]

lemma Venue.voice {γ : ℝ → ST} {t : ℝ} (h : Venue u z)
    (e : γ t = z.1) (d : HasDerivAt γ (z.ray u.G).1 t)
    (p : CAt ⊤ φ (γ t)) :
    deriv (φ ∘ γ) t ≠ 0 ↔ vibrance u φ z ≠ 0 := by
  rw [((p.diff le_top).hasFDerivAt.comp_hasDerivAt t d).deriv, e, ← h.note]
  simp [h.t_pos.ne']

lemma Venue.dr (h : Venue u z) (met : u.G = s.glass) (p : CAt ⊤ φ z.1) :
    Dr s (ceiling φ) z = vibrance u φ z * (tangent u.g z 0)⁻¹ := by
  rw [← h.note, Dr, ← met, mul_inv_cancel_right₀ h.t_pos.ne',
    show ceiling φ = φ ∘ Prod.fst from rfl, fderiv_comp z (p.diff le_top) differentiableAt_fst]
  rw [hasFDerivAt_fst.fderiv]
  rfl

lemma Ringing.needled (p : Ringing u φ z) (h : u.Valid z)
    (met : u.G = s.glass) (v : WAt V z.1) :
    Tilted (Dr s (ceiling φ)) z ∧
    (FlatNote (ripple u V φ) (Dr s (ceiling φ)) z → Dull u V φ z) := by
  have g : SmoothNear (fun w => (tangent u.g w 0)⁻¹) z :=
    h.near_venue.mono fun _ k => (contDiffAt_pi.mp k.t_reg _).inv k.t_pos.ne'
  have n := inv_ne_zero h.venue.t_pos.ne'
  have e := (h.near_venue.and (continuousAt_fst.eventually p.reg)).mono fun _ k => k.1.dr met k.2
  have t := p.tip h
  exact ⟨(tilted_iff t.reg.self_of_nhds g.self_of_nhds e p.flat n).mpr t.tilt, fun b =>
    FlatNote.divide (h.clear_ripple v p.reg) (p.tip h) p.flat g n
      (b.congr (.of_forall fun _ _ => rfl) e)⟩

variable {T' : ℝ}

lemma Trip.Itinerary.extend (h : r.Itinerary s s.clear R m F) (hs : StageOK s R m u)
    (p : SmoothNear φ r.event) (n : vibrance u φ r.z ≠ 0) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ φ =ᶠ[𝓝 r.event] ψ ∧
      ∀ t ∈ r.times m F, vibrance u ψ (r.listen s t) ≠ 0 := by
  let γ t := (r.listen s t).1
  have e : γ r.time = r.event := congrArg Prod.fst listen_time
  have k := (h.can h.time_mem).subset inter_subset_left
  have g : SmoothNear γ r.time :=
    (k.near_t open_clear).mono fun _ c =>
      ((c.reg clear_reg).comp _ (contDiffAt_const.prodMk contDiffAt_id)).fst
  have voc t (ht : t ∈ r.times m F) ψ (q : CAt ⊤ ψ (γ t)) :
      deriv (ψ ∘ γ) t ≠ 0 ↔ vibrance u ψ (r.listen s t) ≠ 0 :=
    (hs.valid _ (h.listen t ht).band).venue.voice rfl
      (by rw [hs.glass]; exact (h.can ht).hasDerivAt.fst) q
  rw [← e] at p ⊢
  obtain ⟨ψ, w, v, b⟩ := extend_voice g (fun _ => time_listen) p
    ((voc _ h.time_mem φ p.self_of_nhds).mpr (by rwa [listen_time]))
  exact ⟨ψ, w, v, fun t ht => (voc t ht ψ w.contDiffAt).mp (b t)⟩

lemma Carries.change {g : ℋ Tone} (p : Carries K g φ x)
    (e : φ =ᶠ[𝓝 x] ψ) : Carries K g ψ x := by
  filter_upwards [p, patches_open x, patches_subset e] with _ p o k
  exact p.congr o (Ev.all (by intro _ y hy; rw [mute, k hy, mute]))

lemma CarriesPair.change {δ : ℋ ℝ} {g : ℋ (Cube TenF)}
    (p : CarriesPair K δ g η x) (e : ∀ i, η i =ᶠ[𝓝 x] Ψ i) :
    CarriesPair K δ g Ψ x :=
  ⟨fun i => (p.1 i).change (e i), p.2.change ((e false).add (e true))⟩

lemma Trip.Valid.time_ne (h : r.Valid s R m) : r.time ≠ r.T := by
  cases m
  · exact ne_of_lt h.pass.1
  · exact ne_of_gt h.pass.1

/-! ## Put the parts together -/

lemma Duet.pluck (d : Duet s u r V ξ a) (hs : StageOK s R m u)
    (hr : r.Valid s R m) (it : r.Itinerary s s.clear R m F)
    (e : r.Matched s η)
    (wave : Waveforms s m r d.target η F ε K l.δ v.metric)
    (au : Audible s m r F u K l.δ v)
    (i) (germ : tunes d.target η i =ᶠ[𝓝 r.event] φ) :
    Plucked u l v V r.event i φ := by
  let γ t := (r.probe s i t).1
  let I := uIcc r.time r.T
  have p t (ht : t ∈ I) := it.probe i t (hr.interval ht)
  have g := hs.eik r hr η e i
  have back t (ht : t ∈ I) : backRay (η i) (γ t) = r.probe s i t := (g t ht).2
  have dr t (ht : t ∈ I) :
      HasDerivAt γ (Z.ray u.G (backRay (η i) (γ t))).1 t := by
    rw [back t ht, hs.glass]
    have k := (p t ht).joins.can
    rw [Trip.time_probe] at k
    exact k.hasDerivAt.fst
  refine ⟨_, _, γ '' I, ⟨⟨?_, ?_, I, ordConnected_uIcc, γ, rfl, dr⟩,
    d.nz i, ⟨_, left_mem_uIcc, (hr.probes i).meets⟩,
    (d.held i).congr (d.matching _ e i), ?_, ?_, ?_⟩, germ.symm⟩
  · exact isCompact_uIcc.image_of_continuousOn
      (fun t ht => (dr t ht).continuousAt.continuousWithinAt)
  · rintro _ ⟨t, ht, rfl⟩
    constructor
    · rw [back t ht]; exact hs.valid _ (p t ht).band
    · rw [hs.glass]; exact (g t ht).1
  · rintro _ ⟨t, ht, rfl⟩
    rw [back t ht]; exact au.probe i t ht
  · refine ⟨γ r.T, ⟨_, right_mem_uIcc, rfl⟩, fun e => hr.time_ne ?_, ?_⟩
    · exact (congrFun e 0).trans Trip.time_probe
    · rw [back r.T right_mem_uIcc]; exact au.probe_end i
  · rintro _ ⟨t, ht, rfl⟩
    exact wave.probe i t ht

lemma Trip.Itinerary.ends (it : r.Itinerary s s.clear R m F)
    (hr : r.Valid s R m) (pos : 0 < ε) (apart : m = .adjoint → ¬ |F - r.time| < ε)
    (p : m = .forward → T' < r.time - ε) (q : m = .adjoint → T' = F) :
    uIcc r.T T' ⊆ r.times m F ∧ ¬ |T' - r.time| < ε := by
  cases m with
  | forward =>
    have h := p rfl
    have k : T' < r.T := (h.trans (sub_lt_self _ pos)).trans hr.pass.1
    rw [uIcc_of_ge k.le]
    exact ⟨fun _ t => t.2, fun e => (abs_lt.mp e).1.not_ge (by linarith only [h])⟩
  | adjoint =>
    have k : r.T < r.time := hr.pass.1
    rw [q rfl, uIcc_of_le (k.trans (it.far rfl).1).le]
    exact ⟨subset_rfl, apart rfl⟩

/-- The listening step over a prepared Hall with quiet ends.
The demodulated beat has a good signal (via `Deck.replay`). But at
resonance we must have silence, by `scanner`. -/
theorem Hall.listen [C.Ready] (hs : StageOK s R m u)
    (hr : r.Valid s R m) (it : r.Itinerary s s.clear R m F)
    (h : Hall u l v V Ψ r.z (r.listen s '' r.times m F))
    (au : Audible s m r F u K l.δ v)
    (pos : 0 < ε)
    (nearEnd : ¬ |r.T - r.time| < ε)
    (farEnd : m = .adjoint → ¬ |F - r.time| < ε)
    (quiet : ∀ t ∈ r.times m F, ¬ |t - r.time| < ε → Quiet K l.δ v.metric (r.listen s t).1)
    (g : ContDiff ℝ ∞ (joint Ψ)) (ring : Ringing u (joint Ψ) r.z) :
    Dull u V (joint Ψ) r.z := by
  -- Choose corrected signal and gain.
  have hu : {x : ST | |x 0 - r.time| < ε} ∈ 𝓝 r.event :=
    (continuous_apply 0).continuousAt (Metric.ball_mem_nhds r.time pos)
  obtain ⟨b⟩ := h.deck hu
  obtain ⟨x, _, rp⟩ := b.replay hu
  have w := x.rel.wshows
  have f := b.freq hs.glass w
  have wash t ht (d : ¬ |t - r.time| < ε) :=
    rp.wash w ⟨t, ht, rfl⟩ (by simpa only [mem_ofPred, Trip.time_listen]) (quiet t ht d)

  -- Scan a sufficient length to get the resonant vanishing.
  have val := h.valid _ h.event
  obtain ⟨_, _, _, pluck, _⟩ := h.pluck false
  obtain ⟨tilt, k⟩ := ring.needled val hs.glass pluck.held.valid
  obtain ⟨T', p, q, scan⟩ := scanner hs hr it.far au.tail g tilt
    (ring.apart val.venue) (r.time - ε)
  obtain ⟨sub, ne⟩ := it.ends hr pos farEnd p q
  have e₁ := wash _ it.lobby_mem nearEnd
  have e₂ := wash _ (sub right_mem_uIcc) ne
  apply k
  refine (scan x.rep.w _ ?_).of_cmul rp.reg rp.nonzero
  exact
    { valid := fun t i => w.regular ⟨_, sub i, rfl⟩
      far := fun t i => rp.film.fades f ⟨_, sub i, rfl⟩
      bright := ((h.clear_ripple.clm Complex.ofRealCLM).cmul rp.reg).bright
      near := rp.close f
      end₁ := e₁.2 au.arc_end
      end₂ := fun e => e₂.2 (by rw [q e]; exact au.exterior e)
      end₃ := fun _ => e₂.1 }

theorem StageOK.silence [C.Ready] (hs : StageOK s R m u) :
    Silence s R m u := by
  intro r V ξ a hr d
  -- Choose polarizations and ask for matching probes; extend phases.
  obtain ⟨F, far, η, e, run⟩ := hs.rich r hr d.target (d.aim hs)
  have it := hr.clear_itinerary hs.good hs.lobby far
  choose Ψ p g n using fun i => it.extend hs
    ((d.bow i).reg.mono fun _ q => q.const_smul (a i)) (d.detuned i)
  have eq : joint (weighted ξ a) =ᶠ[𝓝 r.event] joint Ψ := (g _).add (g _)
  have ring := d.ring.congr eq

  -- Choose a sufficiently short interval around the event (away
  -- from ends, with matched phases). Then ask for the cube response.
  have tc : Tendsto (fun t => (r.listen s t).1) (𝓝 r.time) (𝓝 r.event) := by
    have h : ContinuousAt (r.listen s) r.time := (it.can it.time_mem).cont_t
    simpa only [ContinuousAt, Trip.listen_time] using h.fst
  have j i : tunes d.target η i =ᶠ[𝓝 r.event] Ψ i :=
    EventuallyEq.trans ((d.matching η e i).symm.mono fun _ k => congrArg (a i • ·) k) (g i)
  have k : ∀ᶠ t in 𝓝 r.time, m = .adjoint → t ≠ F := by
    by_cases h : m = .adjoint
    · exact (eventually_ne_nhds (far h).1.ne).mono fun _ b _ => b
    · exact .of_forall fun _ l => (h l).elim
  obtain ⟨ε, pos, b⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ t, |t - r.time| < ε →
      t ≠ r.T ∧ (m = .adjoint → t ≠ F) ∧
      ∀ i, tunes d.target η i =ᶠ[𝓝 (r.listen s t).1] Ψ i :=
    Metric.eventually_nhds_iff.mp
      ((eventually_ne_nhds hr.time_ne).and
        (k.and (eventually_all.mpr fun i => tc.eventually (j i).eventually_nhds)))
  obtain ⟨K, δ, v, step, w, au⟩ := run ε pos

  -- Assemble precisely the Hall for listening.
  have hall : Hall u (K := K) ⟨δ, step⟩ v V Ψ r.z (r.listen s '' r.times m F) :=
    { event := ⟨_, it.time_mem, Trip.listen_time⟩
      valid := by rintro _ ⟨t, ht, rfl⟩; exact hs.valid _ (it.listen t ht).band
      signals := by rintro _ ⟨t, ht, rfl⟩; exact au.arc t ht
      play := by
        rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        exact (w.arc t ht).symm.imp_left fun h => h.2.change (b t h.1).2.2
      pluck i := d.pluck hs hr it e w au i (j i)
      reg i := .of_forall fun _ => (p i).contDiffAt
      detuned := by rintro i _ ⟨t, ht, rfl⟩; exact n i t ht
      key := ring.loud
      resounds := d.resounds g e w }
  exact (hall.listen hs hr it au pos
    (fun h => (b _ h).1 rfl) (fun e h => (b _ h).2.1 e rfl)
    (fun t ht h => (w.arc t ht).resolve_right fun a => h a.1)
    ((p _).add (p _)) ring).congr eq.symm

end

-- end internal

@[expose] public section

variable {u : Dark} {z : Z}

theorem StageOK.aff {c : Config} [c.Ready] {s : Station c} {R : ℝ} {m : Mode}
    (h : StageOK s R m u) {Φ : Fin 4 → ScalF} (hz : Strings s R m z Φ) :
    u.Aff z := /-impl-/
  conclude h h.silence hz

lemma Z.reg_q {G : Pt → Mat 4} (hg : TemporalAt ⊤ G z.1) (hn : z.2 ≠ 0) :
    CAt ⊤ (Z.q G) z := /-impl-/
  headQ_reg (timeQ_reg hg hn)

namespace Dark

variable {v w : 𝒲 VecF}

lemma Tuned.unique (h : u.Tuned z v) (g : u.Tuned z w) (hu : u.Valid z) :
    WEq v w z.1 := /-impl-/
  qX_unique hu.toReads (h.eqn.symm.trans g.eqn)

lemma Tuned.congr (h : u.Tuned z v) (hu : u.Valid z) (e : WEq w v z.1) :
    u.Tuned z w := /-impl-/
  ⟨e.left, h.eqn.trans (qX_congr hu.toReads e.symm)⟩

lemma Smooth.linear (h : u.Smooth z) (hu : u.Valid z)
    (hd : ∀ᶠ z' in 𝓝 z, ∃ᶠ z'' in 𝓝 z', u.Aff z'') :
    u.Linear z := /-impl-/
  smooth_linear h hu (hd.mono fun _ d => d.mono <| by
    rintro _ ⟨v, hv⟩
    exact ⟨v, hv.eqn⟩)

end Dark
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
