module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Shot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.RelaySpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Axial.Relay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthAffine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FourthProjection
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod

/-!
# Extending and encoding

Construct section maps (`Stage.port`): on each shot, extend each book
wave into the optical torus, take axial data and scale by price.
Around the section this extension captures the whole wave (on local
slab); we get narrow spectrum near the phase gradient at the spot,
and packet control after removal of the carrier.

* First work componentwise (`Beam`), then get the extension `launch`
  of each wave, then the section data (`enc` → `traced` → `port`).
* Verify spectral, localization and packet properties of this port.
* Finally `port_of_honest`: thanks to charge scaling and lamp approximation
  (`Shot.reading`), reduce the remaining property (sharp amplitude)
  to matching *unscaled* readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance
open Run Torus Axial
open Ep (K)
open Filter Topology
open scoped Accelerate

/-! ## Preliminaries -/

section Cut
/-- Isotropic cutoff at exponent e. -/
def cut {d : ℕ} [Cur] (e : ℝ) (o : X d) : X d → ℝ := fog {o} (K.val ^ (-e))

variable {d : ℕ} {a e : ℝ} {o x : ℋ (X d)}

private lemma cut_pos [Cur] (e : ℝ) : 0 < K.val ^ (-e) :=
  Real.rpow_pos_of_pos K.pos _

lemma cut_tame : K.Tame x e 0 (cut e o) := by
  constructor
  · evt []; exact fog_cAt (cut_pos e) _ _
  · refine ((fog_sym K.g (Ev.all (cut_pos e)) {o} x).cost (fun _ => ?_)).mono ?_ <;> dominance only

lemma cut_one (hx : K.Bd a (x-o)) (ha : a < -e) :
    Ev (cut e o =ᶠ[𝓝 x] (fun _ => 1)) := by
  have : Ev (‖x-o‖ ≤ K.val ^ (-e)) := by dominance only [hx, ha]
  evt [this]
  exact fog_eventually_one (cut_pos e) (Set.mem_singleton o) (by rwa [dist_eq_norm])

lemma cut_zero (hx : ¬ K.Bd (-e) (x-o)) : Ev (cut e o =ᶠ[𝓝 x] 0) := by
  have : Ev (2 * K.val ^ (-e) ≤ ‖x-o‖) := by dominance only [hx]
  evt [this]
  refine fog_eventually_zero (cut_pos e) ?_
  rintro _ rfl
  rwa [dist_eq_norm]
end Cut

def cis (r : ℝ) : ℂ := Complex.exp (Complex.I * r)

/-- Demodulation by a phase in radians. -/
def dechirp (φ : X 4 → ℝ) (f : Signal) : Signal :=
  fun x => cis (-φ x) * f x

private lemma cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  simp [cis, mul_add, Complex.exp_add]

lemma cis_dechirp (g : Signal) (φ : X 4 → ℝ) (x : X 4) :
    cis (φ x) * dechirp φ g x = g x := by
  rw [dechirp, ← mul_assoc, ← cis_add, add_neg_cancel]
  simp [cis]

lemma cast_scalar {b : ℝ} {r : ℋ ℝ} (h : K.Bd b r) : K.Bd b (Complex.ofReal r) :=
  .of_norm (by simp only [Complex.norm_real]; exact h.norm)

variable [Epoch] {R : Region} {k : Shape}

namespace Stage
variable (s : Stage R k)

section
variable [Cur] (L : Leg R) (i : R.Tile)

lemma cis_Φ (p : X 4) :
    cis (s.Φ L i p) = WKB.carrier (s.token L i).φ (s.token L i).M p := by
  simp [cis, Stage.Φ, WKB.carrier, mul_assoc]

lemma dechirp_wave {ι : Type} (A : X 4 → ι → ℂ) (j : ι) (p : X 4) :
    dechirp (s.Φ L i) (fun q => WKB.wave (s.token L i).φ (s.token L i).M A q j) p =
      A p j := by
  simp only [dechirp, WKB.wave, Pi.smul_apply, smul_eq_mul]
  rw [← s.cis_Φ, ← mul_assoc, ← cis_add, neg_add_cancel]
  simp [cis]

/-! ## Extending -/

/-- Compose the physical wave into optics, cut around the spot at
scale √h, then periodize. -/
def send (f : Signal) : Signal :=
  roll (fun x => cut (R.mesh/2) (L.spot i).x x • f (s.act.y x))

end

lemma lt_four {x : ℋ (X 4)} (hx : s.Local x) : Ev (‖x‖ < 4) := by
  dominance only [hx]

end Stage

variable {s : Stage R k} {L : ℋ (Leg R)} {i : ℋ R.Tile}
variable {x p : ℋ (X 4)}

section Send
local notation "o" => (Spot.x (L.spot i))

namespace Shot
variable (h : Shot s L i)
include h

private lemma projection (f : ℋ Signal) :
    K.Projection (R.mesh/2) {o} (fun x => f (s.act.y x)) (s.send L i f) :=
  Scale.projection_roll (by fees s)
    (by simp only [Set.mem_singleton_iff, forall_eq]; dominance only [h.small]) _

lemma germ_small (f : ℋ Signal) (hx : K.Bd (-R.mesh) (x-o)) :
    Ev (s.send L i f =ᶠ[𝓝 x] f ∘ s.act.y) := by
  refine (h.projection f).agrees (Ev.all (Set.mem_singleton o)) ?_
  simp only [dist_eq_norm]
  dominance only [hx, s.rates]

end Shot

/-- A scalar cylinder wave component from this shot. This includes its
germ support property and packet cap. -/
structure Beam (s : Stage R k) (L : ℋ (Leg R)) (i : ℋ R.Tile)
    (b : ℝ) (f : ℋ Signal) : Prop extends Shot s L i where
  track {p : ℋ (X 4)} : ¬ Ev (f =ᶠ[𝓝 p] 0) → Track L i p
  amp (p : ℋ (X 4)) : Cap p R.mesh b (dechirp (s.Φ L i) f)

namespace Beam
variable {b : ℝ} {f : ℋ Signal} (h : Beam s L i b f)
include h

local notation "sig" => (s.send L i f)

/-! For beams, this extension locally
(1) inherits the packet cap and
(2) captures the entire wave close to the section.
-/

lemma packet (hx : Frame L i x) :
    Cap x R.mesh b (dechirp (s.phase L i) sig) := by
  have hl := h.frame_local hx
  have ha := (s.swing_host hl (by fees s)).kthen (h.amp _)
  have hc : Cap x R.mesh 0 (cut (R.mesh/2) o) :=
    (cut_tame (e := R.mesh/2)).sym.kcost (by fees s)
  refine ((hc.ksmul ha).kmono (by rw [zero_add])).congr ?_
  evt [(h.projection f).germ (s.lt_four hl), s.off_y hl (h.frame_off hx)] with e hy
  filter_upwards [e, hy] with y ey ay
  simp only [dechirp, Function.comp_apply, Stage.phase, cut, ey, ay, mul_smul_comm]

/-- Capture around the section: on local slab, U within mesh
of the section. -/
lemma germ (hx : s.Local x) (ht : s.Time (s.act.y x 0))
    (hu : K.Bd (-R.mesh) (x 0 - L.u)) :
    Ev (sig =ᶠ[𝓝 x] f ∘ s.act.y) := by
  by_cases hz : Ev (f =ᶠ[𝓝 (s.act.y x)] 0)
  · evt [(h.projection f).germ (s.lt_four hx), hz, s.act_smooth hx] with e hz hc
    filter_upwards [e, hc.continuousAt.eventually hz] with y ey hy
    simp only [ey, Function.comp_apply, hy, Pi.zero_apply, smul_zero]
  · exact h.germ_small f (h.capture_y hx ht (h.track hz) hu)

/-- Localization to the spot at scale h, for U within mesh of the section. -/
lemma send_loc (hx : Ev (‖x‖ < 4)) (hu : K.Bd (-R.mesh) (x 0 - L.u))
    (hn : ¬ Ev (sig x = 0)) :
    K.Bd (-R.mesh) (x-o) := by
  obtain ⟨y, hy, hxy⟩ := (h.projection f).core hx (fun he => hn (he.mono fun e => e.self_of_nhds))
  have hm : Frame L i x := via hxy (same hy)
  have hl := h.frame_local hm
  have ht := s.belt_time (s.middle_belt (s.act_gap (h.frame_inner hm)))
  refine h.capture_y hl ht (h.track (fun he => hn ?_)) hu
  evt [he, h.germ hl ht hu] with he e
  exact e.self_of_nhds.trans he.self_of_nhds

/-! ## Spectrum

Removing the plane wave at spot gradient gives good cap, since
the combined phase is nearly stationary in the frame. Use
`Fourth.Projection` to confine spectrum near that gradient. -/

lemma modulated (hx : Frame L i x) :
    Cap x (s.m - δ) b (wave (-s.grad L i o) * sig) := by
  have hd : K.Bd (s.m - δ) (s.grad L i x - s.grad L i o) :=
    (h.grad_move hx).mono (by fees s)
  have hsw := via_affine (a := s.grad L i o) (h.phase hx) (fun j => hd.coord j)
    (by fees s) (by fees s)
  refine ((hsw.kcis.kmul ((h.packet hx).kcost (by fees s))).kmono
    (by rw [zero_add])).congr ?_
  evt []
  refine .of_forall (fun z => ?_)
  let φ := s.phase L i
  change _ = cis (φ z - z ⬝ᵥ s.grad L i o) * dechirp φ sig z
  rw [sub_eq_add_neg, add_comm, cis_add, mul_assoc, cis_dechirp, dotProduct_comm z, ← neg_dotProduct]
  rfl

lemma spectrum :
    (∀ x : ℋ (X 4), Cap x s.m b sig) ∧
    K.RegT sig ∧
    ∀ n : ℋ (Z 4), K.Spec sig n → K.Bd (s.m - δ) (lat n - s.grad L i o) := by
  obtain ⟨cap, reg, spec⟩ := (h.projection f).spectrum (θ := s.m - δ)
    (by fees s) (by fees s) b (fun _ => s.grad L i o)
    (fun _ hy => ⟨(h.grad here).kval, fun _ hx => h.modulated (via hx (same hy))⟩)
  refine ⟨cap, reg, fun n hn => ?_⟩
  obtain ⟨_, _, hk⟩ := spec n hn
  exact hk

/-- Thus the extension has both needed spectrum properties:
in strip, and tangential spectrum near marker momentum (`buff`). -/
lemma band : s.scene.strip.Band sig := by
  obtain ⟨_, reg, spec⟩ := h.spectrum
  refine ⟨reg, ?_⟩
  intro n hn
  have hd := spec n hn
  have hn' : K.Bd s.m (lat n) :=
    follow (hd.mono (by fees s)) (h.grad here).kval
  constructor
  · exact (hn'.coord _).mono (by fees s)
  · change K.Bd (s.m - δ/100) (lat n 1 - -s.bin.M)
    refine via ((apart hd 1).mono (by fees s)) (via (same h.grad_τ) ?_)
    simp only [sub_neg_eq_add]
    exact (h.good.nearτ h.mem).mono (by fees s)
  · intro j; exact (hn'.coord _).mono (by fees s)

lemma buff : s.scene.Buff (s.scene.Near (L.spot i).ξ) sig := by
  intro u _ n hn
  obtain ⟨_, reg, spec⟩ := h.spectrum
  obtain ⟨j, hj, hk⟩ := Scale.Spec.of_atU hn reg
  have hd := (spec _ hk).tail
  have hd' : K.Bd (s.m - δ) (lat n - (L.spot i).ξ) :=
    hd.congr (by
      evt [hj, h.grad_spot] with e g
      rw [← e, ← g]
      rfl)
  exact hd'.mono (by fees s)

end Beam
end Send

/-! ## Instantiation with book waves -/

abbrev Leg.pulse [Cur] (L : Leg R) (B : LitBook R k) (i : R.Tile) (f : Fiber k) : k.Field :=
  B.toBook.wave (L.atom i f)

/-- The extension of the column, before encoding or scaling. -/
def Stage.launch (s : Stage R k) [Cur] (B : LitBook R k) (L : Leg R)
    (i : R.Tile) (f : Fiber k) : Physical2 k Signal :=
  fun j => s.send L i fun p => L.pulse B i f p j

namespace Shot
variable (h : Shot s L i)
include h

section Wave
variable {ι : Type} [Fintype ι] {A : ℋ (X 4 → ι → ℂ)} {b : ℝ}

lemma track_wave
    (ha : WKB.Pack K Set.univ ((s.token L i).lot s.c.d).tube R.mesh b A)
    (hp : ¬ Ev (WKB.wave (s.token L i).φ (s.token L i).M A =ᶠ[𝓝 p] 0)) : Track L i p := by
  apply h.track_tube
  by_contra hn
  apply hp
  evt [ha.localize p (by evt []; trivial) (Ev.not_iff.mpr hn)] with e
  filter_upwards [e] with y hy
  simp only [WKB.wave, hy, Pi.zero_apply, smul_zero]

lemma beam_wave
    (ha : WKB.Pack K Set.univ ((s.token L i).lot s.c.d).tube R.mesh b A) (j : ι) :
    Beam s L i b (fun p => WKB.wave (s.token L i).φ (s.token L i).M A p j) := by
  refine ⟨h, ?_, ?_⟩
  · intro p hp
    refine h.track_wave ha (fun hn => hp ?_)
    evt [hn]
    filter_upwards [hn] with y hy
    exact congrFun hy j
  · intro p
    have cap : Cap p R.mesh b A := (ha.tame p (by evt []; trivial)).sym
    refine (cap.apply j).congr ?_
    evt []
    exact .of_forall (s.dechirp_wave L i A j)

end Wave

variable {B : ℋ (LitBook R k)} (hb : s.Lit B) (f : ℋ (Fiber k))
include hb

lemma track_pulse (hp : ¬ Ev (L.pulse B i f =ᶠ[𝓝 p] 0)) : Track L i p :=
  h.track_wave (h.works hb f).localized hp

lemma beam (j : Bool × k.Idx) : Beam s L i (100*s.m) (fun p => L.pulse B i f p j) :=
  h.beam_wave (h.works hb f).localized j

lemma band_launch (j : Bool × k.Idx) : s.scene.strip.Band (s.launch B L i f j) :=
  (h.beam hb f j).band

end Shot

/-! ## Encoded traces -/

namespace Stage
variable (s : Stage R k)

section
variable [Cur] (B : LitBook R k) (L : Leg R) (i : R.Tile) (f : Fiber k)

/-- Encoded (before section restriction and scaling). -/
def enc : Window.Signals k :=
  (design k).enc2 s.win.medium.ops (s.launch B L i f)

/-- Scaled trace signal, still in spacetime. -/
def traced (b : k.Pair) (j : Slot k b) : Signal :=
  (price s.x f : ℂ) • s.enc B L i f b j

/-- The section map, and its lamp (model). -/
def port : Port R k where
  data i f b j := atU L.u (s.traced B L i f b j)
  lamp := s.lamp B L

end

abbrev zone (x y : ℋ (X 4)) := Zone s.scene.strip cost x y

lemma zone_bd {x y : ℋ (X 4)} (h : s.zone x y) : K.Bd (-R.mesh) (y-x) :=
  h.1.mono (by fees s)

lemma price_bd (f : Fiber k) : K.Bd (6 * s.bill) (price s.x f) := by
  cases f with
  | inl j => exact (K.const_bd _).mono (by fees s)
  | inr t => exact (s.charge_mag t.1).1.mono (s.duty_le _)

lemma price_c (f : Fiber k) : K.Bd (6 * s.bill) (Complex.ofReal (price s.x f)) :=
  cast_scalar (s.price_bd f)

/-- Size loss allowed for encoding (or decoding). -/
def loss := penalty * (s.m + cost)

end Stage

lemma Leg.Good.u_buffer (h : Leg.Good s L) : Ev (L.u ∈ s.win.buffers) := by
  evt [h.ends, s.ready.entry, s.ready.exit] with he h₁ h₂
  rcases he with (⟨_, e⟩|⟨_, e⟩) <;> rwa [e]

namespace Shot
variable (h : Shot s L i)
include h

section Port
open scoped Price VPrice
variable {B : ℋ (LitBook R k)} (hb : s.Lit B) (f : Fiber k)
include hb

/-! The two spectrum properties and localization property pass to port data. -/

lemma traced_band (b : k.Pair) (j : Slot k b) : s.scene.strip.Band (s.traced B L i f b j) :=
  (s.scene.ok.closed.enc2 (design k) (h.band_launch hb f) b j).smul (s.price_c f).modt

lemma traced_buff (b : k.Pair) (j : Slot k b) :
    s.scene.Buff (s.scene.Near (L.spot i).ξ) (s.traced B L i f b j) :=
  fun u hu n hn => s.scene.enc2_buff (s.scene.wide_near _) (h.band_launch hb f)
    (fun j => (h.beam hb f j).buff) b j u hu n (Scale.Spec.of_csmul (s.price_c f).modt hn)

lemma ready : s.scene.Ready ((s.port B L).data i f) := by
  intro b j
  refine s.scene.inlet_of_band (h.traced_band hb f b j) ?_ _ h.good.u_buffer
  intro u hu n hn
  exact follow (Scale.Bd.mono (h.traced_buff hb f b j u hu n hn) (by fees s)) h.ξ_bd

lemma mic (b : k.Pair) (j : Slot k b) :
    s.scene.Mic (s.scene.Near (L.spot i).ξ) ((s.port B L).data i f b j) :=
  h.traced_buff hb f b j L.u h.good.u_buffer

lemma enc_bd (b : k.Pair) (j : Slot k b) (x : ℋ (X 4)) :
    K.Bd (100*s.m + s.loss) (s.enc B L i f b j x) :=
  (s.scene.ok.prices.enc (x := x) (h.band_launch hb f)
    (fun j y _ => ((h.beam hb f j).spectrum.1 y).kval) b j).center

lemma enc_loc {b : k.Pair} {j : Slot k b}
    (hx : Ev (‖x‖ ≤ Real.pi)) (hu : K.Bd (-R.mesh) (x 0 - L.u))
    (hn : ¬ K.Negl (s.enc B L i f b j x)) :
    K.Bd (-R.mesh) (x - (L.spot i).x) := by
  by_contra hfar
  apply hn
  intro a
  have hz : ∀ l, Axial.Local s.scene.strip cost x (a - s.loss) (s.launch B L i f l) := by
    intro l y hy
    have hd := s.zone_bd hy
    have hnrm : Ev (‖y‖ < 4) := by
      have hp : 0 < 4 - Real.pi := sub_pos.mpr Real.pi_lt_four
      have ht : Ev (‖y-x‖ < 4 - Real.pi) :=
        by dominance only [hd, show 0 < R.mesh by fees s, K.const_mag hp.ne', Ev.all hp]
      evt [hx, ht]
      vprice only [hx, ht]
    have he : Ev (s.launch B L i f l y = 0) := by
      by_contra hn
      exact hfar (via (reverse hd)
        ((h.beam hb f l).send_loc hnrm (via (apart hd 0) hu) hn))
    exact Scale.Bd.zero.congr (by evt [he]; exact he.symm)
  rw [← sub_add_cancel a s.loss]
  exact (s.scene.ok.prices.enc (h.band_launch hb f) hz b j).center

lemma loc {y : ℋ (X 3)} {b : k.Pair} {j : Slot k b} (hy : Ev (y ∈ cube 3))
    (hn : ¬ K.Negl ((s.port B L).data i f b j y)) :
    Leg.Near L i y := by
  have hn' : ¬ K.Negl (s.enc B L i f b j (X.cons L.u y)) :=
    fun he => hn ((s.price_c f).modt.mul_negl he)
  have hu : Ev (‖L.u‖ ≤ 1) := by dominance only [h.good.u_mag, s.ready.pos]
  have hx : Ev (‖X.cons L.u y‖ ≤ Real.pi) := by
    evt [hy, hu]
    rw [X.norm_cons]
    exact max_le (hu.trans (by price only [Real.pi_gt_three])) (norm_le_of_mem_cube hy)
  have ht := (h.enc_loc hb f hx (same (by evt []; rw [X.cons_zero])) hn').tail
  simpa only [Leg.Near, X.tail_sub, X.tail_cons] using ht

end Port

/-! ## Packet cap on port data

Use axial encoding on packets. Around the spot: `Calm` phase, `Quiet`
coefficients by agreement with host. Then the circuit bounds
give the packet cap on the encoded column, so also after scaling
and tracing.
-/

lemma calm (hx : Frame L i x) : Calm s.scene.strip R.mesh x (s.phase L i) where
  le := by fees s
  uc := (h.phase hx).uc
  grad j := ((h.grad hx).apply j).kcost (by fees s)

end Shot

namespace Stage
variable (s : Stage R k)

abbrev hostRegion [Cur] := s.win.patch ∩ {y | s.bin.deck.w < |y 0|}

lemma host_region {x : ℋ (X 4)} (hx : s.Local x) (hu : Ev (s.bin.deck.w < |x 0|)) :
    Ev (x ∈ s.hostRegion) := by
  evt [s.inside hx, hu] with g hu
  exact ⟨Metric.mem_ball.mpr (by rwa [dist_zero_right]), hu⟩

private lemma basic_cap (hx : s.Local x) {z : Coef} (hz : Basic z) :
    Cap x R.soft 0 (z.val s.host) := by
  induction hz with
  | tagged hz =>
    exact ((s.valid.stage.tagged _ _ hz).slow x (s.dom hx)).mono (by dominance only)
  | inv =>
    refine (Gauge.Sym.kfixed (1 : ℝ)).congr ?_
    evt [s.host_chart.valid, s.host_chart.depth, s.hostDom hx] with g e d
    filter_upwards [g.open_dom.mem_nhds d] with y hy
    rw [Coef.val_mk _ _ s.host g hy]
    change (s.host.depth y)⁻¹ = 1
    rw [e _ hy, inv_one]
  | mul _ _ ha hb =>
    simp only [Coef.val_mul]
    exact (ha.kmul hb).kmono (by rw [zero_add])
  | add _ _ ha hb =>
    simp only [Coef.val_add]
    exact ha.add hb

private lemma coef_cap (hx : s.Local x) (z : Coef) :
    Cap x R.soft ((z.cost + 1 : ℝ) * cost) (z.val s.host) := by
  have c : Cap x R.soft (cost * z.cost) (z.val s.host) :=
    ((s.valid.stage.grade _ _ z.grade).slow x (s.dom hx)).mono
      (s.ready.cost.1.pow z.cost).dom
  exact c.kmono (by fees s)

lemma quiet (hx : s.Local x) (hu : Ev (s.bin.deck.w < |x 0|)) :
    Quiet s.scene.strip cost s.win.medium R.mesh x := by
  have transfer {f g : ℋ (X 4 → ℝ)} {b : ℝ}
      (hf : Cap x R.soft b f)
      (he : ∀ [Cur], s.win.medium.Agrees s.host s.hostRegion → Set.EqOn g f s.hostRegion) :
      Cap x R.mesh b g := by
    refine (hf.kcost (by fees s)).congr ?_
    evt [s.scene.agrees_host, s.host_region hx hu] with h hx
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact he h hy
  constructor
  · exact fun z => transfer (s.coef_cap hx z) (fun h => h.coef z)
  · exact fun hz => transfer (s.basic_cap hx hz) (fun h => h.coef _)
  · intro i j
    have c : Cap x R.soft 0 (fun y => (s.host.J y).inv) :=
      (s.valid.stage.bounds.jac_inv.slow x (s.dom hx)).mono (by dominance only)
    exact transfer ((c.apply j).apply i) (fun h => h.reg _ _)
  · intro i
    exact transfer ((s.host_fr hx 0).apply (screen i)) (fun h => h.beta _)
  · intro i
    exact transfer ((s.host_fr hx 1).apply i) (fun h => h.l _)
  · intro i j
    exact transfer ((s.host_fr hx (screen i)).apply (screen j)) (fun h => h.e _ _)

def packetBill (bj : Main k) : ℝ :=
  100*s.m + ((design k).encoder (ofLex bj.1).2 bj.2).charge * (s.m + cost)

end Stage

namespace Shot
variable (h : Shot s L i) {B : ℋ (LitBook R k)} (hb : s.Lit B)
variable (f : Fiber k) (b : k.Pair) (j : Slot k b)
include h hb

lemma enc_packet (hx : Frame L i x) :
    Cap x R.mesh (s.packetBill ⟨b, j⟩) (dechirp (s.phase L i) (s.enc B L i f b j)) :=
  Circuit.packet (a := 100*s.m) (u := physicalCopy (s.launch B L i f) (ofLex b).1)
    s.scene.ok (h.calm hx) (s.quiet (h.frame_local hx) (h.frame_off hx))
    ((design k).encoder _ j) (fun _ => h.band_launch hb f _)
    (fun _ => (h.beam hb f _).packet hx)

open scoped ComplexConjugate in
lemma trace_cap {y : ℋ (X 3)} (hy : Leg.Near L i y) :
    Cap y R.mesh (6*s.bill + s.packetBill ⟨b, j⟩)
      (fun z => conj (L.carr s.bin i f z) * (s.port B L).data i f b j z) := by
  have hs : Swing y R.mesh (-R.mesh) (X.cons L.u) :=
    ((Gauge.Drift.const L.u).prodMk (Gauge.Drift.kid _)).clm
      (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  refine ((Gauge.Sym.kconst (s.price_c f)).kmul
    (hs.kthen (h.enc_packet hb f b j (broaden (h.section_bd hy))))).congr ?_
  evt []
  apply Eventually.of_forall
  intro z
  let x := X.cons L.u z
  have e : conj (L.carr s.bin i f z) = cis (-s.phase L i x) := by
    change conj (WKB.carrier (s.token L i).φ (s.token L i).M (s.host.y x)) = _
    rw [← s.cis_Φ]
    simp [Stage.phase, cis, ← Complex.exp_conj]
  beta_reduce
  rw [e]
  exact mul_left_comm _ _ (s.enc B L i f b j x)

end Shot

/-! ## Separation by charge

The remaining input needed to match the two port representations is
*unscaled*. We isolate two clauses: diagonal agreement with the physical
reading, and no feedback to earlier blocks.
-/

namespace Stage
variable (s : Stage R k)

/-- For this column and location: diagonal agreement, no feedback. -/
structure Honest (B : ℋ (LitBook R k)) (L : ℋ (Leg R)) (i : ℋ R.Tile)
    (x : ℋ (X 4)) (b : k.Pair) (j : Slot k b) : Prop where
  along (l : Slot k b) :
    K.Bd (-s.m) (s.enc B L i (.inr ⟨b, j⟩) b l x - s.read B L i b j x l)
  earlier (c : k.Pair) (hc : c < b) (l : Slot k c) :
    K.Negl (s.enc B L i (.inr ⟨b, j⟩) c l x)

/-- The surge is big enough to absorb axial losses. -/
abbrev Rich := s.loss ≤ s.bill / 1000

private def unscale [Cur] (B : LitBook R k) (L : Leg R) (i : R.Tile)
    (x : X 4) (f : Fiber k) (b : k.Pair) : Slot k b → ℂ :=
  fun j => (charge s.x b)⁻¹ • price s.x f • s.enc B L i f b j x

end Stage

namespace Shot
variable (h : Shot s L i) {B : ℋ (LitBook R k)} (hb : s.Lit B)
variable (hx : K.Bd (-R.mesh) (x - (L.spot i).x))
include h hb hx

private theorem color_small (b : k.Pair) {z : ℋ (Slot k b → ℂ)} (hd : K.Bd (-s.m) z) :
    K.Bd (-δ/2000) (s.sqrtMass L i x • s.color B b z) :=
  ((h.sqrtMass_bd (broaden hx)).smul ((s.balanced hb b).1.clm_apply hd)).mono (by fees s)

/-- Compare scaled column data to the lamp model. Diagonal: prices
cancel, combine encoder accuracy with `reading`. Otherwise the model
vanishes: for input earlier than output use the charge gap, for input
later use no-feedback. -/
private theorem model_estimate (hs : s.Rich)
    (hon : ∀ b j, s.Honest B L i x b j) (f : Fiber k) (b : k.Pair) :
    K.Bd (-δ/2000)
      (s.sqrtMass L i x • s.color B b (s.unscale B L i x f b) - s.model B L i f b x) := by
  by_cases hd : ∃ j, f = .inr ⟨b, j⟩
  · obtain ⟨j, rfl⟩ := hd
    refine via ?_ ((h.reading hb b hx j).mono (by fees s))
    simp only [← smul_sub, ← map_sub]
    refine h.color_small hb hx b (.pi (fun l => ?_))
    refine ((hon b j).along l).congr ?_
    evt [(s.charge_mag b).2.ne_zero] with g
    rw [Pi.sub_apply, Stage.unscale, price, inv_smul_smul₀ g]
  · have off (j) : f ≠ .inr ⟨b, j⟩ := fun e => hd ⟨_, e⟩
    have hz [Cur] := s.model_zero B L i f b off x
    simp only [hz, sub_zero]
    refine h.color_small hb hx b (.pi (fun l => ?_))
    unfold Stage.unscale
    have he := h.enc_bd hb f b l x
    have hi := (s.charge_mag b).inv.1
    unfold Stage.Rich at hs
    rcases f with _ | ⟨c, j⟩
    · simp only [price, one_smul]
      exact (hi.smul he).mono (by fees s [hs, s.duty_ge b])
    · simp only [price]
      have hc := (s.charge_mag c).1
      rcases lt_trichotomy c b with g|rfl|g
      · exact (hi.smul (hc.smul he)).mono (by fees s [hs, s.duty_gap g])
      · exact (off j rfl).elim
      · dominance only [hi, hc, (hon c j).earlier b g l]

end Shot

/-- The port is lit if all columns are honest around their spots. -/
theorem Stage.port_of_honest {B : ℋ (LitBook R k)} (hs : s.Rich) (hb : s.Lit B)
    (g : Leg.Good s L)
    (hon : ∀ (i : ℋ R.Tile) (x : ℋ (X 4)), Shot s L i →
      K.Bd (-R.mesh) (x - (L.spot i).x) → ∀ b j, s.Honest B L i x b j) :
    Port.Lit s (s.color B) L (s.port B L) := by
  have f {i : ℋ R.Tile} (hi : Ev (i ∈ L.tiles)) : Shot s L i := ⟨g, hi⟩
  constructor
  · exact fun hi => (f hi).bound hb
  · intro i hi b
    evt [(f hi).display hb b] with hd; exact hd.forward
  · intro i hi b
    evt [(f hi).display hb b] with hd; exact hd.backward
  · exact fun hi => (f hi).ready hb
  · exact fun hi => (f hi).mic hb
  · exact fun hi hy a _ _ => (f hi).loc hb a hy
  · obtain ⟨c, hc⟩ := (Set.finite_range s.packetBill).bddAbove
    refine ⟨6*s.bill+c, fun i y hi hy a b j =>
      ((f hi).trace_cap hb a b j hy).kmono ?_⟩
    exact add_le_add le_rfl (hc (Set.mem_range_self _))
  · intro i y hi hy
    have h := f hi
    have hx := h.section_bd hy
    exact h.model_estimate hb hx hs (hon i _ h hx)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
