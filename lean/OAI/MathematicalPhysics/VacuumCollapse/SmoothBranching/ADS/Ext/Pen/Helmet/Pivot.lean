module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet.Desk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerHelmet

/-!
# Grammar insertion of the ordinary pen

Here we add the hard and mask axes, inserting over the thermal
(tile) layer with the help of our aperture classes (prisms). Compare
the chirp construction (ADS bchirp, especially running kernels,
dormant waves; breact, nested layers).

* Transmission test: admissibility at earlier edges. We demodulate
  as in Helmet.Optics, using a transverse speed field admissible
  for micro-local testing (the web), and apply pulse transmission.
* Pivot: insertion by hot atoms; we get the new theory.
* Glint: the aperture decomposition and operations needed by
  the pen compiler. In a counted grade, pure-axis members decompose
  as sums of aperture waves (sparks). For membership tests we use
  normality and the wing, lane and frequency projections of
  Helmet.Core. The operations follow via closure of prisms, in
  particular their ringing and seeding criteria.
* Step: chain conditions of Score. We also give bonus footprint
  rules.
* Agreement: in a no-payment regime we preserve agreement between
  cases (assuming locally twinned pens and agreement going in).

This proves the helmet contract for the exterior expansion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Desk

open DSL ZoomCalc Copper
open Score (Cases Board)

-- We keep instance parameters uniform in these internal lemmas.

set_option linter.unusedSectionVars false

variable [Zoom] {t : Tune} {σ β ρ : Type} {s : Staff}
variable [Finite ρ] [SpotTheory] [Stave.ShadeTheory] [Axis.ButtonTheory] [HullTheory]
  [IntegrationTheory] [ArcTheory] [Stave.Theory] [ElemTheory] [ChartTheory] [PulseTheory]
variable {D : Desk t σ β ρ s}
variable {I I' : Address s} {q q' : D.Tk} {d d' : MI σ}
  {e : Bool} {i : s.Lane} {ℓ : Label} {y y' : Sheet β t.key ρ} {f : Copper.Profile t β ρ}
  {a : Cases β ρ} {θ θ' ψ : Clocks t.key} {x x' : Spot}

local notation "Prof" => Copper.Profile t β ρ
local notation "Sheets" => Sheet β t.key ρ
local notation "Clk" => Clocks t.key

/-! ## Transmission test -/

section Transmission

variable (D) (A : Palette β ρ)

def speed (e : Bool) (a : Cases β ρ) (x : Spot) :=
  ((D.snap a).wing e).speed (A.velocity a.1 a.2) (D.snap a).nom x.z x.a

def spider (e : Bool) : Prof :=
  arrange (fun a _ x => D.speed A e a x)

/-- Transverse speed field. -/
def web (b : β) (z : Site t.key ρ) := (D.beam (D.spider A) b z).re

theorem web_jog (b θ τ v u) :
    D.web A b (D.jog θ τ, v, u) = D.web A b (θ, v, u) := by
  dsimp only [web, beam, radio]
  rw [D.jog_tile]
  rfl

theorem spider_good (ha : D.r.Admires D.o A) (e) : Hull.Good (D.spider A e) := by
  intro b
  obtain ⟨_, _, _, _, _, _, quality⟩ := ha.quality
  have i : Lifts (fun z : Clk × (ρ → K) × Spot => z) := .id
  have jac := (i.snd.snd.fst.pair (i.snd.fst.pair i.snd.snd.snd.fst)).post
    (D.varies b e).jac.lifts
  have hit := i.snd.fst.pair (i.snd.post ((D.family b).lifts.hit e))
  have nom := hit.post (D.sound.good b).stave.nominal.lifts
  have mov := nom.mulVec (hit.post (quality.vision.velocity_lifts b))
  have w := (LiftsOn.sum (s := Finset.univ)
    (fun i _ => (jac.entry i 3).mul (mov.apply i))).neg.ofK
  exact w

theorem lifts_web (ha : D.r.Admires D.o A) (b) : Lifts (D.web A b) :=
  (D.good_beam (D.spider_good A ha) b).re

private theorem speed_eq
    (hh : (D.snap a).hit e x = (D.snap a).hit e x')
    (hj : ((D.snap a).wing e).jac x.z x.a = ((D.snap a).wing e).jac x'.z x'.a) :
    D.speed A e a x = D.speed A e a x' := by
  unfold speed Wing.speed
  unfold Snap.hit at hh
  rw [hh, hj]

theorem web_at (hw : D.Wild e a θ x) (hx : (D.snap a).face e x) :
    D.web A a.1 (θ, a.2, (D.snap a).hit e x) = D.speed A e a x := by
  obtain ⟨z, hz, hf⟩ := hw.adjust_on (I := .mask e) hx
  rw [hz.hit e, D.speed_eq A (hz.hit e) (hz.jac e)]
  have mask : (D.snap a).maskFoot e ((D.snap a).hit e z) (θ D.p.tile 0) :=
    ⟨z, rfl, hf.tile, hf.face⟩
  change ((D.beam (D.spider A)).slice a (θ, (D.snap a).hit e z)).re = _
  rw [beam_at (v := (D.speed A e a z : KC)) mask]
  · exact KC.ofK_re _
  intro x' hx' hh
  have sp := D.spot a
  have deck := sp.compare (q := z) (e := e) ⟨rfl, hf.tile, hf.mask⟩
    (sp.face hf.face).lit ⟨hh, hx'.tile, hx'.mask⟩ (sp.face hx'.face).lit
  have eq := D.speed_eq A hh (((D.rich e a).twins deck.mate).jac deck.z)
  rw [eq]
  rfl

variable {D A}

theorem Prism.probe (hy : D.Prism q d I y) (ha : D.r.Admires D.o A)
    {ζ} (hu : UniformZ A.band ζ)
    (hs : ∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1 / 2) 2) (n) (m κ : K) :
    D.Prism q d I (fun b z =>
      flare n ((A.chart b z.2.1).pad z.2.2) * ζ (κ * D.web A b z / m) * y b z) := by
  let probe : Sheets := fun b z =>
    flare n ((A.chart b z.2.1).pad z.2.2) * ζ (κ * D.web A b z / m)
  have supp (x) (hne : ζ x ≠ 0) : |x| ≤ 2 := by
    obtain ⟨l, u⟩ := hs x hne
    rwa [abs_of_nonneg ((by norm_num : (0 : K) ≤ 1/2).trans l)]
  refine ⟨hy.gate, Prism.mul_left_lit hy.lit probe, _,
    hy.station.test hy.wave ha hu supp n (m / κ), ?_⟩
  intro a θ ψ x ht hw hx
  change flare n _ * ζ (κ * D.web A _ _ / m) *
    y.slice a (θ, (D.snap a).hit I.wing x) = _
  rw [D.web_at A hw hx.face, hy.stamp ht hw hx, mul_left_comm]
  rw [mul_comm κ, ← div_div_eq_mul_div]
  rfl

theorem Glide.web {g : K → K4} (G : Glide D a θ e g)
    (hd : difZ g 0 1 = A.velocity a.1 a.2 (g 0)) :
    D.web A a.1 (θ, a.2, g 0) = G.vel := by
  have hw : D.Wild e a θ (G.spot 0 G.cm) := G.dock.wild rfl rfl
  rw [G.vel_eq hd, ← G.hit mem_disc_self G.cm, D.web_at A hw G.face]
  rfl

theorem Glide.vel_low {g} (G : Glide D a θ e g)
    (ha : D.r.Admires D.o A) (hd : difZ g 0 1 = A.velocity a.1 a.2 (g 0))
    (hp : Stave.Bright ((A.chart a.1 a.2).pad (g 0))) :
    Low (4 * D.o.gear.pitch) G.vel := by
  obtain ⟨_, _, against⟩ := ha.against
  rw [G.vel_eq hd]
  rw [← G.hit mem_disc_self G.cm] at hp
  have face := (D.spot a).face G.face
  refine (against.wing e).low ?_ face.lit hp
  have band := face.band
  unfold Stave.Gear.band at band ⊢
  split
  next tiled =>
    rw [ite_eq_left tiled] at band
    obtain ⟨k, hk, l, r⟩ := band
    have pos := D.sound.aligned.valid.port_pos.le
    exact ⟨k, hk, (mul_le_mul_of_nonneg_right (by norm_num) pos).trans l,
      r.trans (mul_le_mul_of_nonneg_right (by norm_num) pos)⟩
  · trivial

theorem band (ha : D.r.Admires D.o A) : A.band ≤ D.k.w 0 :=
  ha.band.trans (((le_add_of_nonneg_right D.sound.aligned.valid.cost_nonneg).trans
    D.sound.commission.band).trans D.sound.commission.entry)

/-- Action and rates for this kind of prism. -/
structure Wheel (q : D.Tk) (d : MI σ) (I : Address s)
    (act : Pulse.Action t.key) (κ : K) (r s : ℝ) : Prop where
  jog : ∀ (τ : K) (θ : Clk), (θ + τ • act.vel) D.p.tile = θ D.p.tile
  web : ∀ A τ b z, D.web A b (act.shift τ z) = D.web A b z
  fast : D.k.w 21000 ≤ r
  gap : r + D.k.w 0 < s
  low : ∀ {v}, Low (4 * D.o.gear.pitch) v → Low (-s) (κ * v)
  hol {y : Sheets} : D.Prism q d I y → ∀ {a θ g} (G : Glide D a θ I.wing g),
    Hol (fun δ => act.act (-(κ * G.vel * δ)) y a.1 (θ, a.2, g δ)) (disc r 0)
  rotate {w : ℝ} : w ≤ D.o.U → Pulse.Rotate act w (D.Prism q d I)
  signal {y : Sheets} : D.Prism q d I y → I.Only D.r y → Pulse.Signal act y

local notation "σw(" d "," n ")" => Key.w (Desk.k d) n

local notation "hardFee(" d ")" => (2 * σw(d, 400000) + σw(d, 200000))
local notation "maskFee(" d ")" => (2 * σw(d, 400000) - σw(d, 120000))
local notation "hardR(" d ")" => (hardFee(d) - σw(d, 180000))
local notation "maskR(" d ")" => (maskFee(d) - σw(d, 50000))

theorem wheel_exists (gate : D.Gate q d I) :
    ∃ act κ r s, Wheel q d I act κ r s := by
  cases I with
  | mask e =>
    refine ⟨D.maskAction, D.o.mill.ratio, maskR(D), maskFee(D) - D.k.w 30000,
      ?_, ?_, by penfee [], by penfee [], ?_, fun hy _ _ _ G => G.mask hy,
      fun h => rotate h, fun hy => hy.signal⟩
    · intro τ θ
      simp [maskAction, Function.update_of_ne D.p.mask_lt_tile.ne']
    · rintro A τ b ⟨θ, v, u⟩
      rw [mask_shift, web_jog]
    · exact fun hv => (D.exact_ratio.low.mul hv).mono (by penfee [D.pitch])
  | hard e i ℓ =>
    refine ⟨.carrier _, D.tone i ℓ, hardR(D), hardFee(D) - D.k.w 170000,
      ?_, ?_, by penfee [], by penfee [], ?_, fun hy _ _ _ G => G.hard hy,
      fun _ => Pulse.rotate_carrier (stable gate),
      fun _ _ => Pulse.signal_carrier _⟩
    · simp [Pulse.Action.carrier]
    · intros; rw [Pulse.Action.shift_carrier]
    · exact fun hv => ((low_tone gate).mul hv).mono (by penfee [D.pitch])

variable {act : Pulse.Action t.key} {κ : K} {r v : ℝ}

theorem Wheel.beat (w : Wheel q d I act κ r v) (ha : D.r.Admires D.o A)
    (hy : D.Prism q d I y) {g} (hg : Easy (D.k.w 100) g 0)
    (hd : difZ g 0 1 = A.velocity a.1 a.2 (g 0)) (hp : Stave.Bright ((A.chart a.1 a.2).pad (g 0))) :
    let u := κ * D.web A a.1 (θ, a.2, g 0)
    Pulse.Beat r v u (fun δ => act.act (-(u * δ)) y a.1 (θ, a.2, g δ)) := by
  dsimp only
  by_cases hz : D.Harbor a.1 I.wing (D.port a θ (g 0))
  · obtain ⟨j, hj⟩ := hz.dock
    let G : Glide D a θ I.wing g := ⟨hg, j, hj⟩
    rw [G.web hd]
    exact Or.inl ⟨w.low (G.vel_low ha hd hp), w.hol hy G⟩
  · refine Or.inr (fun δ hδ => ?_)
    have hm := D.small_port a θ hg (disc_anti w.fast hδ)
    unfold Pulse.Action.act
    refine mul_eq_zero_of_right _ ?_
    by_contra h
    refine hz ((harbor_iff (disc_anti (by penfee []) hm)).mpr ?_)
    let t : K := -(κ * D.web A a.1 (θ, a.2, g 0) * δ)
    exact hy.in_harbor (θ := θ + t • act.vel) h (by rw [w.jog]; rfl)

private theorem trajectory (ha : D.r.Admires D.o A) {b v l z}
    (hl : Stave.Bright (Pulse.light A b v l z)) :
    let g := fun δ => (A.chart b v).pos ((A.warp b v).unbend (l, z + δ))
    Easy (D.k.w 100) g 0 ∧ difZ g 0 1 = A.velocity b v (g 0) ∧
      Stave.Bright ((A.chart b v).pad (g 0)) := by
  intro g
  obtain ⟨w, η, cost, hw, he, _, h⟩ := ha.quality
  let a := (A.warp b v).unbend (l, z)
  have hp : 0 < (A.chart b v).light a := hl.pos
  have g0 : g 0 = (A.chart b v).pos a := by simp only [g, a, add_zero]
  have c := h.vision.chart b
  have p := h.vision.warp b
  rw [g0, (c.rich v).pad_at hp]
  refine ⟨?_, ?_, hl⟩
  · let S := disc (D.k.w 100) (0 : K)
    let k := fun δ => (v, l, z + δ)
    have hk : Hol k S := (Hol.const v).pair ((Hol.const l).pair ((Hol.const z).add Hol.id))
    have m : Set.MapsTo k S (disc (w + η + w) (v, l, z)) := by
      intro δ hδ
      have hδ' : δ ∈ disc (w + η + w) 0 :=
        disc_anti (by
          change w ≤ D.k.w 0 at hw
          change η ≤ D.k.w 0 at he
          penfee [hw, he]) hδ
      refine High.pair mem_disc_self (High.pair mem_disc_self ?_)
      change High _ (δ - 0) at hδ'
      simpa [k] using hδ'
    have ee : 0 ≤ w + η := add_nonneg h.nonneg h.fee
    have m' := (p.maps_unbend ee _).comp m
    have hh := (p.unbend.hol (v, l, z)).comp hk
      (fun _ hu => disc_anti (le_add_of_nonneg_left ee) (m hu))
    have hg := (c.embark.hol (v, a)).comp hh
      (fun _ hu => disc_anti (le_add_of_nonneg_right h.fee) (m' hu))
    refine ⟨hg.snd, fun hδ => ?_⟩
    rw [g0]
    have hv : Visible ((A.chart b v).light a) := visible_iff.mpr hl
    exact (High.snd (c.maps_embark le_rfl hv (m' hδ))).price.mono h.nonneg
  · have rate := h.vision.velocity_dif hp
    have slope : (A.warp b v).slope a = z := (p.rich v).slope_aff ..
    dsimp only at rate
    rw [slope] at rate
    refine (difZ_congr_line ?_).trans rate
    exact Filter.Eventually.of_forall fun _ => by rw [zero_add]; rfl

theorem Wheel.micro (w : Wheel q d I act κ r v) (ha : D.r.Admires D.o A)
    (hy : D.Prism q d I y) :
    Pulse.Micro act r v A (D.Prism q d I) y := by
  intro n
  refine ⟨(fun b z => κ * D.web A b z),
    (fun b => (LiftsOn.const κ).mul (D.lifts_web A ha b)), ?_, ?_, ?_⟩
  · intros; rw [w.web]
  · exact fun hu hs _ _ h => h.probe ha hu hs _ _ _
  · intro b v l
    obtain ⟨s, η, c, hs, _, _, h⟩ := ha.quality
    change s ≤ D.k.w 0 at hs
    refine Or.inr ⟨Pulse.cheap h (by penfee [w.fast, hs])
      (by penfee [w.fast, hs, band ha]) .., ?_⟩
    intro z hz θ
    obtain ⟨hg, hd, hp⟩ := trajectory ha (bright_flare hz)
    have beat := w.beat (θ := θ) (a := (b, v)) ha hy hg hd hp
    rw [add_zero] at beat
    exact beat

theorem down (D : Desk t σ β ρ s) : MI.Down D.B.D :=
  (D.post.theory.sound 0).down

theorem basis (D : Desk t σ β ρ s) : BasisSet (D.J 0).base := by
  obtain ⟨_, h⟩ := D.input.uniform
  exact (D.post.theory.sound 0).basisSet fun _ hf => h D.down.zero hf

theorem crew (gate : D.Gate q d I) : Crew (D.J 0).base (D.Prism q d I) where
  toStable := stable gate
  dx hf := hf.dx
  hol hf b z := ⟨_, (hf.uniform b).hol z⟩
  mul hc hf := by
    have pos : 0 < q := ⟨bot_le, fun h => Nat.not_le_of_gt gate.active.enabled (h _)⟩
    have r := hf.mul_thermal pos D.down.zero ((D.output.link 0).lift D.down.zero hc)
      (by rw [zero_add]; exact gate.degree)
    rwa [zero_add] at r

theorem Prism.edge (hy : D.Prism q d I y) (ho : I.Only D.r y)
    (ha : D.r.Admires D.o A) {op} (hop : op ∈ A.edges) :
    D.Prism q d I (op y) := by
  obtain ⟨_, _, _, _, w⟩ := wheel_exists hy.gate
  obtain ⟨_, _, _, _, _, _, h⟩ := ha.quality
  obtain ⟨_, le, installed⟩ := ha.installed
  refine Pulse.transmit h D.basis (installed.mono ?_) le (crew hy.gate) hy
    (w.rotate ha.band) (w.signal hy ho) (w.micro ha hy) ?_ hop
  · exact fun _ hf => D.holds D.down.zero (D.sound.air hf)
  · exact (add_le_add le_rfl (band ha)).trans_lt w.gap

end Transmission

/-! ## Pivot -/

variable (D)

def pivot : Pivot t.Color Bool D.B.cap σ β t.key ρ where
  w := D.B.count
  U := {j | D.p.packet ≤ j.packet}
  color := D.p.wing
  T := D.T
  A e q d y := ∃ I, I.wing = e ∧ D.Prism q d I y ∧ I.Only D.r y

abbrev mid := Set.Iio D.p.tile
abbrev pre := D.p.packet.pre
abbrev edges := D.B.earlier (Set.Iio D.p.packet)
abbrev fee := D.r.room.fee
abbrev width := max D.fee D.B.w

theorem axis_lt (I : Address s) : I.axis D.r ∈ D.mid := by
  cases I
  · exact D.p.hard_lt_tile
  · exact D.p.mask_lt_tile

theorem fee_prism : D.k.w 500000 ≤ D.fee := by
  change _ ≤ D.k.w _
  penfee []

theorem fee_tile : 2 * D.S.gear.pitch ≤ D.fee := by
  change 2 * D.o.gear.pitch ≤ D.k.w _
  penfee [D.pitch]

variable {D}

private theorem uniform_mono {w v : ℝ} (hu : ∀ b, UniformZ w (y b)) (hv : w ≤ v) :
    ∀ b, UniformZ v (y b) :=
  fun b => ⟨(hu b).lifts, fun z => ((hu b).hol z).mono (disc_anti hv)⟩

theorem Prism.fee (hy : D.Prism q d I y) :
    ∀ b, UniformZ D.fee (y b) :=
  uniform_mono hy.uniform D.fee_prism

theorem cool (hd : d ∈ D.B.D) (hy : D.T q d y) : D.J q d (Tile.mean D.p y) :=
  (((D.output.frame q hd).decode y).mp hy).2.2.1

theorem thermal_fee (hd : d ∈ D.B.D) (hy : D.T q d y) :
    ∀ b, UniformZ D.fee ((y - Tile.mean D.p y) b) :=
  uniform_mono ((D.output.frame q hd).uniform hy) D.fee_tile

theorem thermal_width (hd : d ∈ D.B.D) (hy : D.T q d y) :
    ∀ b, UniformZ D.width (y b) := by
  have h := D.post.vigil.uniform hd (D.post.theory.mono le_top hd (cool hd hy))
  rw [← sub_add_cancel y (Tile.mean D.p y)]
  exact (Hull.stable_uniform D.width).add
    (uniform_mono (thermal_fee hd hy) (le_max_left ..)) (uniform_mono h (le_max_right ..))

theorem Prism.blend (hy : D.Prism q d I y) : D.pivot.blend I.wing q d y := by
  cases I
  · exact Hull.mem (.inr ⟨_, rfl, hy, hy.only⟩) hy.good
  · obtain ⟨z, hz, hp, ho⟩ := hy.split
    rw [← sub_add_cancel y z]
    exact Hull.add (Hull.mem (.inr ⟨_, rfl, hp, ho⟩) hp.good)
      (Hull.mem (.inl hz) (fun b => (thermal_width hy.gate.degree hz b).lifts))

theorem valid (D : Desk t σ β ρ s) :
    D.pivot.Valid D.B.D D.pre D.mid D.edges D.width where
  counts := D.ok.counts
  suffix_U := fun _ _ h hg => le_trans hg (Tune.Item.packet_le h)
  current _ := le_refl D.p.packet
  cut := D.p.packet.lower_pre
  sub := fun _ h => Tune.Item.lt_of_packet h
  theory := D.output.theory
  normal he := by
    obtain ⟨_, ha, hop⟩ := D.sound.commission.earlier he.1 he.2
    obtain ⟨_, _, _, _, _, _, h⟩ := ha.quality
    exact h.vision.normal_edge hop
  earlier {j _} he := show ¬ D.p.packet ≤ j.packet from not_le.mpr he.1
  uniform_T := thermal_width
  uniform_A _ _ := by
    rintro ⟨_, _, hy, _⟩
    exact uniform_mono hy.fee (le_max_left ..)
  free_A _ _ := by
    rintro ⟨I, _, _, ho⟩ b
    refine (ho b).free.mono (fun _ h => ?_)
    cases I <;> exact Tune.Item.lt_of_packet h
  osc_A _ _ := by
    rintro ⟨I, _, _, ho⟩
    exact funext fun b => (ho b).before_eq_zero (isLowerSet_Iio _) (D.axis_lt I)
  mono_A _ ha le _ := by
    rintro ⟨I, rfl, hy, ho⟩
    exact ⟨_, rfl, hy.mono le ha, ho⟩
  mul_self _ hd := by
    rintro ⟨I, rfl, hy, _⟩ ⟨I', _, hy', _⟩
    obtain ⟨_, hw, h⟩ := hy.product hy' hd
    rw [← hw]
    exact h.blend
  mul_T _ hlt hd hy := by
    rintro ⟨I, rfl, hp, _⟩
    exact (hp.mul_thermal hlt (D.down.mem hd (fun _ => Nat.le_add_right ..)) hy hd).blend
  mul_other hn _ _ _ := by
    rintro ⟨_, rfl, hy, _⟩ ⟨_, rfl, hy', _⟩
    exact mul_wing hy.lit hy'.lit hn
  dx_A _ _ := by
    rintro ⟨_, rfl, hy, _⟩ k
    exact (hy.dx k).blend
  edge_A he _ _ := by
    rintro ⟨_, rfl, hy, ho⟩
    obtain ⟨_, ha, hop⟩ := D.sound.commission.earlier he.1 he.2
    exact (hy.edge ho ha hop).blend
  before_A {v _ _ _ y} hv _ _ _ _ := by
    rintro ⟨I, rfl, hy, ho⟩
    by_cases h : I.axis D.r ∈ v
    · rw [show Sheet.before v y = 0 from funext fun b => (ho b).before_eq_zero hv h]
      exact Hull.zero
    · rw [show Sheet.before v y = y from funext fun b => (ho b).before_eq hv h]
      exact hy.blend

/-! ## Glint -/

variable (D)

abbrev G := D.pivot.mix

def spent (e : Bool) (d : MI σ) :=
  Ticket.step (Ticket.fresh D.B.cap (D.pivot.w d)) (D.pivot.color e)

/-- The individual waves in counted degrees. -/
structure Spark (d : MI σ) (I : Address s) (y : Sheets) : Prop where
  pay : D.pivot.Pay I.wing d
  prism : D.Prism (D.spent I.wing d) d I y
  only : I.Only D.r y

variable {D}

theorem Spark.stable (hy : D.Spark d I y) : Hull.Stable (D.Spark d I) := by
  have s := Desk.stable hy.prism.gate
  refine (s.comap_eq ((Sheet.normal_proj (I.axis D.r)).on s) (Hull.isNormal_id.on s)).congr
    fun z => ⟨fun ⟨hz, eq⟩ => ⟨hy.pay, hz, ?_⟩,
      fun hz => ⟨hz.prism, funext fun b => (hz.only b).proj_eq⟩⟩
  rw [← eq]
  exact fun _ => Clocks.only_proj ..

theorem Spark.eligible (hy : D.Spark d I y) : I.Eligible D.o.mill.tests :=
  hy.prism.gate.eligible D.sound

private theorem finite_eligible (n) :
    {I : Address s | I.Eligible n}.Finite := by
  let L : Label := fun _ => (n : ℤ)
  have h := Set.finite_Icc (-L) L
  have hard := (Set.finite_univ.prod (Set.finite_univ.prod h)).image
    (fun i => Address.hard (s := s) i.1 i.2.1 i.2.2)
  refine (hard.union (Set.finite_range Address.mask)).subset ?_
  rintro (⟨e, i, ℓ⟩ | ⟨e⟩) hi
  · refine Or.inl ⟨(e, i, ℓ), ⟨trivial, trivial, ?_, ?_⟩, rfl⟩
    · intro j
      change -(n:ℤ) ≤ ℓ j
      have := hi.1 j
      omega
    · intro j
      change ℓ j ≤ (n:ℤ)
      have := hi.1 j
      omega
  · exact Or.inr ⟨_, rfl⟩

theorem scatter (hd : d ∈ D.B.D) {j} (hj : j ∈ D.mid)
    (hy : D.pivot.fast d y) (ho : ∀ b, Clocks.Only j (y b)) :
    ∃ l : List _, (∀ w ∈ l, ∃ I, I.axis D.r = j ∧ D.Spark d I w) ∧ y = l.sum := by
  let A := {I | Address.axis D.r I = j ∧ ∃ w, D.Spark d I w}
  refine decompose j (A := A) (D := D) ?_ (fun _ hi => hi.1) ?_
    (fun _ _ h => ⟨_, _, h.prism⟩) ?_
  · refine (finite_eligible D.o.mill.tests).subset ?_
    rintro I ⟨_, _, h⟩
    exact h.eligible
  · rintro I ⟨_, _, h⟩
    exact h.stable
  rw [← show Sheet.proj j y = y from funext fun b => (ho b).proj_eq]
  have h := (D.valid.fast_iff_osc hd
    (funext fun b => (ho b).before_eq_zero (isLowerSet_Iio _) hj)).mp hy
  refine h.map (Sheet.normal_proj j) ?_
  rintro w ⟨_, hp, I, rfl, hw, he⟩ good
  by_cases a : j = I.axis D.r
  · subst j
    rw [show Sheet.proj (I.axis D.r) w = w from funext fun b => (he b).proj_eq]
    have hs : D.Spark d I w := ⟨hp, hw, he⟩
    exact Hull.mem ⟨_, ⟨rfl, _, hs⟩, hs⟩ good
  · rw [show Sheet.proj j w = 0 from funext fun b => (he b).proj_eq_zero a]
    exact Hull.zero

theorem glints [Axis.RingTheory] [ChirpPair.CloudTheory] (hd : d ∈ D.B.D) :
    D.r.Glints D.o D.B.D (D.B.read D.G) d (D.Spark d) where
  eligible hy := hy.eligible
  grammar hy := D.valid.fast_blend hd hy.pay hy.prism.blend
  lit hy := hy.prism.lit
  only hy := hy.only
  repeats hy := hy.prism.repeats
  note hy := hy.prism.note
  hard hy ho := by
    obtain ⟨l, hl, eq⟩ := scatter hd D.p.hard_lt_tile hy ho
    refine ⟨_, fun w hw => ?_, eq⟩
    obtain ⟨I, he, h⟩ := hl w hw
    cases I
    · exact ⟨_, _, _, h⟩
    · exact (D.p.hard_lt_mask.ne' he).elim
  mask hy ho := by
    obtain ⟨l, hl, eq⟩ := scatter hd D.p.mask_lt_tile hy ho
    refine ⟨_, fun w hw => ?_, eq⟩
    obtain ⟨I, he, h⟩ := hl w hw
    cases I
    · exact (D.p.hard_lt_mask.ne he).elim
    · exact ⟨_, h⟩
  hpeel hy := hy.prism.hpeel
  mpeel hy := hy.prism.mpeel
  pan hy := ⟨hy.pay, hy.prism.turn, hy.prism.only_turn⟩
  ripple {I} _ := ⟨D.c.gilt I, fun hx hy _ _ hb hv _ hl ho hr =>
    ⟨hx.pay, ripple_prism hx.prism hy.prism hb hv hl hr, ho⟩⟩
  seed {n j} hj he := by
    refine ⟨D.c.gilt n.address, fun _ hp _ hg _ hl hs => ?_⟩
    have lic : License D.r d n.address := he ▸ License.nib hj
    have pay : D.pivot.Pay n.address.wing d := License.count D.sound lic hd
    have ha := D.valid.active (t := Ticket.fresh D.B.cap (D.pivot.w d)) hd pay
    rw [Pivot.odd_fresh] at ha
    have p := seed_prism ⟨hd, ha, lic⟩ hj he hp hg hl hs
    exact ⟨pay, p, p.only⟩

theorem glint [Axis.RingTheory] [ChirpPair.CloudTheory] (D : Desk t σ β ρ s) :
    D.r.Glint D.o D.B.D (D.B.read D.G) :=
  fun _ hd => ⟨_, glints hd⟩

/-! ## Step and footprints -/

variable {b : β} {v : ρ → K} {u : K4}

def Dim (D : Desk t σ β ρ s) (b v u) :=
  ∀ e, ((D.snap (b, v)).wing e).chart.pad u < 1 / 4

private theorem dim (h : ∀ e, ¬Stave.Bright (((D.snap (b, v)).wing e).chart.pad u)) :
    D.Dim b v u :=
  fun e => lt_of_not_ge fun hle => h e ⟨1/4, by norm_num, by simpa [map_ofNat] using hle⟩

theorem Prism.dim (hy : D.Prism q d I y) (h : D.Dim b v u) (θ) :
    y b (θ, v, u) = 0 := by
  by_contra hn
  exact (h I.wing).not_ge ((show (1 : K)/4 ≤ 3/4 by norm_num).trans (hy.floor hn))

theorem project (hd : d ∈ D.B.D) (hy : D.G q d y)
    (h : D.Dim b v u) (θ) :
    y b (θ, v, u) = y.before D.mid b (θ, v, u) := by
  have hh := D.valid.spill hd hy
  refine sub_eq_zero.mp (hh.elim (Hull.stable_zeroAt b (θ, v, u)) ?_).2
  rintro _ ⟨_, _, _, _, hp, _⟩ good
  exact ⟨good, hp.dim h θ⟩

theorem quiet (hd : d ∈ D.B.D) (hy : D.G q d y)
    (h : D.Dim b v u) {j} (hj : j ∈ D.mid) (θ z) :
    y b (Function.update θ j z, v, u) = y b (θ, v, u) := by
  rw [project hd hy h, project hd hy h θ]
  exact Clocks.free_before _ (y b) j hj θ z (v, u)

theorem project_tile (hd : d ∈ D.B.D) (hy : D.T q d y)
    (h : ¬(D.o.mast (b, v)).Afloat u) (θ) :
    y b (θ, v, u) = Tile.mean D.p y b (θ, v, u) := by
  by_contra hn
  exact h ((D.output.frame q hd).spill hy
    (z := (θ, v, u)) (sub_ne_zero.mpr hn))

theorem Prism.calm (hy : D.Prism q d I y) (h : ¬(D.o.mast (b, v)).Afloat u)
    (θ c) : y b (Function.update θ D.p.tile c, v, u) = y b (θ, v, u) := by
  cases he : D.o.gear.tiled with
  | false => exact hy.wrap.skip he b θ c (v, u)
  | true =>
    have low : D.Dim b v u := Desk.dim fun e hb => h fun x hx => by
      have mark := ((D.sound.good b).mast.legal v).pad e he hb
      exact (K.real_strictMono hx).le.trans ((map_one K.real).le.trans mark.ge)
    rw [hy.dim low, hy.dim low]

theorem calm (hd : d ∈ D.B.D) (hy : D.G q d y) (h : ¬(D.o.mast (b, v)).Afloat u)
    (θ c) : y b (Function.update θ D.p.tile c, v, u) = y b (θ, v, u) := by
  refine (Hull.elim hy (Hull.stable_eqAt ..) ?_).2
  rintro z (hz|⟨_, _, _, _, hp, _⟩) good
  · refine ⟨good, ?_⟩
    rw [project_tile hd hz h, project_tile hd hz h θ]
    exact Clocks.skip_mean D.p.tile (z b) θ c (v, u)
  · exact ⟨good, hp.calm h _ _⟩

theorem spill (D : Desk t σ β ρ s) :
    D.r.room.Spill D.B.D (D.G ⊤) (D.J ⊤) := by
  intro d hd y hy
  have ht := D.valid.lower_top hd hy
  refine ⟨_, cool hd ht, ?_, ?_⟩
  · rw [← sub_add_sub_cancel y (y.before D.mid)]
    have s := Hull.stable_uniform D.fee (β := β) (X := Site t.key ρ)
    refine s.add ((D.valid.spill hd hy).elim s ?_) (thermal_fee hd ht)
    rintro _ ⟨_, _, _, _, hp, _⟩ _
    exact hp.fee
  · rintro ⟨b, v⟩ θ u hu
    have low : D.Dim b v u := dim fun e hb => hu (.inl ⟨e, hb⟩)
    refine (project hd hy low θ).trans (project_tile hd ht (fun ha => hu (.inr ?_)) θ)
    have hf := ((D.output.frame ⊤ hd).sail (b := b) (v := v) ha).1
    exact ⟨1, by norm_num, (map_one K.real).le.trans hf.ge⟩

theorem theory (D : Desk t σ β ρ s) :
    D.B.Theory (Set.Iio D.p.packet) D.G :=
  D.valid.theory_mix

theorem thermal (hd : d ∈ D.B.D) :
    D.B.read D.T d y ↔ D.B.read D.G d y ∧ y.Free D.mid :=
  D.valid.link.mem_iff (D.output.theory.sound_counted D.ok.counts) hd

theorem step (D : Desk t σ β ρ s) :
    D.B.Step D.p.packet D.r.room D.G D.J where
  link := D.valid.link.trans {
    sub := (D.output.link 0).sub
    lift hd := (D.output.link _).lift hd
    lower hd := (D.output.link _).lower hd
    before hu l r hd := (D.output.link _).before hu l r hd } (isLowerSet_Iio _)
  lift _ hd _ hy := D.valid.lift_zero hd ((D.output.link _).lift hd hy)
  spill := D.spill

/-! ## Agreement -/

variable {a' : Cases β ρ}

private theorem Prism.echo (hy : D.Prism q d I y)
    (hn : D.o.noPay) (hv : D.r.veil = 0) (he : (D.snap a).Echo (D.snap a') u)
    (ha : Agree (D.J q d) a a' u) (hne : y.slice a (θ, u) ≠ 0) :
    y.slice a (θ, u) = y.slice a' (θ, u) := by
  obtain ⟨x, hf, rfl⟩ := hy.lit.fit hne
  obtain ⟨x', face, hz, ht, ⟨hit, tile, mask⟩, ce, kn, live⟩ :=
    he _ _ (On.face hf.face) rfl
  have on : On D.r I a' x' := by
    cases I
    · exact (live _ hf.face).1
    · exact face
  have hw : D.Wild I.wing a' θ x' :=
    ⟨fun _ => by simpa using hf.tile.add tile, by simpa using hf.mask.add mask⟩
  rw [hy.stamp (.refl D θ) (wild_of_fit hf) hf.face, hit, hy.stamp (.refl D θ) hw on]
  refine congrArg (_ * ·) (hy.station.echo hy.wave hn hv hf.face on
    hz ht hit.symm ce kn ?_ ha θ)
  intro i eq
  have hf' := hf.face
  rw [eq] at hf'
  exact (live _ hf').2

theorem Prism.twin (hy : D.Prism q d I y)
    (hn : D.o.noPay) (hv : D.r.veil = 0) (he : (D.snap a).Twin (D.snap a') u)
    (ha : Agree (D.J q d) a a' u) (θ) :
    y.slice a (θ, u) = y.slice a' (θ, u) := by
  by_cases h : y.slice a (θ, u) ≠ 0
  · exact hy.echo hn hv he.1 ha h
  by_cases h' : y.slice a' (θ, u) ≠ 0
  · exact (hy.echo hn hv he.2 (fun _ hw _ => (ha hw _).symm) h').symm
  simp [not_ne_iff.mp h, not_ne_iff.mp h']

theorem agree (hn : D.o.noPay) (hv : D.r.veil = 0) (he : (D.snap a).Twin (D.snap a') u)
    (ht : (D.o.mast a).Afloat u → (D.o.mast a').Afloat u →
      ∀ k, D.o.gear.Freq k → (D.o.mast a).tile k u = (D.o.mast a').tile k u)
    (hd : d ∈ D.B.D) (ha : Agree (D.B.read D.J d) a a' u) :
    Agree (D.B.read D.G d) a a' u := by
  refine Pivot.fast_agree (p := D.pivot) ((D.output.frame _ hd).agree ht ha) ?_
  rintro _ _ _ ⟨_, _, hy, _⟩
  exact hy.twin hn hv he (fun _ hw => ha (D.post.theory.mono (Ticket.step_le _ _) hd hw))

/-! ## Provider -/

theorem perk (D : Desk t σ β ρ s) :
    D.r.Perk D.o D.B D.G D.J where
  frame hd := D.output.frame _ hd
  thermal := thermal
  quiet hd hy h θ := ⟨quiet hd hy h D.p.hard_lt_tile θ, quiet hd hy h D.p.mask_lt_tile θ⟩
  calm := calm
  agree := agree

end Desk
end

section

open DSL ZoomCalc

public theorem theory [SpotTheory] [Stave.ShadeTheory] [Axis.ButtonTheory] [HullTheory]
    [IntegrationTheory] [ArcTheory] [Stave.Theory] [ElemTheory] [ChartTheory] [PulseTheory]
    [Axis.RingTheory] [ChirpPair.CloudTheory] [Tile.Theory] [CopperTheory] :
    HelmetTheory where
  helmet := by
    intro _ t σ β ρ _ _ s r o B J slow
    have hin : Copper.Input r o B J (r.scene o) :=
      ⟨rfl, slow.sound, slow.post, slow.holds, slow.input.opened, slow.output.tilt⟩
    obtain ⟨c, hc⟩ := hin.furnace
    let D : Desk t σ β ρ s := ⟨r, o, B, J, c, slow.sound, slow.ok, slow.post,
      slow.holds, slow.input, slow.output, hc⟩
    exact ⟨D.G, D.theory, D.step, D.perk, D.glint⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.Helmet.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Helmet
