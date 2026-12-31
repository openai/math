module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadStream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.EEngineKilnOreLastRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineClimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Assay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring

/-!
# The G transaction: exchange

Full-mode and seat equations, geometry and estimates for listening
to the choke waveform. Main results `Last.Concert.redeem` (fee
through the last mile), `Last.Instruments.calibrated` (conversion rates).
See Recovery for the underlying estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Last

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Calibrating transaction bearings

Use a weather test to relate the final coordinate in cell coordinates to a
distinguished G covector in ordinary coordinates.
-/

section

open ZoomCalc T.Glide Place G.Lyre G.Head
open scoped Matrix

variable [Zoom]

private theorem test {d p : ℝ} (pos : 0 < d) {u : KV 4} {a β : K} (cash : ExactPrice p β)
    (low : ExactPrice 0 a)
    (point : ∀ v, Price (-0.5 * d) v → v 3 = 1 →
      Price (0.3 * d) (β⁻¹ * (u ⬝ᵥ v) - a)) :
    ExactPrice p (u 3) ∧ Price (0.6 * d) ((u 3)⁻¹ • u - Pi.single 3 1) := by
  have pu (j : Fin 4) : Price 0 (Pi.single j (1:K) : KV 4) := by
    intro i; rw [Pi.single_apply]; split; exact .one; exact .zero
  have hit := point _ ((pu 3).mono (by linarith)) (by simp)
  rw [dotProduct_single, mul_one] at hit
  have e := low.add (hit.high (by linarith))
  rw [add_sub_cancel] at e
  have full := cash.mul e
  rw [add_zero, mul_inv_cancel_left₀ cash.ne_zero] at full
  refine ⟨full, fun i => ?_⟩
  by_cases eq : i = 3
  · subst i; simp [full.ne_zero]
  simp [eq]
  have pw := (ExactPrice.mon (-0.5 * d)).price.smul (pu i)
  rw [add_zero] at pw
  have also := point _ (((pu 3).mono (by linarith)).add pw) (by simp [Ne.symm eq])
  have r := also.sub hit
  rw [sub_sub_sub_cancel_right, ← mul_sub, dotProduct_add, dotProduct_smul,
    dotProduct_single, dotProduct_single, mul_one, mul_one, add_sub_cancel_left, smul_eq_mul] at r
  have pr := (ExactPrice.mon (-0.5 * d)).inv.price.mul (cash.price.mul r)
  rw [mul_inv_cancel_left₀ cash.ne_zero, inv_mul_cancel_left₀ (mon_pos _).ne'] at pr
  exact (full.inv.price.mul pr).mono (by linarith)

variable [Request] [Design] [Forecast] {b : Book}

private theorem mer {m : Menu} {r : Roll m K} {f}
    (read : r.Register f) (h : G.Hue m) {B : KMat 4 4}
    (p : Price (Roll.clarity m f) (B - Roll.mer (r.angle h))) :
    Price 0 (B 0) ∧ ExactPrice 0 (B 0 0) := by
  have pos : 0 < Roll.clarity m f :=
    mul_pos read.pos (mul_pos (by norm_num) (div_pos (G.Spice.start_pos _) (by norm_num)))
  have a : ExactPrice 0 (r.angle h) := read.angle h ▸ .real (by linarith only [(tune_bounds h).1])
  have two : ExactPrice 0 (2 : K) := by ezprice []
  have sh : ExactPrice 0 (Roll.mer (r.angle h) 0 0) := by
    simpa [Roll.mer] using (a.pow 2).div two
  constructor
  · have u : Price 0 (Roll.mer (r.angle h) 0) := by
      intro i
      fin_cases i
      · exact sh.price
      · exact .one
      · exact a.price
      · exact .zero
    intro i
    simpa using (u i).add ((p 0 i).mono pos.le)
  · simpa using sh.add ((p 0 0).high pos)

private theorem scaled {m : Menu} (s : Skin m) (h : G.Hue m) (a : DSL.Coord K)
    (pitch : s.b.pitch ≠ 0) (v : KV 4) :
    s.kit.du h a ⬝ᵥ v = s.b.pitch ^ 2 * ((s.b.columns h a)⁻¹ *ᵥ v) 0 := by
  let D := ![s.b.pitch^2, s.b.pitch, s.b.pitch, 1]
  have nz : IsUnit (Matrix.diagonal D).det := by
    simp [D, Fin.prod_univ_four, pitch]
  have eq : Matrix.diagonal D * (s.b.columns h a)⁻¹ = (s.b.jac h a)⁻¹ := by
    rw [Roll.columns, Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ nz, one_mul]
  unfold Kit.du
  change (_ : KV 4) ⬝ᵥ _ = D 0 * _
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, single_dotProduct, one_mul,
    ← Matrix.mulVec_diagonal, Matrix.mulVec_mulVec, eq]

theorem eye [Pen.Press] {A : Atlas b} (pos : 0 < b.d) (law : Aurora.Weather.Law A)
    {s : Skin b.page} {h : G.Hue b.page} {a}
    (read : s.b.Well b.f b.ann) (pitch : s.b.pitch = b.dial.pi)
    {g : Glass} (glit : g.Lit b.ann b.w b.d A.lamp) {q} (qok : q ∈ Glass.patch)
    (band : g.port q ∈ b.ann.pocketBand)
    (lit : s.b.Lit h a) (pin : (s.b.chart h).pos a = b.ann.pocketChart (g.port q)) :
    let u := (T.Glide.jac (b.ann.pocketChart ∘ g.port) q)ᵀ *ᵥ s.kit.du h a
    ExactPrice (b.d + 2 * b.f * pitchFee b.page) (u 3) ∧
    Price (0.6 * b.d) ((u 3)⁻¹ • u - Pi.single 3 1) := by
  obtain ⟨α, cash, west⟩ := law.west g q glit qok
  have pb := read.frame _ band _ _ lit pin
  unfold Roll.meridian at pb
  rw [pitch] at pb
  let N := Aurora.Weather.axes b (g.port q)
  let B := (s.b.columns h a)⁻¹ * N
  obtain ⟨head, pay⟩ := mer (B := B) read.register h pb
  have pq : ExactPrice (b.f * pitchFee b.page) s.b.pitch := read.register.pitch ▸ .mon _
  have cc : ExactPrice (b.d + 2 * b.f * pitchFee b.page) (α * s.b.pitch ^ 2) := by
    simpa only [Nat.cast_ofNat, mul_assoc] using cash.mul (pq.pow 2)
  refine test pos cc pay ?_
  intro v pv v3
  obtain ⟨z, rz, hz⟩ := west v pv v3
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, mul_inv_rev, mul_assoc,
    ← smul_eq_mul α⁻¹, ← dotProduct_smul, hz,
    scaled s h a pq.ne_zero, inv_mul_cancel_left₀ (pow_ne_zero _ pq.ne_zero),
    Matrix.mulVec_mulVec]
  change Price _ (B 0 ⬝ᵥ z - B 0 0)
  have p : Price (0 + 0.3 * b.d) (B 0 ⬝ᵥ (z - Pi.single 0 1)) :=
    Price.sum fun i _ => (head i).mul (rz i)
  simpa [dotProduct_sub] using p

end

/-!
## Identification of the G modes to listen to

A spoke, admissible through the transition roll and used by the
oscillator. We also identify its bearings: the phase derivative at
a reception spot, normalized to unit frequency, to high accuracy.
-/

section

open ZoomCalc Place G G.Lyre G.Head Band.Pre
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Pen.Press]
variable {b : Book} {σ : Skin b.page} {t : Target b.page} {k T z : K}

structure Ruler (b : Book) (σ : Skin b.page) : Prop where
  f : σ.f = b.f
  wide : σ.wide
  pitch : σ.b.pitch = b.dial.pi
  well : σ.b.Well b.f b.ann
  package : σ.Package b.ann
  streams : σ.b.Streams b.f

structure Tune (b : Book) (σ : Skin b.page) (t : Target b.page) (k T z : K) : Prop
    extends Ruler b σ where
  range : σ.b.Range b.f (t.spoke k T z)
  int : CartInt (t.spoke k T z)
  ne : k ≠ 0

omit [E.Size] [Pen.Press] in
theorem pos (b : Book) : 0 < b.d := by eprice [b.yr.pos]

theorem Ruler.fee (r : Ruler b σ) : σ.fee ≤ b.d := by
  rw [Skin.fee, r.f]
  eprice [b.yr.pos]

abbrev Listening {m : Menu} (σ : Skin m) (h : Hue m) (X : K4) : Prop :=
  X ∈ σ.shutter ∧ X ∈ σ.footprint h

namespace Listening

variable {X : K4}

omit [E.Size] [Pen.Press] in
theorem spec {m : Menu} {σ : Skin m} {h : Hue m} (v : Listening σ h X) :
    Attached (σ.b.wing h) (pin σ h X) ∧ (σ.b.chart h).pos (pin σ h X) = X :=
  Classical.epsilon_spec v.2

theorem lit {h} (v : Listening σ h X) (r : Ruler b σ) :
    σ.b.Lit h (pin σ h X) := r.package.attached h v.spec.1

theorem ribbon {h} (v : Listening σ h X) (r : Ruler b σ) :
    σ.RibbonAt h (pin σ h X) (b.ann.gCart X) := by
  simpa only [v.spec.2] using (r.package.ribbon h).bound (v.lit r)

end Listening

namespace Tune

local notation "W" => t.spoke k T z
local notation "h" => t.hue
local notation "Ω" => σ.b.reed W

variable (r : Tune b σ t k T z)
include r

theorem anchor : (W).anchor = h := t.anchor_spoke r.ne ..
theorem sec : (W).sec := t.sec_spoke r.ne ..
theorem reed : ExactPrice (-Roll.cane b.page b.f) Ω := r.streams.reed W r.range r.sec

section

variable [Socket]
local notation "L" => enc 0 W 0

theorem gh : Engine.gh L ≠ 0 := by
  rw [gh_enc, ← t.spoke_zero]
  exact fun e => r.ne (t.spoke_inj e).1

omit r [Pen.Press] in
theorem score_label {m : Menu} (g : Head.Score m K) : score (enc 0 g 0) = g := gh_enc ..

omit r [Pen.Press] in
theorem whistle_label {m : Menu} (g : Head.Score m K) : whistle (enc 0 g 0) = 0 := chi_enc ..

theorem pure : Kit.pure (score L) (whistle L) := by
  simp [score_label, whistle_label, Kit.pure, r.sec, t.driver_spoke r.ne]

theorem has : σ.plan.Has L := by
  refine ⟨cartInt_enc.mpr ⟨.zero, r.int, .zero⟩, ?_⟩
  change σ.Legal L
  refine ⟨by rw [r.f, score_label]; exact r.range, ?_, fun _ _ => .inl r.wide, ?_, fun j => ?_⟩
  · rw [Score.play_iff, score_label, t.pegs_spoke r.ne]
    exact .inl (Finset.singleton_nonempty _)
  · rw [whistle_label]
    exact ⟨Price.zero, fun _ => r.wide⟩
  · rw [enc_some, ← enc_some _ (0 : Head.Score b.page K) 0, enc_zero]; rfl

theorem face {X} :
    X ∈ σ.plan.face L ↔ Listening σ h X := by
  change X ∈ σ.face (score L) (whistle L) ↔ _
  rw [score_label, whistle_label]
  constructor
  · have hh : ((W).hard h).play := Hard.play_of_sec (t.hard_sec_spoke r.ne ..)
    intro p
    exact ⟨p.1, p.2.2 _ (Bool.or_eq_true_iff.mpr (.inl hh))⟩
  · rintro ⟨sh, foot⟩
    refine ⟨sh, fun e => (e rfl).elim, fun c hc => ?_⟩
    by_cases e : c = h
    · exact e.symm ▸ foot
    · rw [t.spoke_other _ _ _ e] at hc
      simp [Row.play, Row.mask, Row.hard, Hard.play_iff] at hc

theorem width : σ.width (score L) (whistle L) ≤ scope b.d := by
  rw [whistle_label, Skin.width, ite_eq_right (fun e => e.2.2 rfl),
    Skin.baseWidth, r.f, ← mul_assoc]
  change b.d * _ ≤ _
  unfold scope
  linarith only [pos b]

end

variable {X : K4} (v : Listening σ t.hue X)
include v

theorem shines : σ.b.Shining W X := by
  intro c hc
  by_cases e : c = h
  · exact e.symm ▸ r.package.pad _ v.2
  · exact (hc (t.spoke_other _ _ _ e)).elim

theorem opens [Socket] : ∀ y ∈ disc (scope b.d) X, Listening σ h y := by
  have sub := (r.package.issued.responds _ r.has).face (r.face.mpr v)
  exact fun y hy => r.face.mp (sub (mem_disc.mpr ((mem_disc.mp hy).mono r.width)))

local notation "du" => σ.kit.du h ∘ pin σ h

theorem gap :
    Price (b.d * c 10)
      (Ω⁻¹ • (σ.b.additiveHz W X + σ.b.mom W false X) - (du) X) ∧
    Price (b.d * c 10) (Ω⁻¹ • σ.b.total W X - (du) X) := by
  have g := r.streams.axis W r.range r.sec (pin σ h X)
  rw [r.anchor, v.spec.2, ← mul_assoc] at g
  have d := g (v.lit r.toRuler)
  have soft := (r.well.bite.tone W r.range false).live_price X ((r.shines v).live false)
  change Price (-(b.f * (db _ * c 9))) _ at soft
  have mask : Price (b.d * c 10) (Ω⁻¹ • σ.b.mom W false X) :=
    (r.reed.inv.price.smul soft).mono (by eprice [b.yr.pos])
  rw [Roll.total, smul_add, smul_add, add_sub_right_comm, add_sub_right_comm (_ • σ.b.mom _ true _)]
  exact ⟨d.1.add mask, d.2.add mask⟩

theorem total : Price (-b.d) (Ω⁻¹ • σ.b.total W X) := by
  rw [← sub_add_cancel (Ω⁻¹ • σ.b.total W X) ((du) X)]
  exact ((r.gap v).2.mono (by eprice [b.yr.pos])).add
    ((v.ribbon r.toRuler).du.mono (neg_le_neg r.fee))

variable [ArcTheory]

omit [Request] [Design] [Forecast] [E.Size] [Pen.Press] r v in
theorem wrap_mul {g₁ g₂ d₁ d₂ w} (p : Roll.Wrap g₁ d₁ w X) (q : Roll.Wrap g₂ d₂ w X) :
    Roll.Wrap (fun y => g₁ y * g₂ y) (fun y => d₁ y + d₂ y) w X := by
  obtain ⟨_, a, b⟩ := p
  obtain ⟨_, c, d⟩ := q
  refine ⟨_, a.add c, fun y hy => ⟨?_, fun u => ?_⟩⟩
  · simp only [(b y hy).1, (d y hy).1, KC.phase_add]
  · have z : NearZ y (disc w X) := ⟨_, disc_subset hy⟩
    rw [(a.atZ z).difZ_add (c.atZ z), (b y hy).2, (d y hy).2, add_dotProduct]

theorem stream :
    Roll.Wrap (σ.b.stream W) (fun y => σ.b.additiveHz W y + σ.b.mom W false y)
      (Roll.scope b.page b.f) X := by
  rw [funext (r.range.stream)]
  exact wrap_mul ((r.well.radio.decode W r.range).unwrap X ((r.shines v).live true))
    (r.well.radio.unwrap W r.range false X ((r.shines v).live false))

variable [Socket]
local notation "L" => enc 0 W 0

theorem carries :
    ∃ φ, Carrier b.d (Roll.cane b.page b.f) X (KC.ofK (Ω⁻¹)) (KC.ofK ∘ (du) X) φ ∧
      ∀ y, σ.breadth (score L) (whistle L) y →
        Hol (strip φ y) (disc (scope b.d) X) := by
  have hw : Roll.Wrap (fun y => σ.b.tone W true y * σ.b.tone W false y)
      (σ.b.total W) (scope b.d) X := by
    rw [show scope b.d = Roll.scope b.page b.f by unfold scope Roll.scope Book.d; ring]
    exact wrap_mul (r.well.radio.unwrap _ r.range true _ ((r.shines v).live true))
      (r.well.radio.unwrap _ r.range false _ ((r.shines v).live false))
  obtain ⟨φ, hol, eq⟩ := hw
  have D (i) {y} (hy : y ∈ disc (scope b.d) X) :
      KC.ofK (Ω⁻¹) * KC.ofK (Cal.D i φ y) = KC.ofK ((Ω⁻¹ • σ.b.total W y) i) := by
    change _ * KC.ofK (difZ φ y (Pi.single i 1)) = _
    rw [← KC.ofK_mul, (eq y hy).2, dotProduct_single, mul_one]
    rfl
  refine ⟨φ, ⟨pos b, by eprice [b.yr.pos], ?_, hol, ?_, ?_⟩, ?_⟩
  · simpa only [neg_neg] using r.reed.inv.ofK
  · intro i y hy
    rw [D i hy]
    exact ((r.total (r.opens v y hy)) i).ofK
  · intro i
    rw [D i mem_disc_self, Function.comp_apply, ← KC.ofK_sub]
    exact (((r.gap v).2 i).mono (by eprice [b.yr.pos])).ofK
  · intro y p
    have s := p X (r.face.mpr v)
    refine (s.mono (fun _ hz => mem_disc.mpr ((mem_disc.mp hz).mono r.width))).congr ?_
    intro a ha
    rw [score_label, whistle_label, Skin.strip, r.package.issued.zero, mul_one]
    have e := (eq a ha).1
    rw [strip, ← KC.conj_phase, ← e]
    rfl

end Tune

end

/-!
## The TT-reduced oscillator window

At full aperture and through a given reception point, identify
the complementary equations satisfied by a spoke mode.
-/

section

open ZoomCalc Place G G.Lyre G.Head Band.Pre Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]
variable {b : Book} {σ : Skin b.page} {t : Target b.page} {k T e : K}

/-- Mode hypotheses from packet validity and feedback.
`a` is the untrimmed response. -/
structure Route {m : Menu} (σ : Skin m) (L : Spool m) (y f : MF) : Prop where
  breadth (i j) : σ.breadth (score L) (whistle L) (fun X => y X i j)
  sliced : (σ.window L).Sliced y
  answer : ∃ a, (σ.window L).Answers y f a ∧ y = a - σ.kit.buzz L a
  symm (X) : (y X).IsSymm

namespace Route
variable [Pen.Press]

local notation "L" => enc 0 (t.spoke k T e) 0
local notation "W" => σ.window L
local notation "du" => fun X => KC.ofK ∘ σ.kit.du t.hue (pin σ t.hue X)

variable {X : K4} {y f g : MF} (r : Route σ (enc 0 (t.spoke k T e) 0) y f)
    (d : Tune b σ t k T e) (v : Listening σ t.hue X)
include r d

include v in
theorem site [ArcTheory] {Λ} (q : Quiet b.d X Λ g) :
    VenuePoint b.d (Roll.cane b.page b.f) X Λ g y ((du) X) := by
  obtain ⟨_, c, h⟩ := d.carries v
  exact ⟨q, r.symm X, _, _, c, fun i j => h _ (r.breadth i j)⟩

private theorem principal [SW.Theory] {z} (hz : z ∈ (W).S) (full : (W).taper z = 1) :
    (W).label y z = 0 ∧ (W).principal f z = 0 := by
  obtain ⟨a, ha, e⟩ := r.answer
  have good := d.package.issued.good d.has
  have p : (W).Y y z = (W).rest a z := by
    rw [e]
    exact d.package.issued.rest_buzz d.has d.pure a z hz
  have q : (W).rest y z = (W).rest a z := by
    rw [Window.rest_eq, p, Window.rest_eq, good.project_project hz]
  constructor
  · change (W).mark z ((W).Y y z) = 0
    rw [p, Window.rest_eq, good.mark_project hz (Skin.pure_sec d.pure)]
  have h := good.answers_rest_of_slice ha hz (r.sliced z hz)
  rw [q, full, one_smul] at h
  exact sub_eq_self.mp h.symm

include v in
theorem window [SW.Theory] (met : g X = nominal b.ann X) (open_ : σ.kit.cut X = 1) :
    Windowed b.d X g y f ((du) X) := by
  obtain ⟨z, he⟩ := (d.package.issued.responds _ d.has).boost.2 (pin σ t.hue X)
  have an : (score L).anchor = t.hue := by rw [Tune.score_label, d.anchor]
  have pos : (W).chart z = X := by
    change (σ.b.chart (score L).anchor).pos (σ.boost _ _) = X
    rw [he, an, v.spec.2]
  have hz : z ∈ (W).S := by
    refine ⟨?_, show (W).chart z ∈ σ.plan.face L from pos ▸ d.face.mpr v⟩
    change Attached (σ.b.wing (score L).anchor) (σ.boost _ _)
    rw [he, an]; exact v.spec.1
  have full : (W).taper z = 1 := by
    change KC.ofK (σ.kit.cut ((W).chart _)) = _
    rw [pos, open_, KC.ofK_one]
  have face := d.package.unboost _ d.has (Skin.pure_sec d.pure) z hz
  rw [pos, ← met] at face
  refine ⟨_, _, _, pos, ⟨_, _, _, face⟩, ?_, d.fee, r.sliced z hz, r.principal d hz full⟩
  let J := σ.b.jac t.hue (pin σ t.hue X)
  have eJ : (σ.unboost L z).J = KC.cmat J := by
    change KC.cmat (σ.b.jac (score L).anchor (σ.boost _ _)) = _
    rw [he, an]
  rw [eJ]
  have nz : IsUnit (KC.cmat J).det := isUnit_iff_ne_zero.mpr (by rw [← eJ]; exact face.J)
  change _ *ᵥ KC.cvec (J⁻¹ᵀ *ᵥ Pi.single 0 1) = Dilation.e
  rw [KC.cvec_mulVec, KC.cmat_transpose, KC.cmat_inv, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ nz, Matrix.transpose_one, Matrix.one_mulVec]
  funext i
  fin_cases i <;> simp [Dilation.e, SW.Rosen.gauge, SW.Rosen.vec]

end Route

variable [Axis.Theory] [ClockTheory] [GraftTheory]

omit [Socket] in
theorem travel {m : Menu} {σ : Skin m} {L : Spool m} (hs : σ.plan.Has L)
    {d : Dock (Fin (dim m))} (hd : d.Safe)
    (has : d.plan.Has L)
    (view_ : σ.window L ∈ d.plan.windows L)
    (extra : ∀ u, d.plan.extra u → σ.plan.extra u)
    (buzz : d.buzz .wall L = σ.kit.buzz L)
    {y f s : MP (Fin (dim m))}
    (hy : d.plan.FineM y) (slice : d.plan.Sliced y) (hf : d.plan.FineM f)
    (feedback : y = s + (d.ops .wall).C y - (d.ops .wall).T f)
    (zero : Clock.mode s L = 0) :
    Route σ L (Clock.mode y L) (Clock.mode f L) where
  breadth i j := by
    simp only [Clock.mode_entry]
    exact extra _ (hy i j).extra _ hs.int hs.mem
  sliced := slice L has _ view_
  symm X := by
    have all := hd.calibrated.sane_symm ⟨hy, slice⟩
    ext1 i j
    simp only [Matrix.transpose_apply, Clock.mode_entry]
    exact congrArg (fun f => Clock.mode f L X) (funext fun z => (all z).apply i j)
  answer := by
    refine ⟨_, hd.calibrated.response hy.fineM_basic hf.fineM_basic has view_, ?_⟩
    have ok := (hd.calibrated.C_response hy.fineM_basic).1.sub
      (hd.calibrated.T_response hf.fineM_basic).1
    rw [← buzz, ← hd.mode_buzz _ ok hs.int, ← Pi.sub_apply, ← Clock.mode_sub]
    change _ = Clock.mode (d.trim .wall (_ - _)) L
    rw [(hd.linear_trim _).map_sub]
    conv_lhs =>
      rw [feedback, add_sub_assoc, Clock.mode_add, Pi.add_apply, zero, zero_add]
    rfl

end

/-!
## Paying a particular G mode

Given:

* wave/density packets (at fixed sky), with feedback delivered
  on the relevant mode;
* receipts (at relevant points), billing with calibrated
  pen-coordinate coins;

pay the cartesian fee on the actual density. The receipts need
only see the pre-density, i.e. the actual density less the term linear
in that wave, at the venue background. Also, receipts deal in
seat language, i.e. they fix the χ angle, so we bill the
pre-density **and then average**. Finally take the last mile, using
the complementary equation.
-/

section

open ZoomCalc Place G G.Lyre G.Head Band.Pre
open scoped Matrix ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket]
variable {m : Menu}

def channel (W : Head.Score m K) (y : MP (Fin (dim m))) (X : K4) (θ : K) :=
  seat (fun s => y s.2) (0, θ, X) (0, W)

structure Broadcast (σ : Skin m) (L : Spool m) (Λ : KC) (g : MF)
    (y f : MP (Fin (dim m))) : Prop where
  route : Route σ L (Clock.mode y L) (Clock.mode f L)
  wide : ∃ w, UniformZ w y
  coarse : ∃ p, Price p y
  lifts : Lifts (f - Raw.lin Λ g y)
  periodic : Clock.Periodic (f - Raw.lin Λ g y)

namespace Broadcast
variable [IntegrationTheory] [FourierTheory] [ClockTheory]
variable {σ : Skin m} {W : Head.Score m K} {Λ : KC} {g : MF} {y f : MP (Fin (dim m))}
variable (h : Broadcast σ (enc 0 W 0) Λ g y f)
include h

local notation "L" => enc 0 W 0

omit [IntegrationTheory] [FourierTheory] in
theorem floor : ∃ q, Price q (Clock.mode y L) := by
  obtain ⟨_, c⟩ := h.coarse
  obtain ⟨_, w⟩ := h.wide
  exact ⟨_, Clock.price_modes w.lifts c L⟩

omit [ClockTheory] in
theorem signal {X} (s : Clock.mode y L X ≠ 0) :
    ∃ θ, channel W y X θ ≠ 0 := by
  obtain ⟨_, w⟩ := h.wide
  have a := exists_seat_of_mode (a := 0) (LiftsOn.id.snd.post w.lifts) s
  rw [eh_enc, gh_enc] at a
  exact a

theorem pre (X yaw) :
    let F := fun ξ => channel W (f - Raw.lin Λ g y) X (ξ - yaw)
    LiftsOn F unitZ.set ∧
    Clock.mode f L X - Raw.L Λ g (Clock.mode y L) X = integralZ unitZ F := by
  obtain ⟨_, w⟩ := h.wide
  have l : Lifts (fun s : Site (Fin (dim m)) => (f - Raw.lin Λ g y) s.2) :=
    LiftsOn.id.snd.post h.lifts
  have a := lifts_seat_angle l 0 X (0, W)
  refine ⟨(LiftsOn.id.sub (.const yaw)).post a, ?_⟩
  rw [← Clock.mode_lin w, ← Pi.sub_apply, ← Pi.sub_apply, ← Clock.mode_sub]
  refine (mode_enc l 0 0 W 0 X).trans ?_
  rw [fourierCoeffZ_zero_index]
  simpa only [sub_eq_add_neg, channel] using
    (unitZ_translate (-yaw) (periodic_seat (f := fun s => (f - Raw.lin Λ g y) s.2)
        (fun _ => h.periodic) 0 X (0, W)) a).symm

end Broadcast

section
variable [IntegrationTheory] [GenericTheory]

omit [Request] [Design] [Forecast] [Socket] [E.Size] in
private theorem average {F : K → KM} {D : K → KC} {t : KM} {a d : KC} {p : ℝ}
    (lf : LiftsOn F unitZ.set) (ld : LiftsOn D unitZ.set)
    (h : ∀ ξ ∈ Set.Icc 0 1, Price p (a * EE.pair t (F ξ) - D ξ * d)) :
    Price p (a * EE.pair t (integralZ unitZ F) - integralZ unitZ D * d) := by
  let A := (LinearMap.mul K KC a).comp ((SW.lin_pair t).mk' _ |>.restrictScalars K)
  let B := LinearMap.mulRight K d
  change Price _ (A (integralZ _ _) - B (integralZ _ _))
  rw [map_integralZ, map_integralZ, ← integralZ_sub, ← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    ((lf.linear A).sub (ld.linear B)) (unitZ_set_k.symm ▸ h)

end

omit [Socket] [E.Size] in
theorem allowance (b : Book) : 500 * b.i 11 ≤ b.d := by eprice [b.yr.pos]

section

structure Claim where
  yaw : K
  test : Fin 2 → KM
  dye : KC
  drop : K → KC
  bright : Fin 2 → K

variable (b : Book) (σ : Skin b.page) (t : Target b.page) (k T z : K)
    (Λ : KC) (g : MF)
    (y f : MP (Fin (dim b.page))) (P : ℝ)

local notation "W" => t.spoke k T z
local notation "du" X:max => KC.ofK ∘ σ.kit.du t.hue (pin σ t.hue X)
local notation "L" => enc 0 W 0

structure Receipt (X : K4) (r : Claim) : Prop where
  listen : Listening σ t.hue X
  quiet : Quiet b.d X Λ g
  met : g X = nominal b.ann X
  dye : Price 0 r.dye
  cost (i) : Price (-(2 * b.d)) (r.test i)
  gap (i) : Price (1e8 * b.d) (badge σ t X i - r.test i)
  null (i u) :
    let m := nominal b.ann X
    EE.pair (r.test i) (EE.symbol m m⁻¹ (du X) u) = 0
  lifts : LiftsOn r.drop (Set.Icc 0 1)
  pay (ξ) : ξ ∈ Set.Icc 0 1 →
    let pre := channel W (f - Raw.lin Λ g y) X (ξ - r.yaw)
    Price (P - 100 * b.d) pre ∧
    ∀ i, Price (P + b.i 11)
      (r.dye * EE.pair (r.test i) pre - r.drop ξ * KC.ofK (r.bright i))

structure Concert [Pen.Press] : Prop extends Broadcast σ L Λ g y f where
  tune : Tune b σ t k T z
  coverage (X θ) : channel W y X θ ≠ 0 →
    σ.kit.cut X = 1 ∧ ∃ r, Receipt b σ t k T z Λ g y f P X r

namespace Concert

variable [Pen.Press] [IntegrationTheory] [GenericTheory] [FourierTheory] [ClockTheory]
variable {b σ t k T z Λ g y f P}
variable (d : Concert b σ t k T z Λ g y f P)
include d

local notation "C" => Roll.cane b.page b.f
local notation "Y" => Clock.mode y L
local notation "F" => Clock.mode f L
local notation "bill" => Receipt b σ t k T z Λ g y f P

private theorem pre {X r} (a : bill X r) :
    Price (P - 100 * b.d) (F X - Raw.L Λ g Y X) := by
  obtain ⟨l, e⟩ := d.toBroadcast.pre X r.yaw
  rw [e, ← zero_add (P - _)]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
    l (fun ξ h => (a.pay ξ (unitZ_set_k ▸ h)).1)

variable [SW.Theory] [ArcTheory] [ElemTheory]

private theorem gain :
    Price (P + 2 * (C) - 200 * b.d) Y := by
  refine recover (Λ := Λ) (g := g) (f := F) (pos b) ?_ d.floor
  intro X nz
  obtain ⟨θ, w⟩ := d.signal nz
  obtain ⟨full, r, a⟩ := d.coverage X θ w
  exact ⟨_, d.route.site d.tune a.listen a.quiet, d.pre a,
    d.route.window d.tune a.listen a.met full⟩

theorem redeem {X r} (a : bill X r) (i) :
    Price (P + b.i 11) (r.dye * EE.pair (badge σ t X i) (F X) -
      integralZ unitZ r.drop * KC.ofK (r.bright i)) := by
  apply Price.sub_trans (b := r.dye * EE.pair (r.test i) (F X - Raw.L Λ g Y X))
  · have h := (d.route.site d.tune a.listen a.quiet).paid d.gain
      (d.pre a) (a.cost i) (a.gap i) (by rw [a.met]; exact a.null i _)
    rw [← mul_sub]
    exact (a.dye.mul h).mono (by linarith only [allowance b, pos b])
  · obtain ⟨l, e⟩ := d.toBroadcast.pre X r.yaw
    rw [e]
    exact average l (unitZ_set_k.symm ▸ a.lifts) fun ξ h => (a.pay ξ h).2 i

end Concert
end
end

/-!
## G-mode packet: activating the feedback equations
-/

section

open ZoomCalc Place G G.Lyre G.Head Band.Pre Axis
open scoped Matrix ArrayFast

variable [Request] [Design] [Forecast] [Zoom] [E.Size]

variable [Axis.Theory] [ClockTheory] [GraftTheory]

/-- Speaker with the G sector selected on the mode. -/
theorem sound {m : Menu} {r : Rig (Fin (dim m))} {A P} (h : r.Sound)
    (p : r.Place .bare A P .wall)
    {σ : Skin m} {L : Spool m} (hs : σ.plan.Has L)
    (has : r.dock.plan.Has L)
    (view_ : σ.window L ∈ r.dock.plan.windows L)
    (extra : ∀ u, r.dock.plan.extra u → σ.plan.extra u)
    (buzz : r.dock.buzz .wall L = σ.kit.buzz L)
    {y f} (t : (r.hearth A P).Feedback (r.furnace .wall) 0 y f)
    (coarse : ∃ q, Price q y)
    {a g} (ready : r.oracle.Ready .bare a g) :
    Broadcast σ L r.oracle.Λ g (y a) (f a) := by
  have fine {u} (hu : (r.hearth A P).Has u) :
      r.dock.plan.FineM (Clock.osc (u a)) := by
    intro i j
    have e : (fun z => Clock.osc (u a) z i j) =
        Clock.osc (fun z => u a z i j) := by
      ext1 z
      exact congrArg (u a z i j - ·)
        (map_integralZ unitZ (fun θ => u a (θ, z.2)) (Matrix.entryLinearMap K KC i j))
    rw [e]
    exact p.fine (hu _ _) a
  have osc : Clock.osc (y a) = y a := by rw [Clock.osc, t.wave.mean]; exact sub_zero _
  have fy := osc ▸ fine t.wave.has
  have wide {u} (hu : (r.hearth A P).Has u) : UniformZ r.oracle.w (u a) := by
    refine width_matrix.mpr fun i j => ?_
    have w := p.full.width (hu i j)
    refine ⟨((LiftsOn.const a).pair .id).post w.lifts, fun z =>
      (w.hol (a, z)).comp ((Hol.const a).pair .id) ?_⟩
    intro x hx
    refine mem_disc.mpr (high_prod_iff.mpr ⟨?_, mem_disc.mp hx⟩)
    change High _ (a - a)
    rw [sub_self]; exact .zero
  have wy := wide t.wave.has
  have bk := Axis.Theory.basic_lin fy.fineM_basic wy (h.background ready) r.oracle.Λ
  refine ⟨?_, ⟨_, wy⟩, coarse.imp fun _ c => c.apply a,
    (wide t.has).lifts.sub bk.lifts, .sub ?_ bk.periodic⟩
  · rw [← Band.Assay.mode_osc h.safe (f a) has]
    exact travel hs h.safe has view_ extra buzz fy (t.wave.sliced a) (fine t.has) (t.fixed a)
      (congrFun Clock.mode_zero L)
  · intro x θ z hz
    ext1 i j
    exact p.periodic (t.has i j) a x θ z hz

end

/-!
## Charging the G loan

Identification of the loan's value and momentum, in Penrose coordinates.
We need both: the precise value to read the unmodulated bill; accurate
control of the momentum to have a bill with enough transversality for
comparison against the physical polarizations.
-/

section

open ZoomCalc T.Glide Place G G.Lyre G.Head Band.Pre
open scoped Matrix

variable [Zoom]

variable [Request] [Design] [Forecast] [E.Size] [Pen.Press]
variable {b : Book} {σ : Skin b.page} {t : Target b.page} {k T z : K}

namespace Tune
local notation "W" => t.spoke k T z
local notation "H" => t.hue

variable (r : Tune b σ t k T z) {s : Sprite b σ.b} {y : K} (h : s.Tone y t.hue)
include r h

local notation "fee" => -2 * K.pi * σ.b.pool t.pool * z
local notation "phase" => s.speaks H t.pool (W H)

private theorem price {p} (hp : p ∈ Glass.window b.d y) :
    σ.b.stream W (b.ann.pocketChart p) = KC.phase (phase p - (fee)) := by
  have ok : σ.b.ShinesAt W (b.ann.pocketChart p) (fun c => s.anchor c p) := by
    intro c hc
    by_cases e : c = H
    · subst c; exact ⟨h.lit hp, h.pos hp⟩
    · exact (hc (t.spoke_other _ _ _ e)).elim
  rw [r.streams.riff r.range.streamRange.keys ok,
    Finset.sum_eq_single_of_mem H (Finset.mem_univ _)
      (fun _ _ e => Roll.riff_mute (t.spoke_other _ _ _ e) _)]
  congr 1
  unfold Roll.riff Sprite.speaks
  rw [Score.mask, Score.hard, t.spoke_hue]
  ring!

theorem payment {p} (hp : p ∈ Glass.window b.d y) :
    star (σ.b.stream W (b.ann.pocketChart p)) * KC.phase (phase p) = KC.phase (fee) := by
  rw [r.price h hp, KC.star_def, KC.conj_phase, ← KC.phase_add]
  congr 1
  abel

variable [ArcTheory] [ElemTheory]

omit [Request] [Design] [Forecast] [E.Size] [Pen.Press] r h in
private theorem unique {f g : KV 4 → K} {x} (hf : HolAt f x) (hg : HolAt g x)
    (t : NearZ x {y | KC.phase (f y) = KC.phase (g y)}) (v) :
    difZ f x v = difZ g x v := by
  have e := difZ_congr (f := fun y => KC.phase (f y)) (g := fun y => KC.phase (g y))
    (mem_nhdsZ.mpr t) v
  rw [(hf.hasDifZ v).phase.difZ, (hg.hasDifZ v).phase.difZ, show KC.phase (f x) = _ from t.mem] at e
  exact KC.ofK_injective (mul_left_cancel₀ (mul_ne_zero (KC.phase_ne_zero _) KC.I_ne_zero) e)

variable {g : Glass} {q : KV 4}
local notation "G" => b.ann.pocketChart ∘ g.port
local notation "X" => (G) q
local notation "J" => Ext.T.Glide.jac (G) q

variable (into : Set.MapsTo g.port Glass.patch (Glass.window b.d y))
  (port : Hol g.port Glass.patch) (near : NearZ q Glass.patch)
  (screen : HolAt (b.ann.pocketChart ∘ g.port) q)
  (v : Listening σ t.hue ((b.ann.pocketChart ∘ g.port) q))
include into port near screen v

private theorem momentum :
    (fun i => difZ (phase ∘ g.port) q (Pi.single i 1)) =
      Jᵀ *ᵥ (σ.b.additiveHz W X + σ.b.mom W false X) := by
  obtain ⟨φ, hol, eq⟩ := r.stream v
  have f := ((h.hol t.pool (W H)).comp port into).atZ near
  have d : HolAt φ X := hol.atZ (.disc ..)
  have n : NearZ q ((G) ⁻¹' disc (Roll.scope b.page b.f) X) :=
    mem_nhdsZ.mp (screen.contAtZ.tendsto (mem_nhdsZ.mpr (.disc ..)))
  funext i
  have p := unique (f.sub (.const (fee))) (d.comp screen) ?_ (Pi.single i 1)
  · rw [f.difZ_sub (.const _), difZ_const, sub_zero, d.difZ_comp screen,
      (eq _ mem_disc_self).2, dotProduct_comm] at p
    refine p.trans ?_
    exact congrArg (· ⬝ᵥ _) (funext fun j => (screen.difZ_apply j _).symm)
  · exact (near.inter n).mono fun _ ho => (r.price h (into ho.1)).symm.trans (eq _ ho.2).1

local notation "u" => Jᵀ *ᵥ σ.kit.du H (pin σ H X)

theorem gradient (cheap : Price (-b.d) J)
    (rate : ExactPrice (b.d + 2 * b.f * pitchFee b.page) ((u) 3)) :
    Price (b.d * c 9.8) ((σ.b.reed W * (u) 3)⁻¹ •
      (fun i => difZ (phase ∘ g.port) q (Pi.single i 1)) -
      ((u) 3)⁻¹ • (u)) := by
  rw [r.momentum h into port near screen v, mul_inv_rev, ← smul_smul,
    ← smul_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  exact (rate.inv.price.smul (cheap.transposeZ.mulVec (r.gap v).1)).mono (by eprice [b.yr.pos])

end Tune

end

/-!
## Conversion rates

Put together the geometry of the atlas and G waves at a
listening point. Calibrate the TT exchange coin.
-/

section

open ZoomCalc T.Glide Place G G.Lyre G.Head Band.Pre
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

variable [E.Size] [Pen.Press]

structure Instruments (σ : Skin b.page) (a : Atlas b) : Prop extends Ruler b σ where
  pane : a.Pane
  venue : a.Venue
  law : Aurora.Weather.Law a
  ready : b.Ready
  tariff : a.Tariff

/-- Frequency fee and expected polarization transfer fee, in ordinary units. -/
abbrev nCost (b : Book) := (Rung.freq : ℝ) * b.d + b.i 16
abbrev transfer (b : Book) := -(5 * b.d + 3 * nCost b - Roll.cane b.page b.f)
abbrev pitchCost (b : Book) := b.d + 2 * b.f * pitchFee b.page

variable (σ : Skin b.page) (a : Atlas b) (c : a.Cell) (t : Target b.page) (p : KV 4) (reed : K)

local notation "X" => b.ann.pocketChart p
local notation "pt" => pin σ t.hue X
local notation "du₀" => σ.kit.du t.hue pt
local notation "J₀" => a.paneJac c p
local notation "n" => a.freq (Node.root (Job.cut t))

/-- Exchange data at a listening spot, given a G carrier frequency. -/
def coin : Coin where
  J := J₀
  unit := a.paneUnit c
  du := du₀
  C := σ.kit.cov t.hue pt
  amp := σ.kit.amp t.hue pt
  face := reed * ((J₀)ᵀ *ᵥ du₀) 3 / n ^ 3

namespace Instruments

variable {σ a c t p reed} (I : Instruments σ a)
    (win : p ∈ a.window c)
    (v : Listening σ t.hue (b.ann.pocketChart p))
include I

local notation "q" => Glass.back (a.lensAt c) p
local notation "ℓ" => coin σ a c t p reed

theorem freq : ExactPrice (-nCost b) n := by
  have h := I.tariff.base.mul (ExactPrice.mon (-(0 + 1) * b.i 16))
  unfold nCost Atlas.freq Book.boost
  simpa only [Node.root, Job.date, Fin.val_zero, Nat.cast_zero, zero_add, neg_mul, one_mul,
    neg_add] using h

include win

private theorem lens_window : p ∈ Glass.window b.d (a.lensAt c).y := I.venue.y_eq c ▸ win

private theorem patch : q ∈ Glass.patch := (I.venue.lit c).into_back (I.lens_window win)

theorem band : p ∈ b.ann.pocketBand := (I.venue.lit c).band (I.lens_window win)

theorem tube : X ∈ b.ann.tube := by
  have h : b.ann.pocket p ∈ b.ann.band := I.band win
  change b.ann.Wide (b.ann.pitch (b.ann.chart (b.ann.pocket p)))
  rwa [I.ready.regular.pitch_chart h]

include v

theorem tip :
    ExactPrice (pitchCost b) (((J₀)ᵀ *ᵥ du₀) 3) ∧
      Price (0.6 * b.d) ((((J₀)ᵀ *ᵥ du₀) 3)⁻¹ • ((J₀)ᵀ *ᵥ du₀) - Pi.single 3 1) := by
  have e := (I.venue.lit c).right (I.lens_window win)
  exact Last.eye (pos b) I.law I.well I.pitch (I.venue.lit c) (I.patch win)
    (by rw [e]; exact I.band win) (v.lit I.toRuler) (by rw [v.spec.2, e])

private theorem weight (r : ExactPrice (-Roll.cane b.page b.f) reed) :
    Price (transfer b - b.i 5) (ℓ).weight ∧ Low (transfer b + b.i 5) (ℓ).weight := by
  have face : ExactPrice
      (-Roll.cane b.page b.f + pitchCost b - ↑(3 : ℕ) * (-nCost b)) (ℓ).face :=
    (r.mul (I.tip win v).1).div (I.freq.pow 3)
  have amp : ExactPrice 0 (ℓ).amp := (v.ribbon I.toRuler).amp
  have two : ExactPrice 0 (2 : K) := by ezprice []
  have k := (face.inv.neg.div two).mul amp
  have g := I.pane.here win
  exact ⟨(k.price.mul (((I.pane.unit_price c).pow 2).div g.det_low.abs)).mono
    (by rw [I.ready.width]; unfold transfer pitchCost Book.fare; eprice [b.yr.pos]),
    (k.low.mul (((I.pane.unit_low c).pow 2).div g.det_price.abs g.det_low.abs.ne_zero)).mono
    (by rw [I.ready.width]; unfold transfer pitchCost Book.fare; eprice [b.yr.pos])⟩

theorem calibrated (r : ExactPrice (-Roll.cane b.page b.f) reed) :
    (ℓ).Ready b.d (transfer b) (b.i 5) (b.ann.gCart X) := by
  have m := v.ribbon I.toRuler
  have g := I.pane.here win
  have u := I.ready.regular
  obtain ⟨price, low⟩ := I.weight win v r
  obtain ⟨tip, cent⟩ := I.tip win v
  refine {
    pos := pos b
    symm := u.cart_symm (I.tube win)
    det := (u.cart_det (I.tube win)).ne
    jac := g.price
    jac_det := g.det_ne
    unit := (I.pane.unit_low c).mono
      (by
        have h : 2 * b.w ≤ b.i 5 := by rw [I.ready.width]; unfold Book.fare; eprice [b.yr.pos]
        have h' : b.i 5 ≤ b.d := by eprice [b.yr.pos]
        linarith only [h, h'])
    amp := m.amp
    tip := tip.ne_zero
    price := price
    low := low
    central := cent.mono (by linarith only [pos b])
    pol := m.cov.mono (neg_le_neg I.fee)
    null := m.null
    orth := m.orth
    pair := m.pair
    flat := ?_
  }
  have h := (I.venue.lit c).flat (I.patch win)
  rw [g.metric] at h
  exact h.mono (by linarith only [pos b])

omit win in
theorem approx (i) : Price (1e8 * b.d) (badge σ t X i - (ℓ).test i) :=
  ((v.ribbon I.toRuler).approx _ (I.well.ink.vel t.pool t.vertex) i).mono (by
    rw [I.f, mul_assoc]; eprice [b.yr.pos])

theorem gradient [ArcTheory] [ElemTheory] {k T z : K} (r : Tune b σ t k T z)
    {s : Sprite b σ.b} (h : s.Tone (a.y c) t.hue)
    {Q} (patch : Q ∈ Glass.patch) (eq : (a.lensAt c).port Q = p) :
    let u := (J₀)ᵀ *ᵥ du₀
    let l := s.speaks t.hue t.pool (t.spoke k T z t.hue)
    Price (b.d * ADS.c 9.8) ((σ.b.reed (t.spoke k T z) * u 3)⁻¹ •
      (fun i => difZ (l ∘ (a.lensAt c).port) Q (Pi.single i 1)) - (u 3)⁻¹ • u) := by
  subst p
  have g := I.venue.lit c
  have near : NearZ Q Glass.patch := by
    refine ⟨0, fun x hx => ?_⟩
    simpa [Glass.patch] using
      And.intro (((mem_disc.mp hx).price 2).add patch.1) (((mem_disc.mp hx).price 3).add patch.2)
  have tip := (I.tip win v).1
  have cheap := (I.pane.here win).price
  rw [Atlas.paneJac, g.left patch] at tip cheap ⊢
  refine r.gradient h (I.venue.y_eq c ▸ g.into) g.hol near ?_ v cheap tip
  exact HolAt.comp (g := b.ann.pocketChart) (f := (a.lensAt c).port)
    ⟨_, (Geo.Spring.chart I.ready.regular).hol _ (I.band win)⟩ (g.hol.atZ near)

end Instruments
end

/-!
## Standing hypotheses for a calibrated G transaction
-/

open ZoomCalc Place Aurora G G.Lyre G.Head Band.Pre
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket] [Pen.Press]
variable {b : Book}

/-- Our interface with the rig and annual calibration. -/
structure License (o : Office b) (σ : Skin b.page) : Prop
    extends Instruments σ o.a where
  roll : o.g = σ.b
  soft {X h} : o.soft X h → Listening σ h X
  cut {X} : Fuzzy b.stepup (b.ann.level X) → σ.kit.cut X = 1
  background {c p h} : p ∈ o.a.window c → p ∈ Spot o.toJar h → ∀ a,
    Quiet b.d (b.ann.pocketChart p) o.oracle.Λ (o.oracle.venue a) ∧
    o.oracle.venue a (b.ann.pocketChart p) = nominal b.ann (b.ann.pocketChart p)
  speak {s : Show o.toJar} {y f} : s.Valid →
    (o.house s .warm).Feedback (o.rig.furnace .wall) 0 y f →
    (∃ q, Price q y) →
    ∀ {t k T z}, Tune b σ t k T z → ∀ a,
    Broadcast σ (enc 0 (t.spoke k T z) 0) o.oracle.Λ (o.oracle.venue a) (y a) (f a)

namespace License

variable {o : Office b} {σ : Skin b.page} (l : License o σ)
include l

open scoped Classical in
theorem dye (v θ X s) :
    o.dyeG (Sky.rest v, θ, X) s = star (σ.b.stream s X) := by
  have e : Finset.univ.filter (fun h => s.hard h ≠ 0) = s.allHard := by
    ext; simp [Score.allHard]
  have r : flight (Sky.rest v) X = X :=
    calc
      _ = (Rotate.Iso.az 0 0).pos X := by
        rw [Rotate.Iso.pos_az]; funext i; fin_cases i <;> rfl
      _ = X := by rw [Rotate.Iso.az_zero, Rotate.Iso.pos_ident]
  simp only [Jar.dyeG, e, l.roll, r]
  rfl

theorem shade [ArcTheory] {t k T z} (r : Tune b σ t k T z)
    {p} (spot : p ∈ Spot o.toJar t.hue) (v θ) :
    ExactPrice 0 (o.dyeG (Sky.rest v, θ, b.ann.pocketChart p) (t.spoke k T z)) := by
  obtain ⟨_, _, e⟩ := r.stream (l.soft spot.2)
  rw [l.dye, (e _ mem_disc_self).1]
  exact (ExactPrice.phase _).conj

end License

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Last
