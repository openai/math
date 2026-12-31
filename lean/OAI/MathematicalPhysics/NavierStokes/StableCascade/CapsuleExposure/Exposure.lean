module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Ignite

/-!
# Capsules; exposure through the Cape

* Capsules = actual real payload type, versus the complex `VF` used
  on the pushing (packet-making) side.
* Price and replay the Exit stage `expose`. Its transmission
  (proxy; sign payloads) includes the marker/sign lane control
  and the transition from invisible to full, through the dye.
  Prove the lane law, including on tangents, at invisibility.
* Here the packet cost is coarse (no velvet input credit needed);
  higher and sharper estimates, also for other packets, in Mint.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
noncomputable section

open Set Metric Function

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol
open Packet LocalizedVorticity.SDK MemoryGeometry Cabin
open scoped FastVector Arrow.RawVS RawVS
open Studio (current)
open Grimoire (desk)

open Booth Armor Cost

section
variable {m : ℕ} {r : ℝ} (x y : Pkt m r)

lemma vf_sub : vf (x - y) = vf x - vf y := funext fun _ => map_sub ..

lemma vf_add : vf (x + y) = vf x + vf y := funext fun _ => map_add ..

lemma vf_smul (a : ℝ) : vf (a • x) = (a : ℂ) • vf x :=
  funext fun z => by rw [Complex.coe_smul]; exact map_smul (ofRealVec ℂ) a (x z)

lemma vf_zero : vf (0 : Pkt m r) = 0 := funext fun _ => map_zero _

lemma vf_inj : Injective (@vf m r) :=
  fun _ _ h => Sm.ext fun z => (ofRealVecLI ℂ).injective (congrFun h z)

lemma vf_isPacket : LocalizedVorticity.IsPacket r (vf x) := x.cell

lemma vf_sup : LocalizedVorticity.SupLe (vf x) (bcNorm 0 (⇑x)) :=
  fun z => LocalizedVorticity.complexify_le ((x.atOrder 0).norm_apply_le z)

lemma vf_jets : LocalizedVorticity.Jets m ‖x‖ (vf x) :=
  fun z _ => (x.jet z).map_of_le_one _ norm_ofRealVec_le_one

lemma vf_test {a} : TestVF a (fun _ => vf x) := fun _ _ => Test.real _

lemma norm_vf {x : Pkt m r} {A} (h : LocalizedVorticity.Jets m A (vf x)) : ‖x‖ ≤ A :=
  x.norm_le_iff.mpr ((LocalizedVorticity.reVF_complexify x) ▸ LocalizedVorticity.jet_reVF h)

end

open Hangar (order)
variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

local notation "T" => current i
local notation "D" => desk i

/-- Small exponent in visc units. Exponential is P (packet/reader credit). -/
abbrev costP := p.B 998.6

/-- A price well (in visc units) below `counter`. -/
abbrev exitCost := Expo.visc * 1e41

lemma exitCost_lt [Funding] : exitCost < counter := by separate

lemma Floor.expense (f : Floor i) : scalePower whisper i ≤ scalePower exitCost i := by bursar f

lemma Floor.capsule (f : Floor i) {g : LocalizedVorticity.VF}
    (h : LocalizedVorticity.IsPacket (T).x.exitRad g) (r : LocalizedVorticity.RealVF g) :
    vf (capsuleOf i g) = g := by
  have p' : LocalizedVorticity.IsPacket (radius .send i) g :=
    h.mono (by unfold radius Dock.power; bursar f)
  exact Pkt.serve_cell p' r

local notation "c" => Rental.caps Phase.late i

lemma Floor.beat (f : Floor i) : 1 ∈ Cabin.beat c :=
  ⟨le_rfl, f.V.trans (f.V_beat .late).2⟩

lemma Floor.full (f : Floor i) : order ∈ reach c := ⟨by decide, f.depth⟩

lemma Floor.fee (f : Floor i) : Cape.fee T order 1 ≤ scalePower exitCost i / 2 := by
  rw [Cape.fee, LocalizedVorticity.Caps.tax_eq _ f.depth, mul_one]
  norm_num [order]
  bursar f

/-! ## Exposure -/

open Slate

abbrev exitScore (i : ℕ) := (desk i).cape.score
local notation "S" => exitScore i

abbrev liftSign (i) (η : (Qty .sign).raw i) := fun j => (η j : ℂ)

abbrev exitClip (i : ℕ) (e) := Slate.clip (current i) .late .exit e

abbrev uncap (i : ℕ) := Slate.unveil (current i) (desk i)
abbrev exitTape (i : ℕ) (e β η) :=
  Feedback.emit (Rental.caps .late i) (desk i).cape.score (uncap i e β η).J

abbrev primary (i : ℕ) (e) := (uncap i e 0 1).sign

lemma Floor.arrange (f : Floor i) {e} (h : Suit T .late e) :
    Cape.Arranged T S (exitClip i e) (Slate.tip T D .late e) :=
  h.arranged f.license

lemma exit_pace {e} (h : Suit T .late e) :
    LocalizedVorticity.Pace (S).I order 1 (exitClip i e).w :=
  (h.exit.mono (subset_univ _)).pace

structure Exposure (i : ℕ) (e : LocalizedVorticity.Env)
    (β : ℂ) (η : Sign (Width.table i) → ℂ) : Prop where
  suit : Suit (current i) .late e
  dye : ‖β‖ ≤ 1
  stock j : ‖η j‖ ≤ Cape.window (current i)

namespace Exposure
variable {e β η} (h : Exposure i e β η) (f : Floor i)
include h f

lemma relit : Cape.Relit T S (exitClip i e) β (uncap i e β η) :=
  f.license.cape.glow (f.arrange h.suit) h.dye h.stock

lemma radiant : LocalizedVorticity.Radiant c ((T).active .late) S (exitClip i e) (uncap i e β η).J :=
  (h.relit f).toRadiant

lemma packet (j) : LocalizedVorticity.IsPacket (T).x.exitRad
    ((uncap i e β η).sign j) := (h.relit f).has j

lemma jets (j) : LocalizedVorticity.Jets order (scalePower exitCost i) ((uncap i e β η).sign j) :=
  ((h.relit f).silky f.full f.beat (exit_pace h.suit) j).jetOn.weaken
    (f.fee.trans (half_le_self (scalePower_pos _ _).le))

lemma clear : ProxyOK i .late (exitTape i e β η) :=
  (f.volume .late).clear f (h.radiant f)

lemma lane (u : β = 0) (j) : (uncap i e β η).sign j = η j • primary i e j := by
  rw [u]; exact f.license.cape.lane (f.arrange h.suit) h.stock j

end Exposure

lemma WeatherTest.uncap (f : Floor i) {m e} {β} {η : ℂ → Sign (Width.table i) → ℂ}
    (h : WeatherTest i .late m e) (tb : Test m β) (tt : ∀ j, Test m fun z => η z j)
    (col : ∀ z ∈ disk, Exposure i (e z) (β z) (η z)) :
    TestTape m univ (fun z => (uncap i (e z) (β z) (η z)).J) ∧
      ∀ j, TestVF m (fun z => (uncap i (e z) (β z) (η z)).sign j) :=
  f.license.cape.test_glow (h.clip .exit) (h.tip f) tb tt
    (fun z hz => f.arrange (h.suit z hz)) (fun z hz => (col z hz).dye) fun z hz => (col z hz).stock

abbrev uncapHere (i : ℕ) (x) (η) := uncap i (env i .late x) (dye i .late x) (liftSign i η)

/-- Eligibility on real calls. -/
def ExposePoint (i) (x : Fog.raw i) (y) :=
  Exposure i (env i .late x) (dye i .late x) (liftSign i y)

namespace ExposePoint

variable {x y} (h : ExposePoint i x y)
include h

lemma real (f : Floor i) :
    TestTape .real univ (fun _ => (uncapHere i x y).J) ∧
      ∀ j, TestVF .real (fun _ => (uncapHere i x y).sign j) :=
  (realWeatherTest h.suit).uncap f (Test.real x.2) (fun _ => Test.real _) (fun _ _ => h)

lemma encore (f : Floor i) :
    Encore i .late .exit S x (uncapHere i x y).J where
  slot := f.cape_slot
  radiant := ⟨_, (f.volume .late).allows, h.radiant f⟩
  dispatch := (f.volume .late).dispatch f (h.radiant f) ((h.real f).1.mono (subset_univ _))
  start _ := f.seam_zero (h.relit f).start
  finish e := (e rfl).elim
  pace := f.retax (le_refl 100) ((h.relit f).pace (f.reach20 _) (f.V_beat _)
    (f.pace20 h.suit.exit.pace))

lemma literal (f : Floor i) (j) :
    vf ((expose i (x, y)).2 j) = (uncapHere i x y).sign j :=
  f.capsule (h.packet f j) (TestVF.real_iff.mp ((h.real f).2 j) _ origin_disk)

lemma sends (f : Floor i) :
    exitTape i (env i .late x) (dye i .late x) (liftSign i y) = tape i (expose i (x, y)).1 :=
  (h.encore f).dispatch.eqn

lemma dark (f : Floor i) (u : x.2 = 0) : (expose i (x, y)).1 = 0 :=
  SmTime.ext (fun _ => (h.encore f).dispatch.silence f (fun _ =>
    congrFun ((h.relit f).dark (by simp [dye, u])) _))

lemma invis (f : Floor i) (u : x.2 = 0) (j) :
    vf ((expose i (x, y)).2 j) = (y j : ℂ) • primary i (env i .late x) j :=
  (h.literal f j).trans (h.lane f (by simp [dye, u]) j)

end ExposePoint

/-! ## Exposure pencils; quotes -/

abbrev lineSign (i : ℕ) (y v) (z : ℂ) := liftSign i y + z • liftSign i v

omit [Params] [Rental] [Roster] [Fleet] [Grimoire] in
lemma sign_real (y v) (t : ℝ) : lineSign i y v t = liftSign i (y + t • v) := by
  funext j; simp [lineSign, liftSign]

abbrev SignFee (B) (i) (y v) :=
  ∀ z ∈ disk, ∀ j, ‖lineSign i y v z j‖ ≤ B

structure ExposeDisk (i) (x u : Fog.raw i) (y v : (Qty .sign).raw i) : Prop where
  weatherDisk : WeatherDisk i .late x u
  fee : SignFee (Cape.window (current i)) i y v

/-- A fax and its complex continuation. -/
structure ProxyPath (i) (q : ℂ → Tape) (g : ℝ → Fax.raw i) : Prop where
  clear z : z ∈ disk → ProxyOK i .late (q z)
  test : TestTape .hol univ q
  real (t : ℝ) : (t : ℂ) ∈ disk → q t = tape i (g t)

omit [Width] [Roster] [Fleet] [Grimoire] in
lemma ProxyDisk.proxyPath {x v} (h : ProxyDisk i .late x v) :
    ProxyPath i (tapeLine i x v) (fun t => x + t • v) :=
  ⟨h, test_tapeLine x v, fun t _ => real_tapeLine x v t⟩

abbrev uncapDisk (i : ℕ) x u y v z :=
  uncap i (fieldLine i .late x u z) (dyeLine i .late x u z) (lineSign i y v z)

abbrev exitTapeDisk (i : ℕ) x u y v z :=
  exitTape i (fieldLine i .late x u z) (dyeLine i .late x u z) (lineSign i y v z)

abbrev exposePath (i : ℕ) (x u : Fog.raw i) (y v : (Qty .sign).raw i) (t : ℝ) :=
  expose i (x + t • u, y + t • v)

namespace ExposeDisk
variable {x u y v} (h : ExposeDisk i x u y v)
include h

section

omit [Grimoire]

lemma exposure {z} (hz : z ∈ disk) :
    Exposure i (fieldLine i .late x u z) (dyeLine i .late x u z) (lineSign i y v z) :=
  ⟨h.weatherDisk.suit _ hz, h.weatherDisk.dye _ hz, h.fee _ hz⟩

lemma real {t : ℝ} (ht : (t : ℂ) ∈ disk) :
    ExposePoint i (x + t • u) (y + t • v) := by
  have k := h.exposure ht
  rw [fieldLine_real, dyeLine_real, sign_real] at k; exact k

lemma base : ExposePoint i x y := by
  simpa using h.real (t := 0) (in_disk (by simp))

end

lemma test (f : Floor i) :
    TestTape .hol (S).J (fun z => (uncapDisk i x u y v z).J) ∧
      ∀ j, TestVF .hol (fun z => (uncapDisk i x u y v z).sign j) :=
  (h.weatherDisk.hol.uncap f
    ((Test.real _).add (Test.mul differentiableOn_id (Test.real _)))
    (fun _ => (Test.real _).add (Test.mul differentiableOn_id (Test.real _)))
    (fun _ => h.exposure)).imp_left (fun t => t.mono (subset_univ _))

lemma sign (f : Floor i) (j) (t : ℝ) (ht : (t : ℂ) ∈ disk) :
    (uncapDisk i x u y v t).sign j = vf ((exposePath i x u y v t).2 j) := by
  rw [uncapDisk, fieldLine_real, dyeLine_real, sign_real]
  exact ((h.real ht).literal f _).symm

lemma proxyPath (f : Floor i) :
    ProxyPath i (exitTapeDisk i x u y v) (fun t => (exposePath i x u y v t).1) where
  clear _ hz := (h.exposure hz).clear f
  test := (f.feedback .late).test (fun _ hz => (h.exposure hz).radiant f) (h.test f).1
  real t ht := by
    rw [exitTapeDisk, fieldLine_real, dyeLine_real, sign_real]
    exact (h.real ht).sends f

lemma lens (f : Floor i) : Lens (scalePower exitCost i) (exposePath i x u y v) :=
  (((f.volume .late).lens f (fun _ hz => (h.exposure hz).radiant f) (h.test f).1
    (h.proxyPath f).real).weaken f.expense).prod
    (Lens.pi (f := fun t => (exposePath i x u y v t).2) (scalePower_pos _ _).le (fun j =>
      Lens.pkt ((h.test f).2 j) (fun _ hz => (h.exposure hz).jets f j)
        (fun t ht => congrFun (h.sign f j t (in_disk ht)))))

end ExposeDisk

omit [Params] [Rental] [Roster] [Fleet] [Grimoire] in
lemma sign_fee {y v : (Qty .sign).X} {Y V} {b : ℝ}
    (hy : Represents Y y) (hv : Represents V v) (n : ‖y‖ ≤ Real.exp b) (m : ‖v‖ ≤ Real.exp b) :
    Ev i, SignFee (2 * scalePower (b + 1) i) i (Y i) (V i) := by
  have r := Real.exp_lt_exp.mpr (lt_add_of_pos_right b zero_lt_one)
  filter_upwards [hy.eventually_lt (n.trans_lt r), hv.eventually_lt (m.trans_lt r)] with i a b'
  intro z hz j
  rw [two_mul]
  apply (norm_add_le (↑(Y i j) : ℂ) (z * ↑(V i j))).trans
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  exact add_le_add ((norm_le_pi_norm (Y i) j).trans a.le)
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_disk hz)).trans
      ((norm_le_pi_norm (V i) j).trans b'.le))

variable [Funding]

lemma sign_window {y v : (Qty .sign).X} {Y V}
    (hy : Represents Y y) (hv : Represents V v) (n : ‖y‖ ≤ Q) (m : ‖v‖ ≤ Q) :
    Ev i, SignFee (Cape.window (current i)) i (Y i) (V i) := by
  filter_upwards [sign_fee hy hv n m, Funding.floor] with i s f z hz j
  exact (s z hz j).trans (by bursar f)

lemma exposeDisk_ev {x u} {y v : (Qty .sign).X} {X U Y V}
    (m : MutedFog x) (hx : Represents X x) (g : FogFee 1 u) (hu : Represents U u)
    (n : ‖y‖ ≤ Q) (hy : Represents Y y) (k : ‖v‖ ≤ Q) (hv : Represents V v) :
    Ev i, ExposeDisk i (X i) (U i) (Y i) (V i) := by
  filter_upwards [weatherDisk_ev (a := .late) m hx g hu, sign_window hy hv n k]
    with i d j using ⟨d, j⟩

lemma exposePoint_ev {x} {y : (Qty .sign).X} {X Y} (m : MutedFog x) (hx : Represents X x)
    (n : ‖y‖ ≤ Q) (hy : Represents Y y) :
    Ev i, ExposePoint i (X i) (Y i) :=
  (exposeDisk_ev m hx fog_tariff.zero Represents.zero n hy n hy).mono fun _ d => d.base

namespace Opera

lemma expose_quote : Quote (Fog ×ₚ Qty .sign) (Fax ×ₚ Batch .send .sign)
    exposeOk Booth.expose (FogFee ×ₜ normFee Q) counter exitCost where
  safe := fog_safe.prod (safe_norm _ Rate.sign)
  tariff := fog_tariff.prod (tariff_norm _ Rate.sign)
  lens m hx g hu := by
    refine ⟨_, Growth.refl _, ?_⟩
    filter_upwards [exposeDisk_ev m.1 hx.fst g.1 hu.fst m.2 hx.snd
      (by simpa using g.2) hu.snd, Funding.floor] with i d f
    exact d.lens f

lemma expose_represents {x X} (h : exposeOk x) (hx : Represents X x) :
    Represents (fun i => Booth.expose i (X i)) (expose.out x) :=
  expose_quote.rep h hx

lemma expose_bound {x} (h : exposeOk x) : Whisper (expose.out x).1 := by
  obtain ⟨X, hx⟩ := exists_represents x
  apply whisper_of
  apply (expose_represents h hx).fst.norm_le_exp_iff.mpr
  apply Growth.of_le_scalePower
  filter_upwards [exposePoint_ev h.1 hx.fst h.2 hx.snd, Funding.floor] with i d f
  exact (d.encore f).dispatch.bound

lemma plays_exit {x} (h : exposeOk x) :
    Aura.CanPlay .late .exit exitScore x.1 (expose.out x).1 := by
  obtain ⟨Y, hy⟩ := exists_represents x.2
  apply playback h.1 (by simp)
  intro X hx
  refine ⟨fun i => (uncapHere i (X i) (Y i)).J, (expose_represents h (hx.prod hy)).fst, ?_⟩
  filter_upwards [exposePoint_ev h.1 hx h.2 hy, Funding.floor] with i d f
  exact d.encore f

/-! ## Invisibility -/

private abbrev white := tint .sign (blank _)

private lemma lane_invis {w g} (h : exposeOk (w, g)) (u : w.2 = 0) :
    (expose.out (w, g)).1 = 0 ∧
    ∀ j, cget (expose.out (w, g)).2 j = cget g j • cget (expose.out (w, white)).2 j := by
  obtain ⟨w, r⟩ := w
  change r = 0 at u; subst r
  have n : exposeOk ((w, 0), white) :=
    ⟨h.1, (norm_tint ..).trans (by trop)⟩
  have hy : Represents (fun _ _ => (1 : ℝ)) white := represents_tint (represents_reprSeq _)
  have hx := (represents_reprSeq w).prod (Represents.zero (X := 𝓡))
  obtain ⟨G, hg⟩ := exists_represents g
  have X := expose_represents h (hx.prod hg)
  constructor
  · apply X.fst.eq
    apply Represents.zero.congr
    filter_upwards [exposePoint_ev h.1 hx h.2 hg, Funding.floor] with i d f
    exact (d.dark f rfl).symm
  intro j
  obtain ⟨J, hj⟩ := exists_represents j
  apply (X.snd.cget hj).eq
  apply ((hg.cget hj).smul ((expose_represents n (hx.prod hy)).snd.cget hj)).congr
  filter_upwards [exposePoint_ev h.1 hx h.2 hg,
    exposePoint_ev h.1 hx n.2 hy, Funding.floor] with i d l f
  apply vf_inj
  simp only [vf_smul, d.invis f rfl, l.invis f rfl, Complex.ofReal_one, one_smul]

open Filter Topology

lemma expose_stable : Stable expose := expose_quote.regular

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
lemma beam_dark {w : Dot Fog.X} (hv : w.r = 0) (t) : (beam w t).2 = 0 := by
  change beam w.r t = 0
  rw [hv]; simp [beam]

lemma expose_zero {x y} (h : expose.At x y) (hv : x.l.r = 0) : y.l = 0 := by
  apply ((expose_stable.shoots h).clm (ContinuousLinearMap.fst ..)).eq Shows.zero
  filter_upwards [expose_stable.near h.ok] with t ht
  exact (lane_invis ht (beam_dark hv t)).1

lemma expose_blank {w g y} (h : expose.At ⦗w, g⦘ y) (hv : w.r = 0) (hg : g = 0) : y.r = 0 := by
  apply ((expose_stable.shoots h).clm (ContinuousLinearMap.snd ..)).eq Shows.zero
  filter_upwards [expose_stable.near h.ok] with t ht
  apply ColArray.ext; intro j
  change expose.Ok (beam w t, beam g t) at ht
  apply ((lane_invis ht (beam_dark hv t)).2 j).trans
  rw [cget_zero, show beam g t = 0 by rw [hg]; simp [beam],
    cget_zero, zero_smul]

lemma expose_lane {w g h y z} (j : Ultra (Idx .sign))
    (hy : expose.At ⦗w, g⦘ y) (hz : expose.At ⦗w, h⦘ z) (hv : w.r = 0)
    (a : cget g.val j = cget h.val j) (b : cget g.vel j = cget h.vel j) :
    cget y.r.val j = cget z.r.val j ∧ cget y.r.vel j = cget z.r.vel j := by
  let L : (Fax ×ₚ Batch .send .sign).X →L[𝓡] CascadeTransport.Parcel .send :=
    (cgetL j).comp (ContinuousLinearMap.snd ..)
  apply Prod.mk.inj
  apply ((expose_stable.shoots hy).clm L).eq ((expose_stable.shoots hz).clm L)
  filter_upwards [expose_stable.near hy.ok, expose_stable.near hz.ok] with t ht kt
  change expose.Ok (beam w t, beam g t) at ht
  change expose.Ok (beam w t, beam h t) at kt
  refine ((lane_invis ht (beam_dark hv t)).2 j).trans
    (Eq.trans ?_ ((lane_invis kt (beam_dark hv t)).2 j).symm)
  simp only [beam, cget_add, cget_smul, a, b]

end Opera
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
