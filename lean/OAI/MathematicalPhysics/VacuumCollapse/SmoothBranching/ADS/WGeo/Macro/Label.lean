module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.KRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MacroStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MacroStar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroFine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroLees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Throttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro.Incident
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cover
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Read the chamber; the weight and marked readings

Delivering the real-K bridge from optical delay on incident twistors.

* `Projection`: rough real motion control and reading of delay
  on any incident representative.
* `Projection.lens`: identification of chart Hamiltonian with `chamber`
  to all orders, so `Relay` applies.
* `Projection.read_gust`: wind at the mark is a corrected velocity.
* `Projection.cue`: comparison for marked momentum with an averaged
  standard current. Uses small sensor (here in form of small axial
  optic values) and the velocity reading of the current.
* We also supply the twistor arc geometry for our model estimates,
  in the form of `Airway`.

We put together the actual Pack, Loop, sensor and steering inputs.
See ADS hgeo, proposition on the frequency weight.

* First the readout at the mark of wind and delay (`StarTheory`).
  This is available already at the sensor stage.
* Then, in the cleared setting, `RayStep`: for fits throughout a large
  time range, an effective step inequality even with errors. This also
  includes compatibility with the current used on marked rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped FilterAll Ultra.Grow

section

open Set Filter
open scoped ContDiff Matrix Topology

open Ultra ZoomCalc
open scoped FastInstances FastInstances.Normed

open Ray Pack Delay
open scoped Real

section

variable [Zoom]

omit [Zoom] in
lemma round_south (u : ℝ) (z : Strip) :
    rRound (-π) (send true u z) = send false u z := by
  have e (n : S2) : (S3.polar (-π) n).1 = -oneQ := by
    change packQ (Real.sin (-π) • _) (Real.cos (-π)) = _
    rw [Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi, neg_zero, zero_smul]
    rw [oneQ, ← packQ_neg, neg_zero]
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [rRound, S3.val_mul, e, neg_mulQ, one_mulQ]
  rfl

variable [KRaysAPI]

lemma kChart_smul (a : K) (y p : Blade) :
    ((kChart y p).1, a • (kChart y p).2) = kChart y (a • p) := by
  obtain ⟨xr, hx⟩ := exists_reads y
  obtain ⟨pr, hp⟩ := exists_reads p
  obtain ⟨t, ht⟩ := exists_reads a
  have e := reads_kChart hx hp
  exact (e.fst.pair (ht.smul e.snd)).eq (reads_kChart hx (ht.smul hp))
    (.of_forall (Prod.ext rfl (turn_smul _ _ _).symm))

lemma aim_loc (k : K) (x : Deck) :
    KValid (twLoc 0 k (aimAt x)) ∧
    kRay (twLoc 0 k (aimAt x)) 0 =
      kChart ((-k/2) • x.1) (KSph.toSph x.2).1 := by
  obtain ⟨hn, he, hd⟩ := mom_spec (KSph.toSph x.2)
  rw [aimAt, needle, twAim, zero_smul, zero_add, one_div]
  exact ⟨kValid_loc _ _ hn _, by rw [kRay_loc _ _ hn, he, hd, one_smul]⟩

variable {k : K} {x : Deck} {u : Hy ℝ} {z : Hy Strip}

lemma north (hu : Reads k u) (hx : Reads x z) (hn : x.2 ≠ 0) :
    labelled ((krad x.2).sqrt • twLoc 0 k (aimAt x)) (send true u z) := by
  obtain ⟨v, l⟩ := aim_loc k x
  have p := krad_pos_iff.mpr hn
  have s := (K.sqrt_pos.mpr p).ne'
  refine ⟨v.smul s, ?_⟩
  rw [kRay_smul v s, l, K.sq_sqrt p.le, kChart_smul, KSph.krad_smul_toSph]
  exact reads_kChart ((hu.neg.div (.ofNat 2) (by norm_num)).smul hx.fst) hx.snd

lemma south {Z : Zond} (h : labelled Z (send true u z)) :
    labelled (twRot K.pi Z) (send false u z) := by
  refine ⟨h.1.rot _, ?_⟩
  rw [kRay_rot h.1, sub_eq_add_neg, kRay_add h.1]
  have rd : Reads (-K.pi) (-π) := (Reads.real π).neg
  exact (reads_kRound rd h.2 (kRay_ne h.1 0)).congr (.of_forall (round_south ..))

lemma incident [RaysAPI] {Z : Zond} {p : Hy Point} (h : labelled Z p) :
    ∃ a : Hy Tw, Ev (OnRay a 0 p) ∧ ∃ c : K, Reads (twPhase c Z) a := by
  have n := krad_pos_iff.mpr (kRay_ne h.1 0)
  have g := h.2.snd.krad
  have ex : Ev (∃ a, OnRay a 0 p) :=
    (Reads.zero.ev_lt g n).mono fun u => exists_onRay 0 (rad_pos_iff.mp u)
  obtain ⟨a, ha⟩ := ev_exists.mp ex
  exact ⟨a, ha, incident_of h ha⟩

end

/-! ## The chamber readout -/

def moment (p : Point) : V 3 :=
  (2 : ℝ)⁻¹ • (p.2 - S3.rotate p.1⁻¹ *ᵥ p.2)

def feed (a d : ℝ) (rot : V 3) (f : Point → ℝ) (p : Point) : ℝ :=
  a * f p + (d * rad p.2 + rot ⬝ᵥ moment p)

/-- Physical (against-step) velocity. -/
def recoil (f : Point → ℝ) (p : Point) : Space :=
  -vector (f ∘ unpack) (pack p)

structure Script (f : Point → ℝ) : Prop where
  diff {p : Point} (hp : p.2 ≠ 0) : DifferentiableAt ℝ (f ∘ unpack) (pack p)
  hom {p : Point} (hp : p.2 ≠ 0) {t : ℝ} (ht : 0 < t) :
    f (p.1, t • p.2) = t * f p

namespace Script

def sheet (b : Bool) (u a : ℝ) (f : Point → ℝ) (z : Strip) : ℝ :=
  a * f (send b u z)

lemma ne {b : Bool} {u : ℝ} {z : Strip} (hz : z.2 ≠ 0) :
    (send b u z).2 ≠ 0 :=
  rad_pos_iff.mp ((rad_launch b u z).symm ▸ mul_pos (den_pos _) (rad_pos_iff.mpr hz))

variable {f : Point → ℝ}

lemma paper (h : Script f) (b : Bool) (u a : ℝ) :
    Hamilton (sheet b u a f) where
  diff {z} hz := by
    rw [show sheet b u a f = (fun y => a * ((f ∘ unpack) ∘ launch b u) y) from
      funext fun _ => by simp [Function.comp_def, launch, unpack_pack, sheet]]
    exact ((h.diff (ne hz)).comp z (diff_launch ..)).const_mul _
  degree := by
    intro z hz t ht
    rw [sheet, loft, send_smul, h.hom (ne hz) ht, sheet, mul_left_comm]

lemma force (h : Script f) (b : Bool) {u : ℝ} (hu : u ≠ 0) (a : ℝ)
    {z : Strip} (hz : z.2 ≠ 0) :
    run (sheet b u a f) z =
      fderiv ℝ (recoup b u) (launch b u z) ((-a) • recoil f (send b u z)) := by
  rw [recoil, neg_smul_neg]
  exact run_chart b z hu a (h.diff (ne hz))

end Script

variable [Request] [Design] [Block]

/-- Interface to a real family and its modeled wave and speed.
`a` is a fixed inverse normalization.
`A` is the family of physical actions. -/
structure Projection (a : ℝ) (A : Hy (Point → ℝ)) (d : K) (Ω : Blade) (w : WallOsc) where
  D : Hy ℝ
  W : Hy (V 3)
  rd : Reads d D
  rw : Reads Ω W
  soft : SoftZ w
  inversion : winvert w = w
  laws : Ev (Script A)
  speed {p : Hy Point} (hp : Drum p) : ‖recoil A p‖ ≲ loss
  lip {p q : Hy Point} (hp : Drum p) (hq : Drum q) :
    ‖recoil A q - recoil A p‖ ≲ loss * ‖pack q - pack p‖
  transfer {p : Hy Point} {y : Hy Tw} {Z : Zond}
      (hr : Ev (OnRay y 0 p)) (hz : Reads Z y) :
    Reads (optic w w Z).re (feed a D W A p)

namespace Projection

variable {a : ℝ} {A : Hy (Point → ℝ)} {d k : K} {Ω : Blade} {w : WallOsc}
  {u : Hy ℝ} {z : Hy Strip} {x : Deck} (P : Projection a A d Ω w)
include P

lemma motor (b : Bool) (nz : Ev (u ≠ 0)) (bd : u ≲ 1) (r : ℝ) :
    Motor b u (Script.sheet b u (r*a) A) (fun p => (-(r*a)) • recoil A p) loss where
  laws := P.laws.mono fun h => h.paper ..
  u_bd := bd
  reach := by unfold loss; price []
  speed hp := by vgrow [P.speed hp]
  lip hp hq := by
    simp_rw [← smul_sub]
    vgrow [P.lip hp hq]
  field := filter_all _ => fun _ hz => (¡P.laws).force b ¡nz _ hz

variable [RaysAPI] [KRaysAPI] [OpticTheory]

lemma item {Z : Zond} {p : Hy Point} (hp : labelled Z p) :
    Reads (optic w w Z).re (feed a P.D P.W A p) := by
  obtain ⟨y, hr, c, hc⟩ := incident hp
  simpa only [optic_twPhase P.soft P.soft] using P.transfer hr hc

lemma lead (b : Bool)
    (hu : Reads k u) (hx : Reads x z) (hn : x.2 ≠ 0) :
    Reads (krad x.2 * glance k w x) (feed a P.D P.W A (send b u z)) := by
  have h := north hu hx hn
  have law (Z : Zond) : optic w w (twRot K.pi Z) = optic w w Z := by
    simpa only [P.inversion] using (optic_winvert P.soft P.soft Z)
  have read : Reads (optic w w ((krad x.2).sqrt • twLoc 0 k (aimAt x))).re
      (feed a P.D P.W A (send b u z)) := by
    cases b
    · rw [← law]
      exact P.item (south h)
    · exact P.item h
  rw [optic_hom P.soft P.soft, K.sq_sqrt (krad_nonneg _), KC.smul_re] at read
  exact read

lemma listen (b : Bool) (r : ℝ)
    (hu : Reads k u) (hz : Wide u z) (hx : Reads x z) :
    Reads (chamber (K.real r) k d Ω w x) (Script.sheet b u (r*a) A z) := by
  have R := hx.snd.krad
  have hn : x.2 ≠ 0 := by
    intro e
    have h := (R.high_iff (p := 0)).mp (by rw [e, krad_zero]; exact High.zero)
    simp_rw [stepR_zero] at h
    have bad : rad z.2 ≺ 1 := by ugrow [h]
    exact bad hz.scale.2
  rw [chamber, mul_sub]
  have t := hu.smul hx.fst
  have l := (P.lead b hu hx hn).sub (R.mul P.rd)
  have c := P.rw.kdot (t.cross3 hx.snd)
  have j := ((Reads.ofNat (A := K) 4).inv (by norm_num)).mul (t.kdot t)
  refine ((Reads.real r).mul (l.add (c.sub ((P.rd.mul R).mul j)))).congr (.of_forall ?_)
  intro
  have e : rad (send b u z).2 = _ := rad_launch b u z
  rw [feed, moment, send_spin, e, Script.sheet, smul_cross3, den, cell]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

lemma lens (hu : Reads k u) (nz : Ev (u ≠ 0)) (bd : u ≲ 1)
    (b : Bool) (r : ℝ) :
    LensRead b u (Script.sheet b u (r*a) A) (fun p => (-(r*a)) • recoil A p)
      loss (chamber (K.real r) k d Ω w) fee :=
  ⟨P.motor b nz bd r, loss_price, P.listen b r hu⟩

lemma one :
    LensRead true 1 (Script.sheet true 1 a A) (fun p => (-a) • recoil A p)
      loss (chamber 1 1 d Ω w) fee := by
  simpa only [one_mul, map_one] using P.lens Reads.one (.of_forall one_ne_zero) (.refl _) true 1

end Projection

/-! ## North -/

def gleam (d : K) (w : WallOsc) (n : KS2) : K :=
  (optic w w (twBroad 0 ((2 : K) • momUnit n))).re - d

def eye (k : K) (w : WallOsc) (n : KS2) (y : Blade) : K :=
  (optic w w (twLoc 0 k (needle n y))).re

def gust (k : K) (Ω : Blade) (w : WallOsc) (n : KS2) : Blade :=
  (fun i => -difZ (eye k w n) 0 (Pi.single i 1)) + cross3 (k • Ω) n.val

lemma gleam_eq (s k d : K) (Ω : Blade) (w : WallOsc) (p : Blade) :
    chamber s k d Ω w (0, p) = s * (krad p * gleam d w (KSph.toSph p)) := by
  rw [chamber_axis, glance, aimAt, needle, twAim, free_spSigma.zero_left, zero_smul, zero_add, smul_zero,
    twLoc, smul_zero]
  rfl

lemma eye_eq (k d : K) (Ω : Blade) (w : WallOsc) (n : KS2) (y : Blade) :
    eye k w n y = chamber 1 1 d Ω w (k • y, n.val) - detune 1 d Ω (k • y, n.val) + d := by
  rw [chamber, one_mul, add_sub_cancel_right, n.krad_val, one_mul, sub_add_cancel]
  rw [glance, aimAt, KSph.toSph_val_self]
  simp only [eye, twLoc, needle, twAim, zero_smul, zero_add, one_smul, smul_spSigma]
  rw [smul_comm k]

lemma detune_line (d : K) (Ω : Blade) (n : KS2) (v : Blade) :
    HasDifZ (detune 1 d Ω) (0, n.val) (v, 0) (Ω ⬝ᵥ cross3 v n.val) := by
  let l := Ω ⬝ᵥ cross3 v n.val
  let q := d * (4⁻¹ * (v ⬝ᵥ v))
  have i : HasDifZ (fun t : K => t) 0 1 1 := .id
  have h := (i.mul (.const l)).sub ((i.mul i).mul (.const q))
  simp only [one_mul, zero_mul, add_zero, sub_zero] at h
  refine h.congr_line (.of_forall ?_)
  intro t
  rw [smul_eq_mul, mul_one, zero_add, Prod.smul_mk, smul_zero, Prod.mk_add_mk,
    zero_add, add_zero]
  simp only [detune, one_smul, smul_kcross3, n.krad_val, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    l, q]
  ring

lemma gust_eq {d : K} {Ω : Blade} {w : WallOsc} {n : KS2}
    (proper : Proper (chamber 1 1 d Ω w) (0, n.val)) (k : K) :
    gust k Ω w n = k • (-X (chamber 1 1 d Ω w) (0, n.val)) := by
  funext i
  let v : Blade := Pi.single i 1
  have c : Ω ⬝ᵥ cross3 v n.val = -(cross3 Ω n.val i) := by
    rw [kcross3_swap, dotProduct_neg, ← kcross3_dot]
    rw [show v = Pi.single i 1 from rfl, dotProduct_single, mul_one]
  have de := detune_line d Ω n v
  rw [c] at de
  have h := (((proper.dx i).sub de).add (.const d)).dir_smul k
  rw [add_zero, sub_neg_eq_add] at h
  have e : HasDifZ (eye k w n) 0 v
      (k • (X (chamber 1 1 d Ω w) (0, n.val) i + cross3 Ω n.val i)) := by
    refine h.congr_line (.of_forall ?_)
    intro t
    rw [eye_eq k d Ω, smul_comm t k, zero_add]
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, zero_add, add_zero, v]
  rw [gust, Pi.add_apply, e.difZ, smul_kcross3]
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

def Hush (d : K) (w : WallOsc) : Prop :=
  ∀ n : KS2, Price (0.27 * s 600) (gleam d w n)

lemma Hush.soft {d : K} {w : WallOsc} (h : Hush d w)
    {r : K} (pr : Price 0 r) (k : K) (Ω : Blade) :
    Soft (chamber r k d Ω w) := by
  intro p hp
  rw [gleam_eq]
  simpa only [zero_add] using pr.mul (hp.krad.mul (h (KSph.toSph p)))

def shift (n : V 3) (v : Space) := v.2 - cross3 (imQ v.1) n

omit [Request] [Design] [Block] in
lemma wide_one {p : Hy (V 3)} (hp : rad p ≐ 1) : Wide 1 (0, p) :=
  ⟨by simp only [cell, smul_zero]; vgrow [], hp⟩

namespace Projection

variable [RaysAPI] [KRaysAPI] [OpticTheory]
  {a : ℝ} {A : Hy (Point → ℝ)} {d k : K} {Ω : Blade} {w : WallOsc}
  (P : Projection a A d Ω w)
  {u : Hy ℝ} {n : KS2} {p : Hy (V 3)}
include P

lemma read_gleam (hp : rad p ≐ 1) (hn : Reads n.val p) :
    Reads (gleam d w n) (a * A (1, p)) := by
  have g := P.one.listen (wide_one hp) (Reads.zero.pair hn)
  rw [gleam_eq, KSph.toSph_val_self, n.krad_val, one_mul, one_mul] at g
  simpa only [Script.sheet, send_zero] using g

lemma read_gust (hp : rad p ≐ 1) (hn : Reads n.val p) (hu : Reads k u) :
    Reads (gust k Ω w n) ((u*a) • shift p (recoil A (1, p))) := by
  have v := P.one
  rw [gust_eq (v.proper (wide_one hp) (Reads.zero.pair hn))]
  refine (hu.smul (v.north hp hn).2.neg).congr (.of_forall ?_)
  intro
  rw [shift, one_smul, Prod.smul_snd, Prod.smul_fst, imQ_smul, smul_cross3,
    ← smul_sub, neg_smul, neg_neg, mul_smul]

lemma marked (h : Hush d w) (pk : Price 0 k)
    (hp : rad p ≐ 1) (hn : Reads n.val p) (hu : Reads k u) :
    ∃ y : Blade, Price (0.13*s 600) (y-gust k Ω w n) ∧
      Reads y ((u*a) • (recoil A (1, p)).2) := by
  have v := P.one
  have tiny := (v.clearance (h.soft Price.one _ _) (wide_one hp) (Reads.zero.pair hn)).2
  have r := P.read_gust hp hn hu
  have e := r.sub (hu.smul ((v.north hp hn).1.cross3 hn))
  refine ⟨_, ?_, e.congr (.of_forall ?_)⟩
  · rw [sub_right_comm, sub_self, zero_sub]
    have pn : Price 0 n.val := price_krad_iff.mp (by rw [n.krad_val]; exact Price.one)
    simpa only [add_zero, zero_add] using (pk.smul (tiny.kcross3 pn)).neg
  intro
  rw [shift, Prod.smul_fst, imQ_smul, smul_cross3, neg_smul, smul_neg,
    ← mul_smul, smul_sub, sub_neg_eq_add, sub_add_cancel]

open Wave
variable [Book] [Loom] [Prime]

lemma performer (h : Hush d w) (width : LeanWidth u k) (φ : Word)
    (cov : Coverage k φ (chamber normalization k d Ω w)) :
    Performer u k (fun p => (-(book.factor⁻¹ * a)) • recoil A p) := by
  intro b
  have l := P.lens width.read (width.positive.mono fun r => r.ne')
    (by ugrow [width.tiny]) b book.factor⁻¹
  rw [map_inv₀] at l
  exact ⟨_, _, _, l, h.soft normalization_price _ _, cov⟩

end Projection

/-! ## Ready for a motion comparison

Compare `recoil` to a prescribed marked current. The small correction
in `shift` has been handled by axial clearance. The strategy is:
* compare gust to the negative reference by hypothesis;
* the reading of the reference tells us it is in chart units;
* pull back the Price bound, adjusting back to physical units.
-/

variable [Book]

lemma LeanWidth.of_pitch {u : Hy ℝ} {k : K}
    (factor : 0 < book.factor) (hk : ExactPrice pitch k) (pos : 0 < k)
    (hu : Reads k u) :
    LeanWidth u k where
  read := hu
  pos := pos
  factor := factor
  small := hk.price.high (by price [])
  room := by
    have h := (hu.inv pos.ne').high_iff.mp (hk.inv.price.high (show -(c 149 : ℝ) < -pitch by price []))
    simp only [stepR_eq, Block.zoom_eps] at h
    unfold cost
    ugrow [h, Reads.zero.ev_lt hu pos]

variable {k : K} {u : Hy ℝ}

def Standard (f : Hy (V 3 → V 3)) (F : KS2 → Blade) : Prop :=
  ∀ p : Hy (V 3), Ev (rad p = 1) →
    ∀ n : KS2, Reads n.val p → Reads (F n) ((book.factor * target) • f p)

lemma convert_mark (width : LeanWidth u k) {a : ℝ} {v g : Hy (V 3)} {y b : Blade}
    (hv : Reads y ((u*a) • v)) (hg : Reads b ((book.factor * target) • g))
    (tiny : Price (0.13 * s 600) (y + b)) :
    Ev (‖(2*M*a) • v + (2*π*breath u) • g‖ ≤ M^(1.08:ℝ)) := by
  let h : Hy (V 3) := (u*a) • v + (book.factor * target) • g
  have small : ‖h‖ ≺[thin] stepR (0.12 * s 600) :=
    (hv.add hg).high_norm_iff.mp (tiny.high (by price []))
  simp only [stepR_eq, Block.zoom_eps] at small
  have bd := width.room
  unfold cost at bd
  have t : Ev (‖(2*M/u) • h‖ ≤ M^(1.08:ℝ)) := by
    simp_rw [norm_smul, Real.norm_eq_abs]
    price [bd, small]
  filter_upwards [width.positive, t] with _ hp ht
  have e : (2*M/u) • h = (2*M*a) • v + (2*π*breath u) • g := by
    rw [show h = (u*a) • v + _ from rfl, smul_add, smul_smul, smul_smul, breath]
    congr 2 <;> field_simp
  rwa [← e]

omit [Book] in
lemma read_unit {p : Hy (V 3)} (hp : Ev (rad p = 1)) :
    ∃ n : KS2, Reads n.val p := by
  have h : Moderate ‖p‖ := by
    unfold Moderate
    ugrow [hp, rad_mag p]
  obtain ⟨n, hn⟩ : ∃ n : Blade, Reads n p := h.exists_norm_value
  refine ⟨⟨n, ?_⟩, hn⟩
  exact (hn.kdot hn).eq .one (hp.mono fun g => by rw [← rad_sq, g, one_pow])

def Cue [UIdx] (inc pace : ℝ) (vel : Point → Space) (f : V 3 → V 3) : Prop :=
  ∀ p : V 3, rad p = 1 →
    ‖inc • (vel (1, -p)).2 + (2*π*pace) • f p‖ ≤ M^(1.08:ℝ)

theorem Projection.cue [RaysAPI] [KRaysAPI] [OpticTheory]
    {a : ℝ} {A : Hy (Point → ℝ)} {d : K} {Ω : Blade} {w : WallOsc}
    (P : Projection a A d Ω w)
    {f : Hy (V 3 → V 3)} {F : KS2 → Blade}
    (h : Hush d w) (width : LeanWidth u k) (std : Standard f F)
    (near : ∀ n, Price (0.17 * s 600) (gust k Ω w n - F n))
    (odd : ∀ n, F (-n) = -F n) :
    Ev (Cue (2*M*a) (breath u) (recoil A) f) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  obtain ⟨n, hn⟩ := read_unit hp
  have hm : rad (-p) ≐ 1 := by simp_rw [rad_neg]; ugrow [hp]
  have pk : Price 0 k := width.small.price.mono (by price [])
  obtain ⟨y, g, r⟩ := P.marked h pk hm (n := -n) hn.neg width.read
  refine convert_mark width r (std p hp n hn) ?_
  rw [← sub_neg_eq_add, ← odd]
  exact g.sub_trans ((near (-n)).mono (by price []))

def Bounce [UIdx] (inc pace : ℝ) (vel : Point → Space) (weight : Point → ℝ) : Prop :=
  ∀ x y : Point, rad x.2 = 1 →
    ‖pack y - pack x + inc • vel x‖ ≤ M^ (1.22:ℝ) →
    weight y ≤ Real.exp (2*π*pace/(c 9:ℝ)) * weight x

open Wave

theorem Promise.bounce [Loom] [Prime] {weight : Hy (Point → ℝ)} (h : Promise u k weight)
    (factor : 0 < book.factor) {v : Hy (Point → Space)} {a : ℝ}
    (v_ok : Performer u k (fun x => (-(book.factor⁻¹*a)) • v x)) :
    Ev (Bounce (2*M*a) (breath u) v weight) := by
  filter_upwards [h.step v_ok] with _ step
  intro x y hx hw
  refine step x y hx ?_
  rw [smul_smul, mul_neg, neg_smul, sub_neg_eq_add]
  have eq : 2 * book.factor * M * (book.factor⁻¹ * a) = 2 * M * a := by field_simp
  rwa [eq]

end

section

open Pack ZoomCalc

/-! ## Arc geometry

We construct `Flight` from an arc of unit spinors. The inverse frame
rotation brings this spinor back to a fixed reference.
-/

variable [Zoom]

namespace Flight

/-- The central spinor, undoing rotation and the probe through displacement y. -/
def north : Sp := (2 : K) • spNorth

def back (z : KS3) : KS3 := (spFrame z)⁻¹

def tip (z : KS3) : Sp := (2 : K) • z.val

def arm (z : KS3) (y : Blade) : Sp := spBoost y (tip z)

def probe (z : KS3) (y : Blade) : Zond := (tip z, arm z y)

lemma erg_tip (z : KS3) : erg (tip z) = 1 := erg_twice z.property

lemma exact_tip (z : KS3) : ExactPrice 0 (tip z) := by
  exact ⟨price_erg.mp (by rw [erg_tip, mul_zero]; exact Price.one),
    low_erg.mp (by rw [erg_tip, mul_zero]; exact ExactPrice.one.low)⟩

lemma tip_back (z : KS3) : spin (back z) (tip z) = north := by
  rw [tip, (kOrth_spin _).free.smul, ← spin_spFrame z, back, spin_inv_spin]
  rfl

lemma arc_back {z : K → KS3} (h : Arc z) :
    Arc (fun t => back (z t)) := by
  have o : KOrth kconjQ := fun p q => by
    rw [pairZ_spIP, spIP_re, pairZ_spIP, spIP_re, dot_kconjQ]
  exact KSph.arc_iff.mpr (o.free.arc (kOrth_qFrame.free.arc (KSph.arc_iff.mp h)))

lemma phase {z : KS3} {n : KS2} (h : Pack.dir z.val = n) (y : Blade) :
    ∃ θ, probe z y = twPhase θ (needle n y) := by
  obtain ⟨-, e, d⟩ := mom_spec n
  have d' : Pack.dir (tip z) = n := by
    rw [tip, Pack.dir_smul (by norm_num), h]
  obtain ⟨θ, ha⟩ := exists_sp_phase (e.trans (erg_tip z).symm) (d.trans d'.symm)
  refine ⟨θ, ?_⟩
  rw [probe, arm, ← ha, spBoost, needle, twAim, zero_smul, zero_add]
  simp only [twPhase, phase_eq_spC, ← spSigma_spC, spC_smul]

lemma loc_phase (k θ : K) (Z : Zond) :
    twLoc 0 k (twPhase θ Z) = twPhase θ (twLoc 0 k Z) := by
  rw [twLoc, twLoc, twPhase_twMove]
  simp only [twPhase, phase_eq_spC, spC_smul]

lemma wall (z : KS3) (y : Blade) (k : K) :
    twLoc 0 k (probe z y) = twWall (tip z, k • arm z y) := by
  rw [twLoc, twMove, Function.comp_apply, twRot_zero]; rfl

lemma undo_eq (z : KS3) (y : Blade) (k : K) :
    undo (back z) (twLoc 0 k (probe z y)) =
      twWall (north, spin (back z) (k • arm z y)) := by
  rw [undo, wall, twCenter_twWall, twSpin, tip_back]

lemma arm_length (z : KS3) (y : Blade) : krad (arm z y) = krad y := by
  apply (sq_eq_sq₀ (krad_nonneg _) (krad_nonneg _)).mp
  rw [krad_sq, krad_sq, arm, spBoost, smul_dotProduct, dotProduct_smul,
    spSigma_dot, erg_tip]
  simp only [smul_eq_mul]
  ring

variable {R U : ℝ} {k : K} {z : K → KS3} {y : K → Blade}

lemma wallMap {p : ℝ} {Z : K → Zond} (h : Ribbon p Z) :
    Ribbon p (fun t => twWall (Z t)) :=
  ⟨kOrth_twWall.free.arc h.arc, fun t ht => kOrth_twWall.free.price (h.price t ht)⟩

lemma tips (hz : Arc z) :
    Ribbon 0 (fun t => tip (z t)) :=
  ⟨(Arc.const _).smul (KSph.arc_iff.mp hz), fun _ _ => (exact_tip _).price⟩

lemma arms (hz : Arc z) (hy : Ribbon (-R) y) :
    Ribbon (-R) (fun t => arm (z t) (y t)) :=
  ⟨free_spBoost.arc hy.arc (tips hz).arc, fun t ht => by
    rw [← price_krad_iff, arm_length]; exact (hy.price t ht).krad⟩

lemma probeCord (hr : 0 ≤ R) (hu : R ≤ U) (hk : Price U k)
    (hz : Arc z) (hy : Ribbon (-R) y)
    {n : K → KS2} (hn : ∀ t ∈ delta, Pack.dir (z t).val = n t) :
    Cord R k (fun t => needle (n t) (y t)) (fun t => probe (z t) (y t)) where
  ribbon := ((tips hz).mono (neg_nonpos.mpr hr)).pair (arms hz hy)
  low _ _ := (exact_tip _).low
  wall := by
    simp_rw [wall]
    exact wallMap ((tips hz).pair (((Ribbon.const hk).smul (arms hz hy)).mono (by linarith)))
  phase t ht := by
    obtain ⟨θ, e⟩ := phase (hn t ht) (y t)
    exact ⟨θ, e, by rw [e, loc_phase]⟩

lemma deviation (hk : Price U k) (hz : Arc z) (hy : Ribbon (-R) y) :
    Ribbon (U-R) (fun t => undo (back (z t)) (twLoc 0 k (probe (z t) (y t))) -
      twWall (north, 0)) := by
  simp_rw [undo_eq, ← kOrth_twWall.free.sub, Prod.mk_sub_mk, sub_self, sub_zero]
  have a := (Ribbon.const hk).smul (arms hz hy)
  refine wallMap ((Ribbon.const Price.zero).pair ⟨arc_spin (arc_back hz) a.arc, ?_⟩)
  intro t ht
  exact (kOrth_spin _).free.price (a.price t ht)

theorem airway [ArcTheory] [KGeom] : Airway := by
  intro R U k x hr hu hk h
  obtain ⟨z, hz, hn, _⟩ := lift_arc_dir h.dir
  exact ⟨{
    test := h
    Z := _
    A := _
    cord := probeCord hr hu hk.price hz h.sit hn
    axial := probeCord hr hu hk.price hz (Ribbon.const Price.zero) hn
    agree := fun t _ => Eq.refl (tip (z t))
    rotor := fun t => back (z t)
    spins := ⟨KSph.arc_iff.mp (arc_back hz), fun _ _ => KSph.price_zero _⟩
    base := twWall (north, 0)
    cost := kOrth_twWall.free.price ((exact_tip ⟨spNorth, dot_spNorth⟩).price.pair Price.zero)
    fixed := fun t _ => by
      rw [undo_eq, arm, free_spBoost.zero_left, smul_zero, (kOrth_spin _).free.zero]
    error := deviation hk.price hz h.sit
    clear := by
      intro r hr far
      rw [twLoc, twUnmove_twMove]
      refine ⟨(exact_tip _).low.mono (sub_nonneg.mpr hr), ?_⟩
      have ny : ¬Price (-r) (arm (z 0) (x 0).1) := by
        rwa [← price_krad_iff, arm_length, price_krad_iff]
      exact hk.low.smul (fun h => ny h.price)
  }⟩

end Flight

end

/-! ## Fitted data -/

open Ultra ZoomCalc Set
open Ray Wave Wave.WStable Pack
open scoped FastInstances FastInstances.Normed
open scoped Real

/-! ## The bridge for a lifted wave -/

def multiplier [OptNorm] : ℝ := (4 * qOpt)⁻¹

lemma annulus {r : ℝ} (h : r ∈ Icc (1/2) 2) : r ∈ Icc 0.01 100 :=
  ⟨le_trans (by norm_num) h.1, le_trans h.2 (by norm_num)⟩

variable [Request] [Design] [Block]

lemma loss_allowance [UIdx] : M ^ (-0.004 : ℝ) ≤ loss :=
  Real.rpow_le_rpow_of_exponent_ge M_pos
    ((M_lt_h.trans h_lt_d).trans d_lt_one).le (by norm_num)

variable [SecMetric] [OptNorm]

section
variable [LoopTheory] [Delay.API] [FlowTheory] [TaylorTheory] [OpticTransferTheory]

def project {d : K} {Ω : Blade} {w : WallOsc} {p : Hy Prism}
    (s : SoftZ w) (i : winvert w = w) (hp : Ev p.Ready)
    (hd : Reads d p.d0) (ho : Reads Ω p.ω) (hw : RapLift w p.wave) :
    Projection multiplier (p.action 0) d Ω w := by
  have m : Ev p.Models := hp.mono fun h => p.models h.state
  have g : Ev p.Loop := filter_all _ => (¡LoopTheory.loop) p ¡hp
  refine {
    D := p.d0
    W := p.ω
    rd := hd
    rw := ho
    soft := s
    inversion := i
    laws := m.mono fun h => ⟨p.diff_action h 0, fun hn => p.action_hom h hn 0⟩
    speed := ?_
    lip := ?_
    transfer := ?_ }
  · intro x hx
    exact Bound.of_le (.of_forall (norm_nonneg _)) (filter_all _ =>
      ((¡g).speed.norm 0 (annulus ¡hx)).trans loss_allowance)
  · intro x y hx hy
    apply Bound.of_le (.of_forall (norm_nonneg _))
    filter_upwards [g,hx,hy] with _ l xh yh
    have b := l.speed.lip 0 0 (annulus yh) (annulus xh)
    rw [sub_self, abs_zero, zero_add] at b
    rw [← dist_eq_norm]
    exact b.trans (mul_le_mul_of_nonneg_right loss_allowance dist_nonneg)
  · intro x y Z hr hz
    have o := (hw.optic hw s s hz).re
    rw [two_mul, KC.add_re, ← two_mul] at o
    have r := o.div (.ofNat 2) (by norm_num)
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:K) ≠ 0)] at r
    refine r.congr ?_
    filter_upwards [m,hr] with _ hm hy
    rw [feed, p.action_eq hm hy, multiplier, show moment x = Ray.spin x from rfl]
    have := OptNorm.pos
    field_simp
    ring

end

/-! ## The medal -/

section

omit [Block] in
lemma ready_inc [Moment] {p : Prism} (hp : p.Ready) :
    p.a^2 = 2 * M * multiplier := by
  have := M_pos
  have := OptNorm.pos
  rw [hp.a, glow, Real.sq_sqrt (by positivity), multiplier]
  field_simp
  ring

omit [Request] [Design] [Block] [SecMetric] [OptNorm] in
lemma band_mag {v : Hy (V 3)} (h : Ev (InBand v)) : rad v ≐ 1 := by
  have a : Ev (0.01 ≤ rad v) := h.mono fun b => b.1
  have b : Ev (rad v ≤ 10) := h.mono fun b => b.2
  ugrow [a,b]

variable [Book] [Loom] [Prime] [GaugeUp] [Rudder] [Puffer]

def slowVel (p : Prism) (x : Point) : Space :=
  (-(book.factor⁻¹ * multiplier)) • p.velocity 0 x

structure Program (k : K) (p : Hy Prism) : Prop where
  vel : Performer GaugeUp.u k (slowVel p)
  marked : Ev (Cue (2 * M * multiplier) pulse (p.velocity 0) Rudder.now.vec)

theorem join [DashTheory] {k : K}
    (width : LeanWidth GaugeUp.u k)
    (cover : ∀ s : Hy ℝ, Ev (|s| ≤ 10/m) →
      ∃ p : Hy Prism, Ev (p.Fits Puffer.g s) ∧ Program k p) :
    RayStep := by
  obtain ⟨_, _, pc⟩ := cover 0 (.of_forall (by intro; rw [abs_zero]; exact (div_pos (by norm_num) m_pos).le))
  obtain ⟨w, h⟩ := perform width ⟨_, pc.vel⟩
  have step : Ev (∀ s : ℝ, |s| ≤ 10/m →
      ∃ p : Prism, p.Fits Puffer.g s ∧
        Bounce (p.a^2) pulse (p.velocity 0) w ∧ Cue (p.a^2) pulse (p.velocity 0) Rudder.now.vec) := by
    refine ev_forall.mpr fun s => ev_imp.mpr fun hs => ?_
    obtain ⟨p, hp, g⟩ := cover s hs
    filter_upwards [hp, h.bounce factor_pos g.vel, g.marked] with _ hf b c
    exact ⟨p, hf, by rw [ready_inc hf.toReady]; exact ⟨b,c⟩⟩
  have lip : Ev (∀ x y : Point, InBand x.2 → InBand y.2 →
      |w x - w y| ≤ cost * ‖pack x - pack y‖) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
      ev_imp.mpr fun hy => h.lip (band_mag hy) (band_mag hx)
  exact ⟨filter_all _ => ⟨w, ¡h.lower, ¡h.upper, ¡h.degree, ¡lip, ¡step⟩⟩

end

/-! ## Marked readings from a View -/

variable [Loom]
  [LoopTheory] [Delay.API] [FlowTheory] [TaylorTheory] [OpticTransferTheory]

def viewed {f : Fabric} (g : f.Good) {p : Hy Prism} {θ : Phase} (v : f.View θ p) :
    Projection multiplier (p.action 0) f.σ.d0 f.σ.Ω (f.x θ) := by
  apply project _ (g.even θ) v.ready v.d0 v.omega v.wave
  obtain ⟨_, _, h⟩ := g.free
  exact ⟨_, h.wave_band θ⟩

variable [Delay.RaysAPI] [Delay.KRaysAPI] [OpticTheory] [Screen.Tidy]

public theorem makeStar [KeelTheory] : StarTheory where
  read {v _ _} hv θ {prism} hp hd ho hw {n q} hq hn := by
    let P := viewed (KeelTheory.good hv) (p := prism) (θ := θ) ⟨hp,hd,ho,hw⟩
    have mag : rad q ≐ 1 := by ugrow [hq]
    refine ⟨(P.read_gleam mag hn).congr (.of_forall (by intro; rw [div_eq_mul_inv, mul_comm]; rfl)), ?_⟩
    intro u hu
    simp_rw [div_eq_mul_inv]
    exact P.read_gust mag hn hu

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Macro.makeStar

/-! ## On the cleared solution -/

variable [SiteTheory] [InstallTheory] [ArcTheory] [KmanTheory] [TubeTheory]
  [Book] [Prime] [GaugeUp] [Rudder] [Puffer] [Signal] [Loft] [Vapor] [Stencil] [Cleared]
  [DashTheory] [SceneRead] [LeesTheory] [MicroFine] [Throttle] [LaunchLift]

theorem endpoint {plate : Tray} {p : ℝ} (hv : Cleared.x.boat.Port plate false p)
    (cut : ∀ n, sensor Cleared.x.boat.actual.ν Cleared.x.boat.reg n = 0)
    (std : Standard Rudder.now.vec (breeze Cleared.x.boat)) : RayStep := by
  let v := Cleared.x.boat
  have width : LeanWidth GaugeUp.u (v.grid.u 0) := by
    obtain ⟨_, _, h⟩ := LeesTheory.data 0
    exact .of_pitch factor_pos h.primary.exactPrice h.primary.pos Throttle.read
  apply join width
  intro r hr
  have bd : Moderate r := by
    apply (Reads.mon (-(s 800 : ℝ))).moderate.of_bound
    simp only [stepR_eq, Block.zoom_eps]
    price [hr]
  obtain ⟨t, ht⟩ := bd.exists_value
  obtain ⟨prism, view, hp⟩ := LaunchLift.shots.center ht hr
  let θ := t • Cleared.fabric.speed.ν
  let P : Projection multiplier (prism.action 0) v.speed.d0 v.speed.Ω (v.wave θ) :=
    viewed LaunchLift.runs.toGood view
  have quiet : Hush v.speed.d0 (v.wave θ) := by
    intro n
    have a := SceneRead.pulse hv θ n
    rw [cut, zero_sub] at a
    simpa only [neg_neg] using! a.neg
  refine ⟨prism, hp, ?_, P.cue quiet width std (MicroFine.avg θ) MicroFine.odd⟩
  obtain ⟨g, φ, h⟩ := LeesTheory.data θ
  have i : Instrument (v.grid.u 0) v.speed.d0 v.speed.Ω (v.wave θ) (g 0) φ := by
    exact ⟨⟨h.primary, h.small 0, h.flip, h.ideal, h.close⟩, h.d0, h.omega,
      harmony h.start h.primary h.ordinary h.across h.small h.lifts h.sum⟩
  exact P.performer quiet width φ (i.coverage Flight.airway)

public theorem makeRayStep [SecNorm] [Screen.Portal] [Through] [Turn] [Wish]
    [ClearedSuccess] [NeedleRead] : RayStep :=
  endpoint (ClearedSuccess.profile.admit _ le_rfl (by rw [Room.hi]; price [])).toPort
    (congrFun ClearedSuccess.profile.sensor)
    NeedleRead.eq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Macro.makeRayStep

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro
