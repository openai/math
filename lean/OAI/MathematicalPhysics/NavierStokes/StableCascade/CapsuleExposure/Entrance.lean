module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Meter
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Mint
import OAI.Analysis.NormEstimates.Triangle
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketDipoleEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic

/-!
# Through the Entrance

Complete the prices for reader calibration, with ordinary accuracy,
on arrival. Now that we know Mint's packets can be read, we can also
use them to *drive* the Main Entrance (as well as sending packets to
drive the Minus Entrance, which needs less precise input qualification).

The key step for the calibrated readers is `Opera.coupons`,
where `Meter` meets `Mint` via geometric proximity of order-2 views.
Once we have the arrival coupon, raw calibration can be done on **any**
representatives — in particular we don't have to preserve the literal
packet shapes across the trip.

There's separate, finer calibration in three lemmas prefixed
`picture_`: through the Minus entrance or exit alone (no trip
comparison), get calibration pictures to ordinary infinitesimal accuracy.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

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

open Booth LocalizedVorticity.Bridge Cost
open Hangar (order)

section
variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

local notation "T" => current i

abbrev noise (i : ℕ) := Mag.cost (tripWidth i)

/-- Ordinary calibration budget. -/
abbrev Accurate (i : ℕ) := noise i ≤ 0.00001

open Filter Topology

lemma noise_tends [Funding] : Tendsto noise ultra (𝓝 0) :=
  Mag.cost_tendsto.comp (scalePower_tendsto (by separate))

lemma accurate_ev [Funding] : Ev i, Accurate i :=
  noise_tends.eventually (ge_mem_nhds (by norm_num))

abbrev drift := scalePower (-(costP / 2))

structure Master (i : ℕ) (z : R3) (g : LocalizedVorticity.VF) : Prop
    extends Cape.Sharp (current i) order (unitVec 0) z g where
  packet : LocalizedVorticity.IsPacket (foyer i) g
  offset : ‖z‖ ≤ Mag.offset

/-- Arrival coupon. The only loss here from the trip
is measured at sup. -/
def Coupon (i : ℕ) (δ : ℝ) (b : Bool) (y : LocalizedVorticity.VF) : Prop :=
  ∃ z g, Master i z g ∧
    ∃ c : ℂ, ‖c‖ ≤ 2 ∧ ‖c - ResponseSwitch.sign b‖ ≤ 0.00001 ∧ LocalizedVorticity.SupLe (y - c • g) δ

structure Calibrated (i : ℕ) {I} (w : Survey I) : Prop extends Detector i w where
  unit {z g} : Master i z g → ∀ j, ‖w j g - 1‖ ≤ 0.00012

variable {a : Phase} {I : Type}

lemma main_calibrated (f : Floor i) (c : Accurate i) {w : Survey I}
    (h : Arch.Measurement T w) : Calibrated i w where
  toDetector := detects f h
  unit {z g} m j := by
    have d := m.dip.trans c
    have dn : ‖dipole g‖ ≤ 2 := norm_chain d (norm_unitVec _).le (by norm_num)
    have l := m.dipRead.trans c
    rw [response_unit] at l
    have n := (h.near m.packet m.bound j).trans (show _ ≤ 0.00001 by bursar f [dn])
    exact err_chain n l (by norm_num)

lemma Scan.calibrated {e q} (s : Scan i a e q) (f : Floor i) (c : Accurate i) :
    Calibrated i (pingScan i a e q) := by
  cases a
  case early =>
    exact main_calibrated f c (f.license.arch.survey (archway s.suit) s.clear.proxy)
  case late =>
    refine ⟨s.detect f, ?_⟩
    intro z g m j
    have n := f.license.door.near (doormat s.suit) s.clear.proxy m.packet j
    have jet : bcNorm 2 g ≤ tripWidth i ^ (0.014 : ℝ) :=
      (m.jets.order (by decide)).sup_le ⟨0, trivial⟩
    have l := n.trans (show _ ≤ 0.00001 by bursar f [jet])
    exact err_chain (err_link l (m.read.trans c)) (Mag.offset_ok m.offset) (by norm_num)

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] in
lemma Detector.diff {w : Survey I} (h : Detector i w) {y z A}
    (p : LocalizedVorticity.IsPacket (foyer i) y) (q : LocalizedVorticity.IsPacket (foyer i) z)
      (s : LocalizedVorticity.SupLe (y - z) A) (j) :
    ‖w j y - w j z‖ ≤ fleck i * A := by
  rw [← sub_add_cancel y z, h.add j (p.sub q) q, add_sub_cancel_right]
  exact h.fee (p.sub q) s _

lemma Calibrated.read {w : Survey I} (h : Calibrated i w) (f : Floor i)
    {b y} (p : LocalizedVorticity.IsPacket (foyer i) y) (c : Coupon i (drift i) b y) (j) :
    ‖w j y - ResponseSwitch.sign b‖ ≤ 0.0003 := by
  obtain ⟨z, g, m, d, n, l, s⟩ := c
  have k := h.diff p (m.packet.smul d) s j
  rw [h.smul j _ m.packet] at k
  have e : ‖d * w j g - d‖ ≤ 2 * 0.00012 := by
    rw [← mul_sub_one, norm_mul]
    exact mul_le_mul n (h.unit m _) (norm_nonneg _) (by norm_num)
  exact err_chain (err_link (k.trans (show _ ≤ 0.00001 by bursar f)) e) l (by norm_num)

omit [Grimoire] in
lemma Coupon.full {b y} (c : Coupon i (drift i / 2) b y) : Coupon i (drift i) b y :=
  let ⟨_, _, m, _, n, l, s⟩ := c
  ⟨_, _, m, _, n, l, s.mono (half_le_self (scalePower_pos _ _).le)⟩

variable {k : Crew}

lemma MeterPoint.line_dist {x} (h : MeterPoint i a x) (f : Floor i)
    (s : Bool) (j : Idx k i) {v : ℂ} {A} (hv : ‖v‖ ≤ A) :
    ‖boost i s x j * v - v‖ ≤ (T).active a ^ (-0.012 : ℝ) * A := by
  rw [← sub_one_mul, norm_mul]
  exact mul_le_mul (h.near s f j) hv (norm_nonneg _) ((norm_nonneg _).trans (h.near s f j))

lemma MeterPoint.cash {x} (h : MeterPoint i a x) (f : Floor i) (c : Accurate i)
    (s : Bool) (j : Idx k i) {y b} (t : Coupon i (drift i) b (vf y)) :
    ‖laneRead i s x j y - ResponseSwitch.sign b‖ ≤ 0.002 := by
  have r := (h.scan.calibrated f c).read f (berth f y) t (inbox i a k j)
  have u := two_of_close r (by norm_num) (by cases b <;> simp [ResponseSwitch.sign])
  have le : (T).active a ^ (-0.012 : ℝ) * 2 ≤ 0.001 := by cases a <;> bursar f
  exact re_close (err_chain ((h.line_dist f s j u).trans le) r (by norm_num))

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] in
lemma sup_diff {d e} (x : capsule d i) (y : capsule e i) (m) :
    LocalizedVorticity.SupLe (vf x - vf y) ‖x.toSm.atOrder m - y.toSm.atOrder m‖ := by
  intro z
  rw [Pi.sub_apply, vf, vf, ← map_sub, norm_ofRealVec]
  exact (x.toSm.atOrder m - y.toSm.atOrder m).norm_apply_le z

namespace Opera
attribute [local instance] gates
variable [Funding]

lemma coupons {d} {s : Signs k} {y : (Batch d k).X} {Y}
    (h : Seat a k s y) (hy : Represents Y y) :
    Ev i, ∀ j, Coupon i (drift i / 2) (rawBit i k (reprSeq s i) j) (vf (Y i j)) := by
  obtain ⟨x, ok, g, u⟩ := h.origin
  obtain ⟨X, hx, t⟩ := painting ok g a k s
  have lt : CascadeTransport.accuracy * P < Real.exp (-costP) := by
    trop
  have v : 2 ≤ 1000000 := by decide
  have n := (((Pkt.tracks_viewAll v).rep hy).sub
    ((Pkt.tracks_viewAll v).rep hx)).eventually_lt (u.trans_lt lt)
  filter_upwards [t, n, Funding.floor] with i painted dlt f j
  obtain ⟨z, m, r, w, p, q, e⟩ := painted j
  refine ⟨_, _, ⟨q, p.mono (by bursar f), tilt_bound _ _⟩, _, m, r.trans (by bursar f), ?_⟩
  rw [← e]
  apply (sup_diff (Y i j) (X i j) 2).mono
  apply le_trans _ (dlt.le.trans (by bursar f))
  exact norm_le_pi_norm (fun j => (Y i j).toSm.atOrder 2 - (X i j).toSm.atOrder 2) j

private lemma calibrated_meter {x y} {s : Signs k} (h : Admitted a x)
    (c : Seat a k s y) (b) :
    ∃ Y, Represents Y ((meter b a k).out (insert x y)) ∧
      Ev i, ∀ j, ‖Y i j - ResponseSwitch.sign (rawBit i k (reprSeq s i) j)‖ ≤ 0.002 := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨Y, hy⟩ := exists_represents y
  have m : loose a k (insert x y) := h
  refine ⟨_, meter_represents b m (hx.fst.prod (hx.snd.fst.prod (hx.snd.snd.prod hy))), ?_⟩
  filter_upwards [coupons c hy, meterPoint_ev h hx, Funding.floor, accurate_ev] with i r u f k j
  exact u.cash f k b j (r j).full

private lemma survey_credit {x y} {s : Signs k} (h : Admitted a x) (c : Seat a k s y) (b) :
    TrueColor k s ((meter b a k).out (insert x y)) := by
  obtain ⟨Y, hy, n⟩ := calibrated_meter h c b
  have m : cmag ((meter b a k).out (insert x y) - tint k s) ≤ 0.002 :=
    (hy.sub (represents_tint (represents_reprSeq s))).cmag.le (Represents.ofScientific ..)
      (n.mono fun i r => (pi_norm_le_iff_of_nonneg (by norm_num)).mpr r)
  refine ⟨um_stay (norm_tint k s) ?_, _, ?_, m.trans (by norm_num)⟩
  · exact (norm_mono_cmag (r := 1) (m.trans (by norm_num))).trans norm_one.le
  · rw [sub_self, norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le

omit [Scale] p [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
lemma white_bit (h : ¬k.Bit) (s) (j) : rawBit i k s j = true := by
  cases k <;> first | rfl | exact (h trivial).elim

omit p [Width] [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
lemma unit_of_near {x : 𝓡} (h : |x - 1| ≤ 0.002) : ‖x‖ = 1 := by
  obtain ⟨l, r⟩ := abs_le.mp h
  have a : 2⁻¹ ≤ x := le_trans (by norm_num) (le_sub_iff_add_le.mp l)
  have n := (by norm_num : (0 : 𝓡) ≤ 2⁻¹)
  apply le_antisymm
  · exact (norm_mono (b := 2) (n.trans a)
      ((sub_le_iff_le_add.mp r).trans (by norm_num))).trans (norm_ofNat_col _).le
  · simpa only [norm_inv, norm_ofNat_col, inv_one] using norm_mono n a

private lemma read_credit {x y} (h : Admitted a x) (c : Seat a k (blank _) y)
    (n : ¬k.Bit) (b) (j) :
    |cget ((meter b a k).out (insert x y)) j - 1| ≤ 0.002 := by
  obtain ⟨Y, hy, r⟩ := calibrated_meter h c b
  apply ((hy.cget (represents_reprSeq j)).sub Represents.one).abs.le (Represents.ofScientific ..)
  filter_upwards [r] with i t
  have := t (reprSeq j i)
  rw [white_bit n] at this; exact this

lemma credit : Credit where
  sign := sign_cap
  mint h g := seat h g ..
  plant m c := ⟨m, fruitful_iff.mpr c⟩
  survey {_ _ _ x} ok _ _ c :=
    survey_credit (x := (x.1, x.2.1, x.2.1)) ⟨ok.2.1, ok.2.2.1, ok.2.2.1⟩ c false
  read {_ _ x} ok s c j :=
    let r := read_credit (x := (x.1, x.2.1, x.2.2.1)) ⟨ok.1, ok.2.1, ok.2.2.1⟩ c s.2.2 true j
    ⟨r, unit_of_near r⟩

end Opera
end

/-! ## Calibration pictures to ordinary infinitesimal accuracy -/

open Filter Topology

lemma dipole_vf {m : ℕ} {r : ℝ} (x : Pkt m r) :
    dipole (vf x) = ofRealVec ℂ (dipole x) := by
  simp only [dipole, vf, cross_ofRealVec, ofRealVec_real, map_smul]
  rw [show (2 : ℂ)⁻¹ = ((2 : ℝ)⁻¹ : ℝ) by simp, Complex.coe_smul]
  exact congrArg (_ • ·) ((ofRealVecLI ℂ).integral_comp_comm _)

lemma vf_bc {m : ℕ} {r : ℝ} (x : Pkt m r) (n) :
    bcNorm n (vf x) ≤ bcNorm n (⇑x) :=
  (vf_jets (x.atOrder n)).sup_le ⟨0, trivial⟩

lemma fix_lane [Scale] {I E : RepresentativeSequence Type} [∀ i, Fintype (I i)]
    [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {x : ColArray I E} {X j} (h : Represents X (cget x (Ultra.mk j))) :
    ∃ Y, Represents Y x ∧ ∀ i, Y i (j i) = X i := by
  let inst (i) : Nonempty (I i) := ⟨j i⟩
  obtain ⟨Y, r⟩ := exists_represents x
  refine ⟨fun i k => X i - Y i (j i) + Y i k, ColArray.represents_iff.mpr
    (fun k => ?_), fun _ => sub_add_cancel ..⟩
  simpa only [sub_self, zero_add] using!
    (h.sub (r.cget (Ultra.represents_mk j))).add (r.cget (Ultra.represents_mk k))

variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

private abbrev haze := scalePower (-0.001 * p.S 146)

private lemma Floor.dipole_diff (f : Floor i) {x y : CapsuleExposure.capsule .send i}
    (h : ‖x - y‖ ≤ drift i) :
    ‖dipole (vf x) - dipole (vf y)‖ ≤ haze i := by
  have d : LocalizedVorticity.SupLe (vf x - vf y) (drift i) := by
    rw [← vf_sub]; exact (vf_sup _).mono ((norm0_le (x - y)).trans h)
  exact ((berth f x).norm_dipole_diff (berth f y) (by bursar f) d).trans (by bursar f)

private lemma MeterPoint.read_error {x} (h : MeterPoint i .late x) (f : Floor i)
    (b : Bool) {k} (j : Idx k i) {y : capsule .accept i}
    (u : bcNorm 2 (⇑y) ≤ tripWidth i ^ (0.05 : ℝ)) :
    ‖(laneRead i b x j y : ℂ) - LocalizedVorticity.readChi (vf y)‖ ≤ haze i := by
  let j' := inbox i .late k j
  have n := f.license.door.near (doormat h.scan.suit) h.scan.clear.proxy (berth f y) j'
  have near := n.trans (show _ ≤ haze i / 2 by bursar f [(vf_bc y 2).trans u])
  have a : LocalizedVorticity.SupLe (vf y) (tripWidth i ^ (0.05 : ℝ)) :=
    (vf_sup y).mono (((y.toSm.norm_atOrder_mono (by decide : 0 ≤ 2))).trans u)
  have fee := (h.scan.detect f).fee (berth f y) a j'
  let v := pingScan i .late (env i .late x.1) (tape i x.2.1) j' (vf y)
  have e : (v.re : ℂ) = v := Complex.ext rfl (real_scan f h.scan.suit h.scan.clear y j').symm
  have d := h.line_dist f b j (v := v) fee
  have l : ‖(laneRead i b x j y : ℂ) - v‖ ≤ haze i / 2 := by
    rw [← e, ← Complex.ofReal_sub, Complex.norm_real]
    exact re_close (d.trans (by bursar f))
  exact err_chain l near (add_halves _).le

abbrev imageTarget (i : ℕ) (j : Idx .mic i) : LocalizedVorticity.VF :=
  LocalizedVorticity.shift (tilt (current i) (corn i .late .mic j)) (shape (unitVec 0))

private lemma Painted.sketch {s Y} (m : Painted i .late .mic s Y)
    (f : Floor i) (j) {x} (h : ‖x - Y j‖ ≤ drift i) :
    LocalizedVorticity.SupLe (vf x - imageTarget i j) (haze i + noise i) := by
  obtain ⟨z, _, n, g, _, d, e⟩ := m j
  have u : ‖z - 1‖ ≤ (Root.system i).Em ^ (-0.012 : ℝ) := by
    simpa [rawBit, ResponseSwitch.sign] using n
  have a : LocalizedVorticity.SupLe (vf x - vf (Y j)) (drift i) := by
    rw [← vf_sub]
    exact (vf_sup _).mono ((norm0_le (x - Y j)).trans h)
  have b : LocalizedVorticity.SupLe (vf (Y j) - g) (‖z - 1‖ * 20) := by
    rw [e, show z • g - g = (z - 1) • g by rw [sub_smul, one_smul]]
    exact d.bound.smul _
  rw [← sub_add_sub_cancel _ g, ← sub_add_sub_cancel (vf x) (vf (Y j))]
  exact ((a.add b).mono (by bursar f [u])).add d.model

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] in
private lemma dust_limit {x : CascadeTransport.Parcel .send} {X Y}
    (hx : Represents X x) (hy : Represents Y x) :
    Ev i, ‖X i - Y i‖ ≤ drift i := by
  filter_upwards [(hx.sub hy).eventually_lt (r := -(costP / 2))
    (by rw [sub_self, norm_zero]; positivity)]
    with i h
  exact h.le

namespace Opera
variable [Funding]
attribute [local instance] gates

private lemma haze_tends : Tendsto haze ultra (𝓝 0) := by
  unfold haze
  rw [neg_mul, scalePower_neg]
  exact tendsto_inv_atTop_zero.comp (scalePower_tendsto (by separate))

lemma picture_mic {x s} (h : mintOk x) (g : Gloss x)
    (j : ∀ i, Idx .mic i) {Y}
    (hy : Represents Y (cget ((mint .late .mic s).out x) (Ultra.mk j))) {ε}
    (hε : 0 < ε) : Ev i, LocalizedVorticity.SupLe (vf (Y i) - imageTarget i (j i)) ε := by
  obtain ⟨X, hx, m⟩ := painting h g .late .mic s
  filter_upwards [m, dust_limit hy (hx.cget (Ultra.represents_mk j)), Funding.floor,
    (haze_tends.add noise_tends).eventually (ge_mem_nhds (by simpa))] with i r d f n
  exact (r.sketch f _ d).mono n

lemma picture_sign {x} (h : exposeOk x) (hv : x.1.2 = 0) (g : Velvet x.1.1)
    (j : ∀ i, Idx .sign i) {Y}
    (hy : Represents Y (cget (expose.out x).2 (Ultra.mk j))) {r : ℝ}
    (hr : Represents (fun _ => r) (cget x.2 (Ultra.mk j))) {ε}
    (hε : 0 < ε) : Ev i, ‖dipole (Y i) - r • unitVec (j i).1‖ ≤ ε := by
  obtain ⟨η, o, e⟩ := fix_lane hr
  obtain ⟨X, hx, m⟩ := sign_spec h hv g o
  filter_upwards [m, dust_limit hy (hx.cget (Ultra.represents_mk j)), Funding.floor,
    (haze_tends.add (noise_tends.const_mul ‖r‖)).eventually
      (ge_mem_nhds (by simpa))] with i k d f n
  obtain ⟨t, u, l⟩ := k (j i)
  rw [← norm_ofRealVec (𝕜 := ℂ), map_sub, ← dipole_vf, map_smul, ofRealVec_unitVec]
  refine err_chain (f.dipole_diff d)
    (b := ‖r‖ * noise i) ?_ n
  rw [l, e, dipole_smul, Complex.coe_smul, ← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left u.dip (norm_nonneg _)

lemma picture_read (b : Bool) {k x} (h : Admitted .late x) {y}
    {j : Ultra (Idx k)} {X Y} (hx : Represents X (cget y j))
    (hy : Represents Y (cget ((meter b .late k).out (insert x y)) j))
    (n : Ev i, bcNorm 2 (X i : Pkt _ _) ≤ tripWidth i ^ (0.05 : ℝ))
    {ε} (hε : 0 < ε) : Ev i, ‖(Y i : ℂ) - LocalizedVorticity.readChi (vf (X i))‖ ≤ ε := by
  obtain ⟨A, r⟩ := exists_represents x
  obtain ⟨J, t⟩ := exists_represents j
  have z := hy.sub (represents_laneRead b h y r t hx)
  filter_upwards [vanishing VS.r z (by simp) (half_pos hε), meterPoint_ev h r, Funding.floor, n,
    haze_tends.eventually (ge_mem_nhds (half_pos hε))] with i d p f u v
  refine err_chain (a := ε / 2) ?_ ((p.read_error f b (J i) u).trans v) (add_halves _).le
  rw [← Complex.ofReal_sub, Complex.norm_real]; exact d

end Opera

/-! ## Entrance emissions at calibrated arrivals -/

open Slate

local notation "T" => current i
local notation "D" => desk i

variable {a : Phase} {e : LocalizedVorticity.Env} {β : ℂ}

abbrev parcel (i) := 2 * scalePower freight i

/-- Basic arrival credential on all lanes. -/
structure Porter (i) (y : LocalizedVorticity.VF) : Prop where
  packet : LocalizedVorticity.IsPacket (foyer i) y
  jets : LocalizedVorticity.Jets order (parcel i) y

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] in
lemma Porter.sup {y} (h : Porter i y) : LocalizedVorticity.SupLe y (parcel i) :=
  fun x => (h.jets x trivial).norm_le

lemma Porter.V {y} (h : Porter i y) (f : Floor i) : LocalizedVorticity.Jets order (T).x.V y :=
  h.jets.weaken (by bursar f)

/-- Through the Main arch, busy reports are near 1.
This extra entrance credential uses arrival coupons on that lane. -/
structure Inbound (i) (a) (g : busyIn (Width.table i) a) : Prop where
  porter j : Porter i (g j)
  credit : a = .early → Accurate i ∧ ∀ j, Coupon i (drift i) true (g j)

abbrev entryVol (i : ℕ) : Phase → ℝ
  | .late => (Root.system i).Ei
  | .early => (Root.system i).Eo

lemma Floor.entryVol (f : Floor i) (a) : Volume i a (CapsuleExposure.entryVol i a) := by
  cases a; exact f.inlet; exact f.volume .early

namespace Inbound

lemma stocked {g} (h : Inbound i .late g) (f : Floor i) :
    (T).slip.Stocked ((T).caps .late) g :=
  fun j => ⟨(h.porter j).packet, (h.porter j).sup.mono (by bursar f)⟩

section
variable {g} (h : Inbound i .early g) (f : Floor i) (s : Suit (current i) .early e)
include h f s

lemma near : ‖busylevel T D e g - 1‖ ≤ 0.49 := by
  obtain ⟨c, k⟩ := h.credit rfl
  have n := (main_calibrated f c (f.license.arch.busy (archway s))).read f
    (h.porter ()).packet (k ()) ()
  simp only [ResponseSwitch.sign, ↓reduceIte, Complex.ofReal_one] at n
  exact n.trans (by norm_num)

lemma busy : ‖busylevel T D e g‖ ≤ 3 :=
  (two_of_close (h.near f s) (by norm_num) (by simp)).trans (by norm_num)

lemma event :
    Arch.Event T (D).arch.score (entryClip i .early e) (busylevel T D e g)
      (D).arch.gain (greet T D .early e β g) :=
  f.license.arch.event (archway s) (h.busy f s)

end

variable {g} (h : Inbound i a g) (f : Floor i)
include h f

lemma radiant (s : Suit T a e) (d : ‖β‖ ≤ 1) :
    LocalizedVorticity.Radiant ((T).caps a) (entryVol i a)
      (score D a) (entryClip i a e) (greet T D a e β g) := by
  cases a
  · exact (f.license.door.emission (doormat s) (h.stocked f) d).1
  · exact (h.event f s).toRadiant

end Inbound

lemma WeatherTest.entrySignal (f : Floor i) {m e β} {g : ℂ → busyIn (Width.table i) a}
    (o : WeatherTest i a m e)
    (t : Test m β) (u : ∀ j, TestVF m (fun z => g z j))
    (d : ∀ z ∈ disk, ‖β z‖ ≤ 1) (h : ∀ z ∈ disk, Inbound i a (g z)) {I} :
    TestTape m I (fun z => greet T D a (e z) (β z) (g z)) := by
  apply TestTape.mono _ (subset_univ _)
  cases a
  · exact f.license.door.test_emission (o.clip .entry) u t
      (fun z hz => doormat (o.suit z hz)) (fun z hz => (h z hz).stocked f) d
  · let r := f.license.arch
    have mild := fun z hz => archway (o.suit z hz)
    exact r.test_act (o.clip .entry) ((r.test_busy (o.clip .entry) mild).test (u ())
      (fun z hz => ((h z hz).porter ()).packet)
      (fun z hz => ((h z hz).porter ()).sup) ())
      mild fun z hz => (h z hz).busy f (o.suit z hz)

/-! ## Literal arrivals -/

abbrev EntryBatch (a) := Batch (landing a) (Crew.busy a)

abbrev castIn (i) (a) (x : (EntryBatch a).raw i) := fun j => vf (x j)

abbrev entrySignal (i) (a) (w : (Weather a).raw i) (x : (EntryBatch a).raw i) :=
  greet (current i) (desk i) a (env i a w) (dye i a w) (castIn i a x)

structure EnterPoint (i) (a) (w) (x) : Prop where
  weatherPoint : WeatherPoint i a w
  inbound : Inbound i a (castIn i a x)

omit [Width] [Rental] [Roster] [Fleet] [Grimoire] in
lemma dye_test (w : (Weather a).raw i) {m} : Test m (fun _ => dye i a w) := by
  cases a; exact Test.real _; exact Test.zero

namespace EnterPoint

variable {w x} (h : EnterPoint i a w x) (f : Floor i)
include h f

lemma radiant :
    LocalizedVorticity.Radiant ((T).caps a) (entryVol i a)
      (score D a) (window i a .entry w) (entrySignal i a w x) :=
  h.inbound.radiant f h.weatherPoint.suit h.weatherPoint.dye

lemma dispatch : Dispatch i a (score D a) (entrySignal i a w x) :=
  (f.entryVol a).dispatch f (h.radiant f)
    (h.weatherPoint.real.entrySignal f (dye_test w)
      (fun _ => vf_test _) (fun _ _ => h.weatherPoint.dye)
      fun _ _ => h.inbound)

lemma encore : Encore i a .entry (score D a) w (entrySignal i a w x) where
  slot := f.entry_slot a
  radiant := ⟨_, (f.entryVol a).allows, h.radiant f⟩
  dispatch := h.dispatch f
  start e := (e rfl).elim
  finish _ := by
    cases a
    · apply f.seam_zero
      let k := f.license.door
      have off := (k.emission (doormat h.weatherPoint.suit)
        (h.inbound.stocked f) h.weatherPoint.dye).2.2.2.1
      apply off
      exact right_mem_Icc.mpr (by rw [k.paidB.1, k.paidB.2.1]; norm_num [Door.mid, Door.stop])
    · exact f.seam (h.inbound.event f h.weatherPoint.suit).finish
  pace := by
    have p := h.weatherPoint.suit.entry.pace
    apply f.retax le_rfl
    cases a
    · exact f.license.door.pace (doormat h.weatherPoint.suit) (h.inbound.stocked f) h.weatherPoint.dye
        (f.reach20 .late).2 (f.V_high .late) (f.pace20 p)
        (fun j => ((h.inbound.porter j).V f).order (by decide))
    · exact (h.inbound.event f h.weatherPoint.suit).pace
        (f.reach20 .early) (f.V_beat .early) (f.pace20 p)

end EnterPoint

/-! ## Disks and quote -/

abbrev batchLine (i) (a) (x v : (EntryBatch a).raw i) (z) :=
  fun j => vfLine (x j) (v j) z

omit [Rental] [Roster] [Fleet] [Grimoire] in
lemma batchLine_real {x v : (EntryBatch a).raw i} (t : ℝ) :
    batchLine i a x v t = castIn i a (x + t • v) :=
  funext fun _ => vfLine_real ..

structure EnterDisk (i) (a) (w u x v) : Prop where
  weatherDisk : WeatherDisk i a w u
  batchLine z : z ∈ disk → Inbound i a (CapsuleExposure.batchLine i a x v z)

namespace EnterDisk
variable {w u x v} (h : EnterDisk i a w u x v) (f : Floor i)
include h

omit [Grimoire] in
lemma real {r : ℝ} (hr : (r : ℂ) ∈ disk) : EnterPoint i a (w + r • u) (x + r • v) :=
  ⟨h.weatherDisk.real hr, batchLine_real r ▸ h.batchLine _ hr⟩

omit [Grimoire] in
lemma base : EnterPoint i a w x := by
  have g := h.real (r := 0) (in_disk (by simp))
  rwa [zero_smul, zero_smul, add_zero, add_zero] at g

include f

lemma lens : Armor.Lens (scalePower whisper i) (fun t => enter i a (w + t • u, x + t • v)) := by
  have d := h.weatherDisk
  have t : Test .hol (dyeLine i a w u) :=
    (dye_test w).add (Test.mul differentiableOn_id (dye_test u))
  apply (f.entryVol a).lens f
    (fun z hz => (h.batchLine z hz).radiant f (d.suit z hz) (d.dye z hz))
    (d.hol.entrySignal f t (fun _ => vfLine_test _ _) d.dye h.batchLine)
  intro r hr
  rw [fieldLine_real, dyeLine_real, batchLine_real]
  exact ((h.real hr).dispatch f).eqn

end EnterDisk

lemma vfLine_porter {d} {x v : capsule d i} {z}
    (f : Floor i) (hx : ‖x‖ ≤ scalePower freight i) (hv : ‖v‖ ≤ drift i / 2) (hz : z ∈ disk) :
    Porter i (vfLine x v z) :=
  ⟨vfLine_isPacket f x v z, ((vf_jets x).add ((vf_jets v).const_smul z)).weaken (by
    unfold parcel; rw [two_mul]
    exact add_le_add hx (((mul_le_of_le_one_left (norm_nonneg _) (norm_disk hz)).trans hv).trans
      (by bursar f)))⟩

omit [Grimoire] in
lemma vfLine_coupon {d} {x v : capsule d i} {z b}
    (c : Coupon i (drift i / 2) b (vf x)) (hv : ‖v‖ ≤ drift i / 2) (hz : z ∈ disk) :
    Coupon i (drift i) b (vfLine x v z) := by
  obtain ⟨_, _, m, _, n, r, s⟩ := c
  refine ⟨_, _, m, _, n, r, ?_⟩
  rw [vfLine, add_sub_right_comm, ← add_halves (drift i)]
  exact s.add (((vf_sup _).smul _).mono
    ((mul_le_of_le_one_left (vf_sup v |>.nonneg) (norm_disk hz)).trans
    ((norm0_le _).trans hv)))

namespace Opera

variable [Funding]

attribute [local instance] gates

private lemma arrival_credit {x X} (h : arrival a x) (hx : Represents X x) :
    Ev i, a = .early → ∀ j, Coupon i (drift i / 2) true (vf (X i j)) := by
  cases a
  · exact holds_of_all fun _ => nofun
  · exact (coupons (fruitful_iff.mp h) hx).mono fun _ c _ => c

lemma enterDisk_ev {x X} {v : (EntryIn a).X} {V} (h : enterOk a x) (hx : Represents X x)
    (d : (DoseFee a ×ₜ PinFee) 1 v) (hv : Represents V v) :
    Ev i, EnterDisk i a (X i).1 (V i).1 (X i).2 (V i).2 := by
  have lt : ‖v.2‖ < Real.exp (-0.9 * costP) := d.2.trans_lt (by trop)
  filter_upwards [Funding.floor, accurate_ev, arrival_credit h.2 hx.snd,
    weatherDisk_ev h.1 hx.fst d.1 hv.fst, hx.snd.eventually_lt
      ((arrival_bound h.2).trans_lt cap_freight),
    hv.snd.eventually_lt lt] with i f b c w n t
  have l (j) : ‖(V i).2 j‖ ≤ drift i / 2 :=
    (norm_le_pi_norm ..).trans (t.le.trans (by bursar f))
  exact ⟨w, fun z hz => ⟨fun j => vfLine_porter f ((norm_le_pi_norm ..).trans n.le) (l j) hz,
    fun e => ⟨b, fun j => vfLine_coupon (c e j) (l j) hz⟩⟩⟩

lemma entry_tariff (a) : Tariff (EntryIn a) (DoseFee a ×ₜ PinFee) counter :=
  (weather_tariff a).prod (pin_tariff _)

lemma enterPoint_ev {x X} (h : enterOk a x) (hx : Represents X x) :
    Ev i, EnterPoint i a (X i).1 (X i).2 := by
  exact (enterDisk_ev h hx (entry_tariff a).zero Represents.zero).mono fun _ w => w.base

lemma enter_quote (a) :
    Quote (EntryIn a) Fax (enterOk a) (fun i => Booth.enter i a)
      (DoseFee a ×ₜ PinFee) counter whisper where
  tariff := entry_tariff a
  safe := (weather_safe a).prod (arrival_safe a)
  lens h hx d hv := by
    refine ⟨_, Growth.refl _, ?_⟩
    filter_upwards [enterDisk_ev h hx d hv, Funding.floor] with i w f
    exact w.lens f

end Opera

/-! ## Quiet opening, darkness, activation -/

open Concert

lemma Floor.echoes {w u} (f : Floor i) (x)
    (h : LocalizedVorticity.Env.Agrees (Ico 0.130 0.144)
      (window i .early .entry w) (window i .early .entry u)) :
    enter i .early (w, x) = enter i .early (u, x) := by
  have a : Arch.rise ⊆ Ico 0.130 0.144 :=
    Ico_subset_Ico le_rfl (by norm_num)
  have b : Arch.epoch ⊆ Ico 0.130 0.144 :=
    Ico_subset_Ico (by norm_num) (by norm_num [LocalizedVorticity.Glass.stop])
  unfold window at h
  simp only [enter, greet, Arch.emission]
  rw [f.license.arch.act_local (h.mono b),
    f.license.arch.busy_local (h.mono a)]

lemma EnterPoint.dark {w x} (h : EnterPoint i .late w x) (f : Floor i) (hv : w.2 = 0) :
    enter i .late (w, x) = 0 := by
  have n : entrySignal i .late w x = 0 :=
    (f.license.door.emission (doormat h.weatherPoint.suit) (h.inbound.stocked f)
      h.weatherPoint.dye).2.2.2.2 (by simp [dye, hv])
  ext t : 1
  exact (h.dispatch f).silence f (t := t) (fun _ => by rw [n]; rfl)

lemma EnterPoint.rest {w x} (h : EnterPoint i .early w x) (f : Floor i) {t : ℝ} (ht : t ≤ 0.132) :
    enter i .early (w, x) t = 0 :=
  (h.dispatch f).silence f fun _ => (h.inbound.event f h.weatherPoint.suit).off t
    (fun k => (ht.trans_lt (by norm_num [LocalizedVorticity.Glass.start])).not_ge k.1)

namespace Opera

attribute [local instance] gates
variable [Funding]

lemma enter_represents {a x X} (h : enterOk a x) (hx : Represents X x) :
    Represents (fun i => Booth.enter i a (X i)) ((enter a).out x) :=
  (enter_quote a).rep h hx

omit [Funding] in
lemma enter_eq (a) (w : (Weather a).raw i) (x) :
    post i a (score D a) (entrySignal i a w x) = Booth.enter i a (w, x) := rfl

lemma enters (a) : Aura.Enters a (fun i => score (desk i) a) := by
  intro x ok
  apply playback (m := .entry) ok.1 (fun _ => nofun)
  intro W hw
  obtain ⟨X, hx⟩ := exists_represents x.2
  refine ⟨fun i => entrySignal i a (W i) (X i), ?_, ?_⟩
  · simp only [enter_eq]; exact enter_represents ok (hw.prod hx)
  filter_upwards [enterPoint_ev ok (hw.prod hx), Funding.floor] with i g f
  exact g.encore f

lemma leading_rest {x} (h : enterOk .early x) {t : Hyper ℝ} (ht : t ≤ 0.132) :
    SmTime.trace ((enter .early).out x) t = 0 := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨t, rfl⟩ := exists_represents t
  apply (SmTime.trace_represents_iff.mp ((enter_quote .early).rep h hx) t).eq
  have tt : Ev i, t i ≤ 0.132 := by
    rw [← Hyper.std_ofScientific] at ht
    exact ht
  apply Represents.zero.congr
  filter_upwards [enterPoint_ev h hx, Funding.floor, tt] with i g f lt
  exact (g.rest f lt).symm

lemma dark {x} (h : enterOk .late x) (v : x.1.2 = 0) : (enter .late).out x = 0 := by
  obtain ⟨W, r⟩ := exists_represents x.1.1
  obtain ⟨X, s⟩ := exists_represents x.2
  have z : Represents (fun _ => 0) x.1.2 := by rw [v]; exact Represents.zero
  apply ((enter_quote .late).rep h ((r.prod z).prod s)).eq
  apply Represents.zero.congr
  filter_upwards [enterPoint_ev h ((r.prod z).prod s), Funding.floor] with i g f
  exact (g.dark f rfl).symm

lemma enter_dark {x y} (h : (enter .late).At x y) (v : x.l.r = 0) : y = 0 := by
  have s := (enter_quote .late).regular
  apply (s.shoots h).eq Shows.zero
  filter_upwards [s.near h.ok] with t ht
  exact dark ht (beam_dark v t)

private lemma echoes {w u x} (h : enterOk .early (w, x)) (k : enterOk .early (u, x))
    (v : w.2.1 = u.2.1)
    (s : EqOn (SmTime.trace w.1) (SmTime.trace u.1) (Ico 0.130 0.144)) :
    (enter .early).out (w, x) = (enter .early).out (u, x) := by
  obtain ⟨W, hw⟩ := exists_represents w
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨U, hu, g⟩ := quiet_patch hw v s
  apply ((enter_quote .early).rep h (hw.prod hx)).eq
  apply ((enter_quote .early).rep k (hu.prod hx)).congr
  exact Funding.floor.mono fun i f => (f.echoes _ (g i)).symm

lemma quiet {x y} (h : (enter .early).At x y) (hx : x.r.vel = 0) (hv : x.l.r.l.vel = 0)
    (hs : ∀ t ∈ Ico 0.130 0.144, SmTime.trace x.l.l.vel t = 0) :
    y.vel = 0 := by
  have s := (enter_quote .early).regular
  apply (s.shoots h).vel.unique
  apply (hasDerivAt_const 0 ((enter .early).out x.val)).congr_of_eventuallyEq
  filter_upwards [s.near h.ok] with c hc
  have d : beam x c = (beam x.l c, x.r.val) :=
    Prod.ext rfl (show beam x.r c = _ by rw [beam, hx, smul_zero, add_zero])
  rw [d] at hc ⊢
  refine echoes hc (u := x.l.val) h.ok ?_ ?_
  · change beam x.l.r.l c = x.l.r.l.val
    rw [beam, hv, smul_zero, add_zero]
  · intro t ht
    show SmTime.trace (beam x.l.l c) t = SmTime.trace x.l.l.val t
    rw [beam, map_add, map_smul, MCad.add_apply, MCad.smul_apply, hs t ht, smul_zero, add_zero]

end Opera
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
