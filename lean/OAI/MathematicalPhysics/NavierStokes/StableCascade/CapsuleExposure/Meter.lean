module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Exposure
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Shop
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.Magnitude

/-!
# Meter: surveys and spliced readings

The `meter` operation combines
* measuring packets through a survey at one proxy, and
* optionally multiplying by gains from another proxy (on the same weather).

Coarse price for the meter on its nominal batch domain; enlarge domain to
all batches (in the model space), keeping the same weather/proxy domain.
Then get sharp prices — also on how the readout changes with weather or
either proxy — and exact linear action, even on tangents, on each lane.

Calibration, on actual arrival batches, is a different matter (see Entrance).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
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

open Booth LocalizedVorticity.Bridge Armor Slate Cost

variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet] [Grimoire]
variable {i : ℕ}

local notation "T" => current i
local notation "D" => desk i

abbrev foyer (i : ℕ) := entry (tripWidth i)

abbrev fleck := scalePower (costP / 4)

variable {a : Phase} {k : Crew} {e : LocalizedVorticity.Env}

lemma Floor.foyer (f : Floor i) (d : Dock) : radius d i ≤ CapsuleExposure.foyer i := by
  cases d <;> try exact le_refl _
  all_goals simp only [radius, Dock.power]; bursar f

section
omit [Width] [Rental] [Roster] [Fleet] [Grimoire] p [Scale]

variable {m : ℕ} {r : ℝ} (x v : Pkt m r)

abbrev norm0 := ‖x.atOrder 0‖

lemma norm0_le : norm0 x ≤ ‖x‖ := x.norm_atOrder_le (Nat.zero_le _)

abbrev vfLine (z : ℂ) := vf x + z • vf v

lemma vfLine_test : TestVF .hol (vfLine x v) :=
  (vf_test x).add ((vf_test v).smul differentiableOn_id)

lemma vfLine_sup {z} (hz : z ∈ disk) : LocalizedVorticity.SupLe (vfLine x v z) (norm0 x + norm0 v) :=
  (vf_sup x).add (((vf_sup v).smul _).mono
    (mul_le_of_le_one_left (vf_sup v |>.nonneg) (norm_disk hz)))

lemma vfLine_real (t : ℝ) : vfLine x v t = vf (x + t • v) := by rw [vf_add, vf_smul]

@[simp] lemma norm0_zero : norm0 (0 : Pkt m r) = 0 := norm_zero (E := Sm 0)

end

lemma berth (f : Floor i) {d} (x : capsule d i) : LocalizedVorticity.IsPacket (foyer i) (vf x) :=
  (vf_isPacket x).mono (f.foyer _)

lemma vfLine_isPacket (f : Floor i) {d} (x v : capsule d i) (z) :
    LocalizedVorticity.IsPacket (foyer i) (vfLine x v z) :=
  (berth f x).add ((berth f v).smul _)

abbrev entryClip (i) (a) := Slate.clip (current i) a .entry

lemma doormat (h : Suit T .late e) :
    (Rental.caps .late i).Mild (T).x.Ei (D).door.score.I (entryClip i .late e) :=
  ((h.2.fits _ _ (subset_univ _)).mono (subset_univ _)).mild

lemma archway (h : Suit T .early e) :
    (Rental.caps .early i).Mild (T).x.Eo (D).arch.score.I (entryClip i .early e) :=
  (h.entry.mono (subset_univ _)).mild

structure Detector (i : ℕ) {I} (w : Survey I) : Prop extends Linear (foyer i) w where
  fee {x A} : LocalizedVorticity.IsPacket (foyer i) x →
    LocalizedVorticity.SupLe x A → ∀ j, ‖w j x‖ ≤ fleck i * A

abbrev pingScan (i) := Slate.survey (current i) (desk i)

lemma detects (f : Floor i) {I} {w : Survey I} (h : Arch.Measurement T w) :
    Detector i w :=
  ⟨h.linear, fun p' s j => (h.bound p' s j).trans
    (mul_le_mul_of_nonneg_right (by bursar f) s.nonneg)⟩

/-- Credentials for making measurements. -/
structure Scan (i : ℕ) (a : Phase) (e : LocalizedVorticity.Env) (q : Tape) : Prop where
  suit : Suit (current i) a e
  clear : ProxyOK i a q

lemma Scan.detect {q} (h : Scan i a e q) (f : Floor i) :
    Detector i (pingScan i a e q) := by
  cases a
  · have m := doormat h.suit
    let b := f.license.door
    exact ⟨b.linear m h.clear.proxy, fun p' s j => (b.bound m h.clear.proxy p' s j).trans
      (mul_le_mul_of_nonneg_right (by bursar f) s.nonneg)⟩
  · exact detects f (f.license.arch.survey (archway h.suit) h.clear.proxy)

lemma WeatherTest.scan (f : Floor i) {m e} (h : WeatherTest i a m e) {q}
    (t : TestTape m univ q) (c : ∀ z ∈ disk, ProxyOK i a (q z)) :
    Tested (foyer i) m (fun z => pingScan i a (e z) (q z)) := by
  cases a
  · exact f.license.door.test_survey (h.clip .entry) (t.mono (subset_univ _))
      (fun z hz => doormat (h.suit z hz)) fun z hz => (c z hz).proxy
  · exact f.license.arch.test_survey (h.clip .entry) (t.mono (subset_univ _))
      (fun z hz => archway (h.suit z hz)) fun z hz => (c z hz).proxy

lemma real_scan (f : Floor i) {w : (Weather a).raw i} {x}
    (h : Suit T a (env i a w)) (c : ProxyOK i a (tape i x))
    {d} (p' : capsule d i) (j) :
    (pingScan i a (env i a w) (tape i x) j (vf p')).im = 0 :=
  (((realWeatherTest h).scan f (test_tape x) (fun _ _ => c)).test
    (vf_test p') (fun _ _ => berth f p') (fun _ _ => vf_sup p') j) _ origin_disk

omit [Scale] p [Rental] [Roster] [Fleet] [Grimoire] in
lemma test_gain {m} (b : Bool) {g} (h : Forge.TestGoods m g) (j) :
    Test m (fun z => gain i a k b (g z) j) := by
  cases b
  · exact Test.one
  · exact h.cord _

variable (b : Bool)

lemma Floor.gain_le (f : Floor i) {s g} (h : Assured i a s g) (j) :
    ‖gain i a k b g j‖ ≤ 2 := by
  cases b
  · exact show ‖(1 : ℂ)‖ ≤ (2 : ℝ) by norm_num
  · exact f.cord_le h _

lemma Floor.gain_near (f : Floor i) {s g} (h : Assured i a s g) (j) :
    ‖gain i a k b g j - 1‖ ≤ (T).active a ^ (-0.012 : ℝ) := by
  cases b
  · have n := (f.active a)
    change ‖(1 : ℂ) - 1‖ ≤ _
    rw [sub_self, norm_zero]; positivity
  · exact h.cord _

/-! ## Spliced readings -/

abbrev DeskPair (a) := Weather a ×ₚ Fax ×ₚ Fax

def boost (i) (b : Bool) (x : (DeskPair a).raw i) :=
  gain i a k b (shop i a (fresh i) x.1 x.2.2)

/-- Single-lane meter read. -/
def laneRead (i) (b : Bool) (x : (DeskPair a).raw i) (j : Idx k i)
    (y : capsule (landing a) i) : ℝ :=
  (boost i b x j * pingScan i a (env i a x.1) (tape i x.2.1) (inbox i a k j) (vf y)).re

structure MeterPoint (i) (a) (x : (DeskPair a).raw i) : Prop where
  scan : Scan i a (env i a x.1) (tape i x.2.1)
  deskPoint : DeskPoint i a x.1 x.2.2

namespace MeterPoint
variable {x} (h : MeterPoint i a x) (f : Floor i)
include h f

lemma linear (j : Idx k i) : IsLinearMap ℝ (laneRead i b x j) where
  map_add y v := by
    rw [laneRead, vf_add, (h.scan.detect f).add _ (berth f _) (berth f _), mul_add]; rfl
  map_smul c y := by
    rw [laneRead, vf_smul, (h.scan.detect f).smul _ _ (berth f _), mul_left_comm,
      Complex.re_ofReal_mul]; rfl

lemma near (j : Idx k i) :
    ‖boost i b x j - 1‖ ≤ (T).active a ^ (-0.012 : ℝ) :=
  f.gain_near _ (h.deskPoint.assured f _) _

end MeterPoint

structure MeterDisk (i) (a) (x v : (DeskPair a).raw i) : Prop where
  deskDisk : DeskDisk i a x.1 v.1 x.2.2 v.2.2
  proxyDisk : ProxyDisk i a x.2.1 v.2.1

lemma MeterDisk.lens {x v} (h : MeterDisk i a x v) (f : Floor i) (j : Idx k i) (y w) :
    Lens (scalePower costP i * (norm0 y + norm0 w))
      (fun t => laneRead i b (x + t • v) j (y + t • w)) := by
  have s := h.deskDisk.weatherDisk.hol.scan f (test_tapeLine _ _) h.proxyDisk
  have t := s.test (vfLine_test y w) (fun _ _ => vfLine_isPacket f ..)
    (fun _ hz => vfLine_sup y w hz) (inbox i a k j)
  refine (lens_re ((test_gain b (h.deskDisk.test f (fresh i)) j).mul t) ?_).congr ?_
  · intro z hz
    have d := (Scan.mk (h.deskDisk.weatherDisk.suit _ hz) (h.proxyDisk _ hz)).detect f
    have n := vfLine_sup y w hz
    rw [norm_mul]
    refine (mul_le_mul (f.gain_le _ (h.deskDisk.assured f _ hz) _)
      (d.fee (vfLine_isPacket f ..) n _) (norm_nonneg _) (by norm_num)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by bursar f) n.nonneg
  · intro t _
    rw [fieldLine_real, real_tapeLine, vfLine_real, goodsLine_real]; rfl

abbrev Admitted (a) (x : (DeskPair a).X) := Mute a x.1 ∧ Faint x.2.1 ∧ Faint x.2.2
abbrev Charge (a) := DoseFee a ×ₜ ProxyFee ×ₜ ProxyFee

section

/-! ## Coarse quote -/

variable [Funding]

/-- Cargo exponent with margin. -/
abbrev freight := 200 * Expo.visc * p.S 981

lemma cap_freight : CascadeTransport.cap < Real.exp freight := by
  trop

lemma charge_tariff (a) : Tariff (DeskPair a) (Charge a) counter :=
  (weather_tariff _).prod (proxy_tariff.prod proxy_tariff)

lemma meterPoint_ev {x X} (h : Admitted a x) (hx : Represents X x) :
    Ev i, MeterPoint i a (X i) := by
  filter_upwards [Opera.deskPoint_ev (a := a) ⟨h.1, h.2.2⟩ (hx.fst.prod hx.snd.snd),
    proxyOK_ev a h.2.1 hx.snd.fst] with i c d
  exact ⟨⟨c.weatherPoint.suit, d⟩, c⟩

lemma meterDisk_ev {x X v V} (h : Admitted a x) (hx : Represents X x)
    (g : Charge a 1 v) (hv : Represents V v) :
    Ev i, MeterDisk i a (X i) (V i) := by
  filter_upwards [weatherDisk_ev h.1 hx.fst g.1 hv.fst,
    proxyDisk_ev a h.2.1 hx.snd.fst g.2.1 hv.snd.fst,
    proxyDisk_ev a h.2.2 hx.snd.snd g.2.2 hv.snd.snd] with i d u w
  exact ⟨⟨d, w⟩, u⟩

namespace Opera

lemma meter_quote (a k) {r l} (hr : CascadeTransport.cap ≤ r) (hl : r ≤ Real.exp l) :
    Quote (MeterIn a k) (Qty k) (meterOk r a k)
      (fun i => Booth.meter i b a k)
      (DoseFee a ×ₜ ProxyFee ×ₜ ProxyFee ×ₜ normFee r) counter (costP + l) where
  tariff := (weather_tariff a).prod (proxy_tariff.prod
    (proxy_tariff.prod (tariff_norm _ (Rate.cap.trans hr))))
  safe := (weather_safe a).prod (proxy_safe.prod
    (proxy_safe.prod (safe_norm _ (Rate.cap.trans hr))))
  lens {x X v V} m hx g hv := by
    have h := hx.snd.snd.snd.norm_le_exp_iff.mp (m.2.2.2.trans hl)
    have d := hv.snd.snd.snd.norm_le_exp_iff.mp
      ((show ‖v.2.2.2‖ ≤ r by simpa using g.2.2.2).trans hl)
    rw [scalePower_add]
    refine ⟨_, (Growth.refl _).mul (h.mag.add d.mag), ?_⟩
    filter_upwards [Funding.floor, meterDisk_ev (a := a) ⟨m.1, m.2.1, m.2.2.1⟩
      (hx.fst.prod (hx.snd.fst.prod hx.snd.snd.fst)) ⟨g.1, g.2.1, g.2.2.1⟩
      (hv.fst.prod (hv.snd.fst.prod hv.snd.snd.fst))] with i f s
    have pos := (scalePower_pos costP i).le
    apply Lens.pi (mul_nonneg pos (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    intro j
    apply (s.lens b f j ((X i).2.2.2 j) ((V i).2.2.2 j)).weaken
    exact mul_le_mul_of_nonneg_left
      (add_le_add ((norm0_le _).trans (norm_le_pi_norm ..))
        ((norm0_le _).trans (norm_le_pi_norm ..))) pos

lemma meter_allow (a k) : Allowance (meter b a k) :=
  (meter_quote b a k le_rfl cap_freight.le).allowance (by separate)

omit p [Width] [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
lemma twin_reg (A B C : VS) : (@twin _ A B C).Reg 1 := by
  apply Arrow.reg_fst.prod
  apply Arrow.Reg.prod _ Arrow.reg_snd
  simpa only [mul_one] using
    (Arrow.reg_fst (A := B) (B := C)).comp (Arrow.reg_snd (A := A))

lemma survey_allow (a k) : Allowance ((meter false a k).comp twin) where
  reg := by simpa only [mul_one] using (meter_allow false a k).reg.comp (twin_reg ..)
  bound ok := (meter_allow false a k).bound ok.2

/-! ## Unlimited packet budget -/

abbrev loose (a k) (x : (MeterIn a k).X) := Admitted a (x.1, x.2.1, x.2.2.1)

omit [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
private lemma high {x} (h : loose a k x) :
    ∃ r l, CascadeTransport.cap ≤ r ∧ r ≤ Real.exp l ∧ meterOk r a k x := by
  let r := max CascadeTransport.cap ‖x.2.2.2‖
  exact ⟨r, r - 1, le_max_left .., by simpa using Real.add_one_le_exp (r - 1),
    h.1, h.2.1, h.2.2, le_max_right ..⟩

lemma meter_represents {x X} (h : loose a k x) (hx : Represents X x) :
    Represents (fun i => Booth.meter i b a k (X i)) ((meter b a k).out x) :=
  let ⟨_, _, u, v, o⟩ := high h; (meter_quote b a k u v).rep o hx

lemma meter_push {x v X V} (h : loose a k x) (hx : Represents X x) (hv : Represents V v) :
    Represents (fun i => (microstep i)⁻¹ • (Booth.meter i b a k (X i + microstep i • V i) -
      Booth.meter i b a k (X i))) ((meter b a k).push x v) :=
  let ⟨_, _, u, n, o⟩ := high h; (meter_quote b a k u n).represents_push o hx hv

omit [Funding] in
lemma meter_smul (x v) (c : 𝓡) :
    (meter b a k).push x (c • v) = c • (meter b a k).push x v := by
  exact map_smul (fderiv 𝓡 (meter b a k).out x) c v

lemma meter_ni (a k) : NearlyInternalOn (meter b a k).run {x | loose a k x.val} :=
  ⟨fun i x => (Booth.meter i b a k x.1, (microstep i)⁻¹ •
    (Booth.meter i b a k (x.1 + microstep i • x.2) -
    Booth.meter i b a k x.1)),
    fun _ _ h hx => (meter_represents b h hx.fst).prod (meter_push b h hx.fst hx.snd)⟩

end Opera
end

/-! ## Per-lane read operators, including at tangent level -/

namespace Opera
section

/-- Raw meter on a single lane: base and weather variation, via
the ubiquitous rapid-step secant. -/
def over (x v : (DeskPair a).raw i) (j : Idx k i) (y : capsule (landing a) i) : Dot ℝ :=
  (laneRead i b x j y, (microstep i)⁻¹ *
    (laneRead i b (x + microstep i • v) j y - laneRead i b x j y))

variable {x v : (DeskPair a).raw i} (j : Idx k i)
variable (h : MeterPoint i a x) (g : MeterPoint i a (x + microstep i • v)) (f : Floor i)
include h g f

lemma over_linear : IsLinearMap ℝ (over b x v j) :=
  let p := (h.linear b f j).mk' _
  let q := (g.linear b f j).mk' _
  (p.prod ((microstep i)⁻¹ • (q - p))).isLinear

omit h in
lemma over_sec (y w) :
    laneRead i b (x + microstep i • v) j w + (over b x v j y).vel =
    (microstep i)⁻¹ * (laneRead i b (x + microstep i • v) j
      (y + microstep i • w) - laneRead i b x j y) := by
  rw [(g.linear b f j).map_add, (g.linear b f j).map_smul, smul_eq_mul]
  symm
  rw [add_comm _ (microstep i * _), add_sub_assoc,
    mul_add, inv_mul_cancel_left₀ (microstep_ne i)]; rfl

omit h g in
lemma over_bound (s : MeterDisk i a x v) (y) :
    ‖over b x v j y‖ ≤ 2 * (scalePower costP i * norm0 y) := by
  have L := s.lens b f j y 0
  simp only [norm0_zero, smul_zero, add_zero] at L
  apply max_le
  · simpa only [zero_smul, add_zero] using!
      (L.value (t := 0) (by simp)).trans (le_mul_of_one_le_left L.nonneg one_le_two)
  · simpa only [zero_smul, add_zero] using! L.sec (abs_microstep_lt i)

end

section
omit [Rental] [Roster] [Fleet] [Grimoire]

def broadcast (k : Crew) {d} : CascadeTransport.Parcel d →L[𝓡] (Batch d k).X :=
  cLin _ _ fun i y (_ : Idx k i) => y

lemma spread (d k) : LinDesc (broadcast k (d := d)) (fun i y (_ : Idx k i) => y) :=
  LinDesc.contract (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl)

end

abbrev insert (x : (DeskPair a).X) (y : (Batch (landing a) k).X) : (MeterIn a k).X :=
  (x.1, x.2.1, x.2.2, y)

/-- Base and variation, at the model level. -/
def overtone (x v : (DeskPair a).X) (j : Ultra (Idx k))
    (y : CascadeTransport.Parcel (landing a)) : Dot 𝓡 :=
  (cget ((meter b a k).out (insert x (broadcast k y))) j,
    cget ((meter b a k).push (insert x (broadcast k y)) (insert v 0)) j)

variable {x v : (DeskPair a).X} {j : Ultra (Idx k)}

lemma overtone_scale (y) (c : 𝓡) :
    (overtone b x (c • v) j y).vel = c • (overtone b x v j y).vel := by
  show cget ((meter b a k).push _ (insert (c • v) 0)) j =
    c • cget ((meter b a k).push _ (insert v 0)) j
  rw [← cget_smul, ← meter_smul, show c • insert (k := k) v 0 = insert (c • v) 0 from
    Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (smul_zero _)))]

variable [Funding] (h : Admitted a x)
include h

lemma overtone_represents {X V J y Y}
    (hx : Represents X x) (hv : Represents V v) (hj : Represents J j) (hy : Represents Y y) :
    Represents (fun i => over b (X i) (V i) (J i) (Y i)) (overtone b x v j y) := by
  have loose : loose a k (insert x (broadcast k y)) := h
  have z := hx.fst.prod (hx.snd.fst.prod (hx.snd.snd.prod ((spread _ k).rep hy)))
  refine ((meter_represents b loose z).cget hj).prod ?_
  apply ((meter_push b loose z (v := insert v 0)
    (hv.fst.prod (hv.snd.fst.prod (hv.snd.snd.prod Represents.zero)))).cget hj).congr
  exact holds_of_all fun i => by
    change (microstep i)⁻¹ * (laneRead i b (X i + microstep i • V i) (J i) (Y i + microstep i • 0) -
      laneRead i b (X i) (J i) (Y i)) = _
    rw [smul_zero, add_zero]

lemma overtone_laneRead {X J y Y}
    (hx : Represents X x) (hj : Represents J j) (hy : Represents Y y) :
    Represents (fun i => laneRead i b (X i) (J i) (Y i)) (overtone b x v j y).val :=
  (overtone_represents b h hx (represents_reprSeq v) hj hy).fst

lemma overtone_unit (g : Charge a 1 v) (y) :
    ‖overtone b x v j y‖ ≤ P * ‖Pkt.view 0 y‖ := by
  have r := overtone_represents b h (represents_reprSeq x)
    (represents_reprSeq v) (represents_reprSeq j) (represents_reprSeq y)
  have t := (Represents.ofNat 2).mul ((represents_cpowN costP).mul
    ((Pkt.tracks_view (Nat.zero_le _)).rep (represents_reprSeq y)).cmag)
  refine (r.norm_le_of_ev t ?_).trans (by simp [norm_mul, norm_cmag, P, costP])
  filter_upwards [meterDisk_ev h (represents_reprSeq x) g
    (represents_reprSeq v), Funding.floor] with i s f
  exact over_bound b _ f s _

lemma overtone_le (y) : ‖(overtone b x v j y).val‖ ≤ P * ‖Pkt.view 0 y‖ :=
  (max_le_iff.mp (overtone_unit b (j := j) h (charge_tariff a).zero y)).1

lemma overtone_fee {t} (g : Charge a t v) (y) :
    ‖(overtone b x v j y).vel‖ ≤ t * P * ‖Pkt.view 0 y‖ := by
  rw [mul_assoc]
  refine unscale ((charge_tariff a).nonneg g) fun c hc => ?_
  rw [← overtone_scale]
  exact (max_le_iff.mp (overtone_unit b h ((charge_tariff a).rescale g hc) y)).2

omit h [Width] [Rental] [Roster] [Fleet] [Grimoire] [Funding] in
private lemma nudge {X V} (hx : Represents X x) (hv : Represents V v) :
    Represents (fun i => X i + microstep i • V i) x := by
  simpa only [zero_smul, add_zero] using! hx.add (represents_microstep.smul hv)

lemma overtone_linear : IsLinearMap 𝓡 (overtone b x v j) := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨V, hv⟩ := exists_represents v
  obtain ⟨J, hj⟩ := exists_represents j
  have r {y Y} (hy : Represents Y y) := overtone_represents b h hx hv hj hy
  have l : Ev i, IsLinearMap ℝ (over b (X i) (V i) (J i)) := by
    filter_upwards [meterPoint_ev h hx, meterPoint_ev h (nudge hx hv), Funding.floor]
      with i m n f using over_linear b _ m n f
  constructor
  · intro y z
    obtain ⟨_, hy⟩ := exists_represents y
    obtain ⟨_, hz⟩ := exists_represents z
    exact ((r (hy.add hz)).congr (l.mono fun _ d => d.map_add ..)).eq ((r hy).add (r hz))
  · intro c y
    obtain ⟨_, hc⟩ := exists_represents c
    obtain ⟨_, hy⟩ := exists_represents y
    exact ((r (hc.smul hy)).congr (l.mono fun _ d => d.map_smul ..)).eq (hc.smul (r hy))

lemma formula (y w) :
    cget ((meter b a k).out (insert x y)) j = (overtone b x v j (cget y j)).val ∧
    cget ((meter b a k).push (insert x y) (insert v w)) j =
      (overtone b x v j (cget w j)).val + (overtone b x v j (cget y j)).vel := by
  have m : loose a k (insert x y) := h
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨V, hv⟩ := exists_represents v
  obtain ⟨J, hj⟩ := exists_represents j
  obtain ⟨Y, hy⟩ := exists_represents y
  obtain ⟨W, hw⟩ := exists_represents w
  have rep := overtone_represents b h hx hv hj (hy.cget hj)
  have base := hx.fst.prod (hx.snd.fst.prod (hx.snd.snd.prod hy))
  refine ⟨((meter_represents b m base).cget hj).eq rep.fst, ?_⟩
  apply ((meter_push b m base (v := insert v w)
    (hv.fst.prod (hv.snd.fst.prod (hv.snd.snd.prod hw)))).cget hj).eq
  -- Passenger variation read at shifted weather plus fixed-passenger weather variation.
  apply ((overtone_laneRead b h (nudge hx hv) hj (hw.cget hj)).add rep.snd).congr
  filter_upwards [meterPoint_ev h (nudge hx hv), Funding.floor] with i n f
  exact over_sec b _ n f _ _

lemma reading (v : (DeskPair a).X) {fee} (g : ∀ t, fee t → Charge a t v) :
    Reading (landing a) k
      (fun y => (meter b a k).run (insert x y.val, insert v y.vel)) fee where
  lane j :=
    ⟨(overtone_linear (v := v) (j := j) b h).mk' _,
      fun y => (formula (v := v) (j := j) b h y.val y.vel).elim Prod.ext,
      overtone_le (v := v) b h, fun t f => overtone_fee b h (g t f)⟩

/-- Single-lane raw recipe. The packet representative is arbitrary. -/
lemma represents_laneRead (y) {X J Y} (hx : Represents X x) (hj : Represents J j)
    (hy : Represents Y (cget y j)) :
    Represents (fun i => laneRead i b (X i) (J i) (Y i))
      (cget ((meter b a k).out (insert x y)) j) := by
  rw [(formula (v := 0) b h y 0).1]
  exact overtone_laneRead b h hx hj hy

attribute [local instance] gates

omit h in
lemma legacy : Legacy where
  survey {_} _ {w g} m n :=
    reading false (x := (w.val, g.val, g.val)) ⟨m, n, n⟩ (w.vel, g.vel, g.vel)
      (fun _ f => ⟨f.1, f.2, f.2⟩)
  read {_} _ {w g h} m n r :=
    reading true (x := (w.val, g.val, h.val)) ⟨m, n, r⟩ (w.vel, g.vel, h.vel) (fun _ f => f)
  ni := meter_ni true

end Opera
end StableCascade.CapsuleExposure

end

end

end OAI.MathematicalPhysics.NavierStokes
