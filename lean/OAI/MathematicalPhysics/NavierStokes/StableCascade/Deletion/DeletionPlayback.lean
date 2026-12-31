module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Session
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Galley
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Splice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ChronologicalExpansion.Mild
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gimbal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw

/-!
# Packet playback: taps, microphones, passengers

IV §CA.3. Spooling (both value and variation) of the travelling packets.
A spool records the air for the two legs up to issue, and the departing
packet. A pickup records the air for onward arrival and the microphone
transfer parameters.

First: shifts, for comparing these data at visible and invisible
reference plays. `dust` is a budget for errors due to such shifts,
comfortably below `blur`.

We then describe the microphone readers (`head`) on the sharp passenger
class, and the change in these readers due to the shifts.

Finally, running spools: spool to ferry, pickup to receiver.
Exact packet identity along the flight (`Packed.wave`), and value of
the playback (`receipt_lane`); prices and comparison under shifts.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Deletion
open Analysis.AsymptoticField HarmonicTransfer ChronologicalExpansion RegularStages CascadeTransport
open CapsuleExposure SensingAperture Set Function
open scoped FastCol

/-! ## Perturbations -/

section
variable [Params]

abbrev ε := Real.exp (-0.3 * Budget.vp 936)
abbrev stipend := Budget.fee 932

/-- Tap shift between visible and signed spools.
Velocity price suffices on signed spools only. -/
structure Shift {X : Type} [NormedAddCommGroup X] (x y : Dot X) : Prop where
  gap : ‖x - y‖ ≤ ε
  fee : ‖y.vel‖ ≤ stipend

abbrev dust := Real.exp (-0.1 * Budget.vp 936)

lemma ε_pos : 0 < ε := Real.exp_pos _
lemma blur_pos : 0 < blur := Real.exp_pos _
lemma gauge_pos : 0 < gauge := Real.exp_pos _

variable [FarApart]

lemma gauge_le : gauge ≤ 1 := by trop []
lemma mild_lt : mildness < 1 := by trop []
lemma blur_le : blur ≤ mildness := by trop []
lemma dust_le : dust ≤ blur := by trop []
lemma ε_le : ε ≤ dust := by trop []
lemma ε_blur : ε ≤ blur := ε_le.trans dust_le
lemma stipend_one : 1 ≤ stipend := by trop []

lemma reserve_one : 1 ≤ Q 1 := by trop []

end

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]

lemma dot_norm (p : Dot (X × Y)) : ‖p‖ = max ‖p.l‖ ‖p.r‖ := by
  exact max_max_max_comm ..

lemma dm_gauge_le [Params] [FarApart] (p : Dot X) : dm gauge p ≤ ‖p‖ :=
  (dm_mono gauge_le _).trans (dm_one _).le

lemma dm_of_gap [IsUltrametricDist X] {x y : Dot X} {d A}
    (h : dm d (x - y) ≤ A) (g : dm d y ≤ A) : dm d x ≤ A := by
  rw [← sub_add_cancel x y]
  exact dm_add_le h g

variable [Params] {x y : Dot X}

namespace Shift

lemma self (h : ‖x.vel‖ ≤ stipend) : Shift x x :=
  ⟨by simpa only [sub_self, norm_zero] using ε_pos.le, h⟩

lemma val (h : Shift x y) : ‖x.val - y.val‖ ≤ ε :=
  (norm_fst_le _).trans h.gap

lemma vel (h : Shift x y) : ‖x.vel - y.vel‖ ≤ ε :=
  (norm_snd_le _).trans h.gap

lemma pair {x' y' : Dot Y} (h : Shift x y) (g : Shift x' y') :
    Shift ⦗x, x'⦘ ⦗y, y'⦘ :=
  ⟨(dot_norm _).le.trans (max_le h.gap g.gap), max_le h.fee g.fee⟩

lemma l {p q : Dot (X × Y)} (h : Shift p q) : Shift p.l q.l :=
  ⟨le_of_max_le_left ((dot_norm _).ge.trans h.gap), (norm_fst_le q.vel).trans h.fee⟩

lemma r {p q : Dot (X × Y)} (h : Shift p q) : Shift p.r q.r :=
  ⟨le_of_max_le_right ((dot_norm _).ge.trans h.gap), (norm_snd_le q.vel).trans h.fee⟩

variable [FarApart]

lemma near (h : Shift x y) : dm gauge (x - y) ≤ ε :=
  (dm_gauge_le _).trans h.gap

end Shift
end

section
variable [Scale]

lemma Shift.run [Params] [FarApart] {A B : VS} {f : A ⇝ B} {x y : Dot A.X} (h : Shift x y)
    (hf : f.Reg stipend) (hy : f.Ok y.val) :
    ‖f.run x - f.run y‖ ≤ dust := by
  have d := h.val.trans (show ε ≤ stipend⁻¹ by trop [])
  exact (hf.run_lip (v := x.vel) (u := y.vel) hy d).trans (by trop [h.val, h.vel, h.fee])

/-! ## Lanes -/

variable {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀] {s : Set Z}

section
variable {ι : RepresentativeSequence Type} [∀ i, Fintype (ι i)] {E : RepresentativeSequence Type}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  (x y : Dot (ColArray ι E)) (j : Ultra ι)

lemma dm_dget [Params] : dm gauge (dget x j) ≤ dm gauge x :=
  max_le_max (norm_cget_le ..)
    (mul_le_mul_of_nonneg_left (norm_cget_le ..) gauge_pos.le)

end

/-! ## Dual scaling -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma dscale_smul (c : Dot 𝓡) (u : 𝓡) (x : Dot E) :
    dscale c (u • x) = u • dscale c x :=
  (Action.scale c LinearMap.id).run.map_smul u x

lemma dscale_one (x : Dot E) :
    dscale ((1 : 𝓡), 0) x = x := by
  simp [dscale, Dot.val, Dot.vel]

lemma dscale_sub_sub (c d : Dot 𝓡) (x y : Dot E) :
    dscale c x - dscale d y = dscale c (x - y) + dscale (c - d) y := by
  apply Prod.ext <;> simp only [dscale, Dot.val, Dot.vel, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add, smul_sub, sub_smul] <;> abel

lemma ni_dscale {E₀} [Model E E₀] [ModelVectorSpace E E₀] {c : Z → Dot 𝓡} {x : Z → Dot E}
    (hc : NearlyInternalOn c s) (hx : NearlyInternalOn x s) :
      NearlyInternalOn (fun z => dscale (c z) (x z)) s := by
  unfold dscale Dot.val Dot.vel
  fun_prop

variable [IsUltrametricDist E]

lemma dm_dscale_le {d A B} (hd : 0 < d) {c : Dot 𝓡} {x : Dot E}
    (hc : dm d c ≤ A) (hx : dm d x ≤ B) : dm d (dscale c x) ≤ A * B := by
  rw [dm_le_iff hd] at *
  have h := (norm_nonneg _).trans hc.1
  refine ⟨(norm_smul ..).le.trans (mul_le_mul hc.1 hx.1 (norm_nonneg _) h), ?_⟩
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [norm_smul, mul_div_assoc]
    exact mul_le_mul hc.1 hx.2 (norm_nonneg _) h
  · rw [norm_smul, mul_div_right_comm]
    exact mul_le_mul hc.2 hx.1 (norm_nonneg _) (div_nonneg h hd.le)

/-- A shift through dual multiplication (for playback and the weather notch). -/
lemma dscale_shift [Params] [FarApart] {c c₀ : Dot 𝓡} {x x₀ : Dot E}
    (bc : dm gauge c₀ ≤ stipend) (bx : dm gauge x₀ ≤ stipend)
    (hc : dm gauge (c - c₀) ≤ Q 1 * dust) (hx : dm gauge (x - x₀) ≤ dust) :
    dm gauge (dscale c x - dscale c₀ x₀) ≤ blur := by
  have h := dm_of_gap (hc.trans (by trop [])) bc
  rw [dscale_sub_sub]
  exact dm_add_le ((dm_dscale_le gauge_pos h hx).trans (by trop []))
    ((dm_dscale_le gauge_pos hc bx).trans (by trop []))

/-- Test a reader fee on unit-price packets. -/
lemma Lens.fee [Params] {L : Reader} (h : Lens L) {d A} (hd : 0 < d)
    (hf : ∀ X, Lit X → Price d X 1 → dm d (L X) ≤ A) : Fee d L A := by
  intro X B hx hb
  rcases hb.nonneg.eq_or_lt with rfl | hB
  · rw [hb.eq_zero hd hx, h.map_zero, dm_zero, mul_zero]
  obtain ⟨c, hc⟩ : ∃ c : 𝓡, ‖c‖ = B⁻¹ :=
    ⟨_, (norm_cpowN _).trans (Real.exp_log (by positivity))⟩
  rw [← div_le_iff₀ hB, div_eq_inv_mul, ← hc, ← dm_smul, ← h.smul hx]
  exact hf _ (hx.smul c) ((hb.smul c).mono (by rw [hc, inv_mul_cancel₀ hB.ne']))

end

/-! ## Microphones -/

wvariable Width

variable {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀] {s : Set Z}

section

abbrev Lane := Ultra (Idx .mic)

/-- Microphone transfer parameters, ending in the array of `d_r`. -/
abbrev Disc := Fog ×ₚ Fax ×ₚ Fax ×ₚ Mic

abbrev Roll := Batch .accept .mic

def copy (x : Dot (Parcel .accept)) : Dot Roll.X := tile (fun _ => x)

lemma copy_get (x) (i) : dget (copy x) i = x := dget_tile (NearlyInternalOn.const x) i

lemma copy_dm (x) : dm gauge (copy x) ≤ dm gauge x := by
  rw [dm_le_iff gauge_pos]
  constructor
  · exact ColArray.norm_le_iff.mpr fun i => by
      change ‖(dget (copy x) i).1‖ ≤ _
      rw [copy_get]
      exact norm_fst_le_dm ..
  · exact ColArray.norm_le_iff.mpr fun i => by
      change ‖(dget (copy x) i).2‖ ≤ _
      rw [copy_get]
      exact ((dm_le_iff gauge_pos).mp le_rfl).2

lemma ni_copy {x : Z → _} (hx : NearlyInternalOn x s) : NearlyInternalOn (fun z => copy (x z)) s :=
  niOn_tile (f := fun z _ => x z) (hx.comp NearlyInternalOn.id.fst fun _ h => h.1)

abbrev percent : 𝓡 := 1 / 100

omit [Params] [Width] in
lemma percent_norm : ‖percent‖ = 1 := by simp [percent]

omit [Params] in
lemma balance_lane (d y : Dot Mic.X) (i) :
    dget (balance d y) i = percent • dscale (dget d i) (dget y i) := by
  simp only [balance, dget, dscale, Dot.val, Dot.vel, ControllerOperation.hear, cget_add, cget_smul,
    cget_chad, Prod.smul_mk, smul_add, percent]

variable {w v : Dot Disc.X}

def trim (w : Dot Disc.X) (i : Lane) := dget w.r.r.r i
def feed (w : Dot Disc.X) (x : Dot Roll.X) := ⦗w.l, w.r.l, w.r.r.l, x⦘

abbrev feedFee (w : Dot Disc.X) := fun t =>
  FogFee t w.vel.1 ∧ ProxyFee t w.vel.2.1 ∧ ProxyFee t w.vel.2.2.1

abbrev SafeDisc (w : Dot Disc.X) :=
  MutedFog w.val.1 ∧ Faint w.val.2.1 ∧ Faint w.val.2.2.1

variable [Gates]

def sound (w : Dot Disc.X) (x : Dot Roll.X) := (Gates.read .late .mic).run (feed w x)

/-- Through balanced mic reading, from the arrived packet array. -/
def playDisc (w : Dot Disc.X) (x : Dot Roll.X) := balance w.r.r.r (sound w x)

/-- Reader at arrival, as a functional on fields: wrap one column,
copy to the array, read and listen on one lane. -/
def head (w : Dot Disc.X) (i : Lane) : Reader :=
  fun X => dget (playDisc w (copy (ChronologicalExpansion.issue _ X))) i

lemma disc_lane (x : Dot Roll.X) (i) :
    dget (playDisc w x) i = percent • dscale (trim w i) (dget (sound w x) i) :=
  balance_lane _ _ _

lemma match_head (h : w.val = v.val) (i : Lane) :
    Match (head w i) (head v i) := by
  intro X Y _ _ e
  -- The value of the through reading depends only on nominal data.
  change cget (ControllerOperation.hear _ w.val.2.2.2 ((Gates.read .late .mic).out
    (w.val.1, w.val.2.1, w.val.2.2.1, ColArray.ofFn (fun _ => wrap _ (stem X))))) i = _
  rw [h, e]
  rfl

/-- Safe and sharp on microphone input of cost 1 (value *and* first variation). -/
structure Capped (w : Dot Disc.X) : Prop where
  safe : SafeDisc w
  dial : dm gauge w.r.r.r ≤ 1
  unit : ∀ x : Dot Roll.X, dm gauge x ≤ 1 → dm gauge (sound w x) ≤ Q 1

/-! ### Reader laws -/

variable [Legacy]

lemma SafeDisc.reading (h : SafeDisc w) : Reading .accept .mic (sound w) (feedFee w) :=
  Legacy.read (a := .late) .mic (w := w.l) (g := w.r.l) (h := w.r.r.l)
    h.1 h.2.1 h.2.2

lemma Capped.lens (h : Capped w) i : Lens (head w i) := by
  obtain ⟨m, hm, -⟩ := h.safe.reading.lane i
  let a := m.chain (Action.scale (trim w i) (percent • LinearMap.id))
  have read X : head w i X = a.run (ChronologicalExpansion.issue _ X) := by
    erw [head, disc_lane, hm, copy_get, ← dscale_smul, Action.chain_run]
    rfl
  constructor
  · intro X Y hx hy
    rw [read, read, read, hx.issue_add hy, map_add]
  · intro X hx c
    rw [read, read, hx.issue_smul, map_smul]
  · intro X hx
    rw [read, read]
    change ((a (wrap _ 0)).1, _ + (a (wrap _ 0)).2) = _
    rw [wrap_zero, map_zero, Prod.snd_zero, add_zero]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Lane formula for the actual arrival array. -/
lemma Capped.lane (h : Capped w) (x : Dot Roll.X) (i : Lane) (hx : Journal (dget x i)) :
    head w i (publish (dget x i)) = dget (playDisc w x) i := by
  obtain ⟨m, hm, -⟩ := h.safe.reading.lane i
  rw [head, disc_lane, disc_lane, hm, hm, copy_get, hx.issue_publish]

set_option backward.isDefEq.respectTransparency false in
lemma ni_head {w : Z → Dot Disc.X} {i : Z → Lane} {X : Z → Flame} (hw : NearlyInternalOn w s)
    (hw' : ∀ z ∈ s, Capped (w z)) (hi : NearlyInternalOn i s) (hx : Lantern X s) :
    NearlyInternalOn (fun z => head (w z) (i z) (X z)) s := by
  simp only [head, disc_lane]
  have hc := ni_copy (hx.ni_issue .accept)
  have hf := Asymptotic.NIOn.playPair (Asymptotic.NIOn.playL hw) (Asymptotic.NIOn.playPair
    (Asymptotic.NIOn.playL (Asymptotic.NIOn.playR hw)) (Asymptotic.NIOn.playPair
    (Asymptotic.NIOn.playL (Asymptotic.NIOn.playR (Asymptotic.NIOn.playR hw))) hc))
  have hs := (Legacy.ni .late .mic).comp hf
    (fun z hz => (hw' z hz).safe)
  have ht := ni_dget (Asymptotic.NIOn.playR (Asymptotic.NIOn.playR (Asymptotic.NIOn.playR hw))) hi
  exact without_expected_type
    (NearlyInternalOn.const percent).smul (ni_dscale ht (ni_dget hs hi))

/-! ### Sharp fees -/

omit [Legacy] in
lemma Capped.trim_fee (h : Capped w) i : dm gauge (trim w i) ≤ 1 :=
  (dm_dget ..).trans h.dial

lemma Capped.fee (h : Capped w) i : Fee gauge (head w i) (Q 1) :=
  (h.lens i).fee gauge_pos fun X hx hp => by
    erw [head, disc_lane, dm_smul, percent_norm, one_mul]
    have hs := h.unit _ ((copy_dm _).trans ((hx.dm_issue_le _ gauge_pos).mpr hp))
    exact (dm_dscale_le gauge_pos (h.trim_fee i) ((dm_dget ..).trans hs)).trans (one_mul _).le

variable [FarApart]

lemma SafeDisc.capped (h : SafeDisc w) {t} (ht : 0 ≤ t) (ht' : t ≤ 1 / gauge)
    (hf : feedFee w t) (hd : dm gauge w.r.r.r ≤ 1) : Capped w := by
  refine ⟨h, hd, fun x hx => ?_⟩
  obtain ⟨a, b⟩ := (dm_le_iff gauge_pos).mp hx
  have a' := (Pkt.viewAll_le x.val 0).trans a
  have b' := (Pkt.viewAll_le x.vel 0).trans b
  exact (dm_le_iff gauge_pos).mpr ⟨(h.reading.see x).trans (by trop [a']),
    (h.reading.vary ht hf x).trans (by trop [b', ht', ht, a'])⟩

/-! ### Fee for the shift of reader -/

variable [CapsuleExposure.Regular] [Bid]

omit [Legacy] in
lemma Shift.sound (h : Shift w v) (hv : SafeDisc v) {x : Dot Roll.X}
    (hx : dm gauge x ≤ 1) :
    dm gauge (sound w x - sound v x) ≤ dust := by
  obtain ⟨a, b⟩ := (dm_le_iff gauge_pos).mp hx
  have hf : Shift (feed w x) (feed v x) :=
    h.l.pair (h.r.l.pair (h.r.r.l.pair (.self (b.trans (by trop [])))))
  have hy : (Gates.read .late .mic).Ok (feed v x).val :=
    Bid.read.mpr ⟨hv.1, hv.2.1, hv.2.2, a.trans (by trop [])⟩
  have K := Regular.read .late .mic
  exact (dm_gauge_le _).trans (hf.run (K.reg.mono (by trop [])) hy)

omit [Legacy] in
lemma Shift.capped (h : Shift w v) (hw : SafeDisc w) (hv : Capped v) : Capped w where
  safe := hw
  dial := dm_of_gap (h.r.r.r.near.trans (by trop [])) hv.dial
  unit x hx := dm_of_gap ((h.sound hv.safe hx).trans (by trop [])) (hv.unit x hx)

set_option backward.isDefEq.respectTransparency false in
lemma Shift.head_fee (h : Shift w v) (hw : Capped w) (hv : Capped v) (i : Lane) :
    Fee gauge (head w i - head v i) blur := by
  refine ((hw.lens i).minus (hv.lens i)).fee gauge_pos fun X hx hp => ?_
  have hu := (copy_dm _).trans ((hx.dm_issue_le _ gauge_pos).mpr hp)
  rw [Pi.sub_apply, head, head, disc_lane, disc_lane, ← smul_sub, dm_smul, percent_norm, one_mul]
  refine dscale_shift ((hv.trim_fee i).trans stipend_one)
    (((dm_dget ..).trans (hv.unit _ hu)).trans (by trop [])) ?_ ?_
  · rw [trim, trim, ← dget_sub]
    exact ((dm_dget ..).trans h.r.r.r.near).trans (by trop [])
  · rw [← dget_sub]
    exact (dm_dget ..).trans (h.sound hv.safe hu)

end

/-! ## Rig -/

/-- Which of the two legs that meet at the aperture seam. -/
abbrev hop : Bool → Leg
  | false => .sail
  | true => .issue

omit [Params] [Scale] [Width] in
lemma rides_hop {k : Crew} (r : k.Side) (b) : rides (hop b) k := by
  cases b <;> exact r

variable {l : Leg} {k : Crew}

def motor [Gimbal] (r : rides l k) (x : Dot (Air l).X) (j : Ultra (Idx k)) :=
  (drive l (uport r j)).run x

/-- Air packet admission for an individual crew. -/
structure Tempered [Express] [Fleet] [Gimbal] (r : rides l k) (x : Dot (Air l).X) : Prop where
  gate : Gate l x.val
  mild : ∀ j, Mild l (motor r x j) gauge mildness

/-! ## One leg -/

/-- Drive for the sharp passenger calculus. -/
def drum [Gimbal] (r : rides l k) (x : Dot (Air l).X) j := flue (motor r x j)

/-- Game packet at end of leg. -/
def carry [Express] [Fleet] (x : Dot (Air l).X) (z : Dot (Batch (embarks l) k).X) :=
  (CascadeTransport.ride l k).run ⦗x, z⦘

/-- Game packet during leg. -/
def watchAt [Gimbal] (x : Dot (Air l).X) (z : Dot (Batch (embarks l) k).X) j (t : Hyper ℝ) :=
  see t (dget ((track l k).run ⦗x, z⦘) j)

lemma gain_one (hl : l ≠ .toMain) (x : Dot (Air l).X) : CascadeTransport.gain x = (1, 0) := by
  cases l
  case toMain => contradiction
  all_goals rfl

section
omit [Params] [Width]

lemma sail_start : fixed Leg.sail.start = board := by
  change fixedHom 0.055 = 0.055
  norm_num [map_ofNat]

lemma sail_stop : fixed Leg.sail.stop = seam := by
  change fixedHom 0.130 = 0.130
  norm_num [map_ofNat]

lemma issue_start : fixed Leg.issue.start = seam := sail_stop

lemma issue_stop : fixed Leg.issue.stop = 1 := fixed_one

lemma hop_leg (b) : ChronologicalExpansion.leg (hop b) = leg b := by
  cases b
  · exact congrArg₂ Icc sail_start sail_stop
  · exact congrArg₂ Icc issue_start issue_stop

end

section
variable [Gimbal]

section
variable {r : rides l k} {x y : Dot (Air l).X}

lemma drum_same (r : rides l k) (h : x.val = y.val) (j) {I} :
    Same (drum r x j) (drum r y j) I := by
  have e : (motor r x j).val = (motor r y j).val :=
    congrArg (drive l _).out h
  exact ⟨fun _ _ _ _ _ _ => by
      simp only [stem, drum, flue_drift]
      rw [show (motor r x j).1 = _ from e],
    fun _ _ _ _ => by
      simp only [drum, flue_covar]
      rw [show (motor r x j).1 = _ from e]⟩

variable [Express] [Fleet]

lemma Tempered.steady [Adapter] (h : Tempered r x) j :
    (drum r x j).Steady gauge mildness (ChronologicalExpansion.leg l) :=
  (h.mild j).steady

variable [Wet] [GimbalLaw]

lemma Shift.motor [FarApart] (h : Shift x y) (r : rides l k)
    (hy : Gate l y.val) j :
    dm gauge (motor r x j - motor r y j) ≤ blur := by
  have K := GimbalLaw.law l
  exact (dm_gauge_le _).trans
    ((h.run ((K.drive_reg _).mono (by trop [])) ((K.drive_ok _ _).mpr hy)).trans dust_le)

lemma Shift.drum [FarApart] (h : Shift x y) (hy : Tempered r y) j {I} :
    (drum r x j).Near (drum r y j) gauge blur I :=
  flue_near_of_dm gauge_pos (h.motor r hy.gate j)

variable [Adapter]

lemma drum_bank {x : Z → Dot (Air l).X} {j : Z → Ultra (Idx k)}
    (h : ∀ z ∈ s, Tempered r (x z)) (hx : NearlyInternalOn x s) (hj : NearlyInternalOn j s) :
    Flue.Bank (fun z => drum r (x z) (j z)) gauge mildness
      (fun _ => ChronologicalExpansion.leg l) s := by
  apply flue_bank _ (fun z hz => (h z hz).mild _)
  have hp : NearlyInternal (uport r) := Ultra.ni_map _
  exact without_expected_type
    (GimbalLaw.law l).drive_ni.comp (hx.prod (hp.after hj)) (fun z hz => (h z hz).gate)

end

variable [Express] [Fleet]

/-- The packet is a journal of the displayed field. -/
def Of {d} (z : Dot (Parcel d)) (X : Flame) : Prop :=
  Journal z ∧ publish z = X

section
variable {r : rides l k} {x : Dot (Air l).X}
variable [Wet] [GimbalLaw] [Adapter] {z} {j} {X}

lemma Tempered.watch (h : Tempered r x) (hz : Of (dget z j) X)
    {t} (ht : t ∈ watch l) :
    Of (watchAt x z j t)
      ((drum r x j).run (fixed l.start) t.col X) := by
  obtain ⟨hz, rfl⟩ := hz
  exact (h.mild j).delivery ((GimbalLaw.law l).stamp r ⦗x, z⦘ h.gate j) hz ht

lemma Tempered.carry (h : Tempered r x) (hz : Of (dget z j) X) (hl : l ≠ .toMain) :
    Of (dget (carry x z) j)
      ((drum r x j).run (fixed l.start) (fixed l.stop) X) := by
  rw [Deletion.carry, (GimbalLaw.law l).lands ⦗x, z⦘ j, gain_one hl, dscale_one]
  have H := h.watch hz watch_stop
  rw [Hyper.col_std] at H
  exact H

end

end

/-! ## Spooling -/

/-- Spool data: two legs' air; departure array.
Decoupled from the question how the packet was minted
or whether the air was emitted by that packet. -/
abbrev Spool (k : Crew) := Air .sail ×ₚ Air .issue ×ₚ Batch .send k

def winds (x : Dot (Spool k).X) : (b : Bool) → Dot (Air (hop b)).X
  | false => x.l
  | true => x.r.l

def parcel (x : Dot (Spool k).X) (j : Ultra (Idx k)) :=
  dget x.r.r j

def fuels [Gimbal] (r : k.Side) (x : Dot (Spool k).X) (j : Ultra (Idx k)) : Fuel :=
  fun b => drum (rides_hop r b) (winds x b) j

/-- One column in a spool → through sharp ferry. -/
def ferry [Gimbal] (r : k.Side) (x : Dot (Spool k).X) (j : Ultra (Idx k)) : Ferry where
  fuel := fuels r x j
  start := publish (parcel x j)

/-- Spool with required air and packets for sharp passenger calculus. -/
structure Packed [Express] [Fleet] [Gimbal] (r : k.Side) (x : Dot (Spool k).X) : Prop where
  air : ∀ b, Tempered (rides_hop r b) (winds x b)
  journal : ∀ j, Journal (parcel x j)
  price : dm gauge x.r.r ≤ Q 1

/-- Modified spool with the near emission deleted in the aperture. -/
def mute (x : Dot (Spool k).X) : Dot (Spool k).X :=
  ⦗silence _ x.l, silence _ x.r.l, x.r.r⦘

omit [Params] [Scale] [Width] in
lemma mic_side : Crew.Side .mic := trivial

omit [Params] [Scale] [Width] in
lemma sign_side : Crew.Side .sign := trivial

section
variable [Express] [Fleet] [Gimbal]

/-- Packet array entering the leg. -/
def cargo (x : Dot (Spool k).X) : (b : Bool) → Dot (Batch (embarks (hop b)) k).X
  | false => x.r.r
  | true => carry (l := .sail) (k := k) x.l x.r.r

/-- Issued packet array. -/
def consign (x : Dot (Spool k).X) := carry (winds x true) (cargo x true)

section
variable {r : k.Side} {x y : Dot (Spool k).X}

omit [Express] [Fleet] in
lemma same_ferry (r : k.Side) (h : x.val = y.val) j : (ferry r x j).Same (ferry r y j) where
  same b := drum_same (rides_hop r b) (x := winds x b) (y := winds y b) (by
    cases b
    · exact without_expected_type congrArg Prod.fst h
    · exact without_expected_type congrArg Prod.fst (congrArg Prod.snd h)) j
  stem := congrArg (fun a : (Spool k).X => printField (d := .send) (cget a.2.2 j)) h

omit [Express] [Fleet] [Gimbal] in
lemma Shift.winds (h : Shift x y) (b) : Shift (winds x b) (winds y b) := by
  cases b
  · exact h.l
  · exact h.r.l

lemma Packed.fare (h : Packed r x) j :
    dm gauge (parcel x j) ≤ Q 1 :=
  (dm_dget ..).trans h.price

lemma Shift.ferry [FarApart] [Wet] [GimbalLaw] (h : Shift x y)
    (hx : Packed r x) (hy : Packed r y) j :
    (ferry r x j).Near (ferry r y j) gauge (Q 1) blur where
  near b := (h.winds b).drum (hy.air b) j
  gap := by
    change Price gauge (publish (parcel x j) - publish (parcel y j)) _
    rw [← publish_sub, ((hx.journal j).sub (hy.journal j)).price_iff gauge_pos]
    rw [parcel, parcel, ← dget_sub]
    exact (((dm_dget ..).trans h.r.r.near).trans ε_blur).trans
      (le_mul_of_one_le_right blur_pos.le reserve_one)

variable [Adapter]

lemma Packed.ok (h : Packed r x) j :
    (ferry r x j).OK gauge mildness (Q 1) where
  steady b := by rw [← hop_leg]; exact (h.air b).steady j
  wick := (h.journal j).lit
  charge := ((h.journal j).price_iff gauge_pos).mpr (h.fare j)

lemma Packed.board (h : Packed r x) j :
    Of (dget (cargo x false) j) ((ferry r x j).wave board) :=
  ⟨h.journal j, ((h.ok j).steady.self board_mem (h.ok j).wick).symm⟩

lemma Packed.move (h : Packed r x) j b {t} (ht : t ∈ ChronologicalExpansion.leg (hop b)) :
    let s := fixed (hop b).start
    (ferry r x j).wave t =
      (drum (rides_hop r b) (winds x b) j).run s t ((ferry r x j).wave s) :=
  (h.ok j).move_on (b := b) ((hop_leg b).subset leg_start) ((hop_leg b).subset ht) ht.1

variable [Wet] [GimbalLaw]

lemma Packed.seam (h : Packed r x) j :
    Of (dget (cargo x true) j) ((ferry r x j).wave seam) := by
  rw [← sail_stop, h.move j false leg_stop]
  exact (h.air false).carry
    (z := cargo x false) (by rw [sail_start]; exact h.board j) (by decide)

lemma Packed.load (h : Packed r x) j b :
    Of (dget (cargo x b) j) ((ferry r x j).wave (fixed (hop b).start)) := by
  cases b
  · rw [sail_start]; exact h.board j
  · rw [issue_start]; exact h.seam j

lemma Packed.consign (h : Packed r x) j :
    Of (dget (consign x) j) ((ferry r x j).wave 1) := by
  rw [← issue_stop, h.move j true leg_stop]
  exact (h.air true).carry (h.load j true) (by decide)

/-- Exact passenger throughout. -/
lemma Packed.wave (h : Packed r x) j b {t} (ht : t ∈ watch (hop b)) :
    Of (watchAt (winds x b) (cargo x b) j t) ((ferry r x j).wave t.col) := by
  rw [h.move j b (watch_leg ht)]
  exact (h.air b).watch (h.load j b) ht

lemma ferries {x : Z → Dot (Spool k).X} {j : Z → Ultra (Idx k)}
    (h : ∀ z ∈ s, Packed r (x z)) (hx : NearlyInternalOn x s) (hj : NearlyInternalOn j s) :
    Ferries (fun z => ferry r (x z) (j z)) gauge mildness (Q 1) s where
  bank b := by
    rw [← hop_leg]
    have hw : NearlyInternalOn (fun z => winds (x z) b) s := by
      cases b
      · exact Asymptotic.NIOn.playL hx
      · exact Asymptotic.NIOn.playL (Asymptotic.NIOn.playR hx)
    exact drum_bank (fun z hz => (h z hz).air b) hw hj
  start := Lantern.publish (ni_dget (Asymptotic.NIOn.playR (Asymptotic.NIOn.playR hx)) hj)
    (fun z hz => (h z hz).journal _)
    (B := max (Q 1) (Q 1 / gauge)) fun z hz => by
      obtain ⟨a, b⟩ := (dm_le_iff gauge_pos).mp ((h z hz).fare (j z))
      exact max_le_max a b
  charge z hz := ((h z hz).ok _).charge

end

end

/-! ## Pickup and playback -/

/-- Pickup data: air for arrival; microphone parameters. -/
abbrev Pickup := Air .arrive ×ₚ Disc

omit [Params] [Scale] [Width] in
lemma last_ride : rides .arrive .mic := trivial

/-- Pickup with sharp prices. -/
structure Welcoming [Express] [Fleet] [Gimbal] [Gates] (y : Dot Pickup.X) : Prop where
  air : Tempered last_ride y.l
  disc : Capped y.r

/-- Passive transport from issue to arrival. -/
def last [Gimbal] (y : Dot Pickup.X) i :=
  (drum last_ride y.l i).run (fixed Leg.arrive.start) (fixed Leg.arrive.stop)

/-- Spool and pickup → ferry and reader, for one column. -/
def receive [Gimbal] [Gates] (x : Dot (Spool .mic).X) (y : Dot Pickup.X)
    (i : Ultra (Idx .mic)) : Receiver where
  toFerry := ferry mic_side x i
  finish := head y.r i ∘ last y i

variable [Express] [Fleet] [Gimbal]

variable {x x' : Dot (Spool .mic).X} {y y' : Dot Pickup.X}

def accept (x : Dot (Spool .mic).X) (y : Dot Pickup.X) : Dot Roll.X :=
  carry (l := .arrive) (k := .mic) y.l (consign x)

variable [Gates]

/-- Playback: balanced mic reading from a spool through pickup. -/
def receipt (x : Dot (Spool .mic).X) (y : Dot Pickup.X) :=
  playDisc y.r (accept x y)

variable [Adapter]

lemma Welcoming.total (h : Welcoming y) i : TollPass (last y i) gauge mildness :=
  tollPass (h.air.steady i) leg_start leg_stop (leg_le _)

lemma same_receive (h : x.val = x'.val) (g : y.val = y'.val)
    (hy : Welcoming y) (hy' : Welcoming y') i :
    (receive x y i).Same (receive x' y' i) := by
  refine ⟨same_ferry _ h i, ?_⟩
  intro X Y hx hz he
  have he' : stem (last y i X) = stem (last y' i Y) :=
    (drum_same _ (without_expected_type congrArg Prod.fst g) i).run
      (hy.air.steady i) (hy'.air.steady i) leg_start leg_stop (leg_le _) hx hz he
  exact match_head (w := y.r) (v := y'.r) (without_expected_type congrArg Prod.snd g) i
    ((hy.total i).torch.lit hx) ((hy'.total i).torch.lit hz) he'

variable [Legacy]

lemma Welcoming.finish_close (hy : Welcoming y) (x) i :
    Fee gauge ((receive x y i).finish - head y.r i) (Q 1 * mildness) :=
  have t := hy.total i
  without_expected_type fee_comp_close (hy.disc.lens i) (hy.disc.fee i) t.torch Torch.id t.close

/-- Whole backward reader close to the arrival head. -/
lemma receive_close (hy : Welcoming y) (x) (i) (hok : Ready (receive x y i))
    {t} (ht : t ∈ flight) :
    Fee gauge ((receive x y i).reader t - head y.r i) (Q 1 * mildness) :=
  fee_sub_trans (Receiver.OK.end_close hok ht) (hy.finish_close x i)

variable [Wet] [GimbalLaw]

set_option backward.isDefEq.respectTransparency false in
/-- Spool on aperture legs followed by pickup. The reading obtained
from the actual arrival array equals the conserved pairing. -/
lemma receipt_lane (hx : Packed mic_side x) (hy : Welcoming y) i :
    dget (receipt x y) i = (receive x y i).total := by
  have ha : Of (dget (accept x y) i) (last y i ((ferry mic_side x i).wave 1)) :=
    hy.air.carry (hx.consign i) (by decide)
  rw [receipt, ← hy.disc.lane _ i ha.1, ha.2]
  rfl

lemma receivers {x : Z → Dot (Spool .mic).X} {y : Z → Dot Pickup.X} {i : Z → Lane}
    (h : ∀ z ∈ s, Packed mic_side (x z)) (g : ∀ z ∈ s, Welcoming (y z))
    (hx : NearlyInternalOn x s) (hy : NearlyInternalOn y s) (hi : NearlyInternalOn i s) :
    Receivers (fun z => receive (x z) (y z) (i z)) gauge mildness (Q 1) s where
  toFerries := ferries h hx hi
  lens z hz := ((g z hz).disc.lens _).comp ((g z hz).total _).torch
  fee z hz :=
    have t := (g z hz).total (i z)
    ((g z hz).disc.fee _).comp_one t.torch t.watt
  finish := by
    intro _ _ _ X f T hf hf' hx
    have hy' := hy.comp hf hf'
    have hi' := hi.comp hf hf'
    have hu := drum_bank (fun z hz => (g _ (hf' hz)).air) (Asymptotic.NIOn.playL hy') hi'
    exact ni_head (Asymptotic.NIOn.playR hy') (fun _ hz => (g _ (hf' hz)).disc) hi'
      (hx.run hu (.const _) (.const _) fun _ _ => ⟨leg_start, leg_stop, leg_le _⟩)

lemma ready_receive (hx : Packed mic_side x) (hy : Welcoming y) i :
    Ready (receive x y i) :=
  (receivers (fun _ _ => hx) (fun _ _ => hy) (NearlyInternalOn.const x)
    (NearlyInternalOn.const y) .id).ok (mem_univ i)

variable [FarApart] [Bid] [CapsuleExposure.Regular]

set_option backward.isDefEq.respectTransparency false in
lemma close_receive (h : Shift x x') (g : Shift y y')
    (hx : Packed mic_side x) (hx' : Packed mic_side x')
    (hy : Welcoming y) (hy' : Welcoming y') i :
    Close (receive x y i) (receive x' y' i) := by
  refine ⟨h.ferry hx hx' i, ?_⟩
  have hc := g.r.head_fee hy.disc hy'.disc i
  have hn : Watt gauge (last y i - last y' i) blur :=
    tollCompare (hy.air.steady i) (hy'.air.steady i) (g.l.drum hy'.air i)
      leg_start leg_stop (leg_le _)
  exact without_expected_type fee_comp_sub (hy.disc.lens i) (hy.disc.fee i)
    (hc.mono (le_mul_of_one_le_left blur_pos.le reserve_one))
    (hy.total i).torch (hy'.total i).torch (hy'.total i).watt hn

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
