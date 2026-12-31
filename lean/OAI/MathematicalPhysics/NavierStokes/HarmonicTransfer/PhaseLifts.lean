module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Base
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Compact.Radial
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedMomentLocalization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Phase lifts

* Rates on fat atoms and lifts; promoting directions by joint interpolation.
* Sampling and calculus of the lift of a narrow packet.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Fat

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

section

def eφ : Pt := (0, 1)
def ey : Pt := (((0, 1), 0), 0)

abbrev dφ : Field →L[𝓒] Field := TrigonometricField.pd eφ
abbrev dq : Field →L[𝓒] Field := TrigonometricField.pd eqSpeed
abbrev dy : Field →L[𝓒] Field := TrigonometricField.pd ey

def dirs (r : ℝ) (x : Pt) : Set Pt :=
  {v | ‖t v‖ ≤ ‖sig‖⁻¹ ∧ ‖z v‖ ≤ zSpan (z x) / ‖B‖ ∧
    ‖v.1.1.2‖ ≤ r⁻¹ ∧ ‖v.1.2‖ ≤ ‖B‖⁻¹ ∧ ‖v.2‖ ≤ 1}

def Close (r : ℝ) (x y : Pt) : Prop :=
  ‖t y - t x‖ < ‖sig‖⁻¹ ∧ ‖z y - z x‖ < zSpan (z x) / ‖B‖ ∧
    ‖y.1.1.2 - x.1.1.2‖ < r⁻¹ ∧ ‖y.1.2 - x.1.2‖ < ‖B‖⁻¹ ∧ ‖y.2 - x.2‖ < 1

theorem okφ : fatTile.RateOK eφ (fun _ => 1) :=
  Tile.RateOK.right (ρ := fun _ => 1) ⟨fun _ _ => one_pos, fun _ _ =>
    ⟨1, by simp, fun _ _ => ⟨trivial, le_rfl⟩⟩, fun _ _ _ _ _ _ => le_rfl⟩

theorem okY {r : ℝ} (hr : 1 ≤ r) : fatTile.RateOK ey (fun _ => r) :=
  (rate_y hr).left.left

theorem okQ : fatTile.RateOK eqSpeed (fun _ => ‖B‖) :=
  rate_q_B.left

private theorem shift {a a' : 𝓡} (h : ‖a' - a‖ < zSpan a) : zSpan a' = zSpan a := by
  rw [zSpan, zSpan, Compact.Shell.size (h.trans_le (min_le_right ..))]

private theorem stable (x : Pt) {v : Pt} (hv : v ∈ fatTile.cap) {s : 𝓡} (hs : ‖s‖ < 1) :
    zSpan (z (x + s • v)) = zSpan (z x) :=
  shift (((Panel.step_z_cap x hv hs.le).trans_lt (by tfast)).trans_le (one_le_zSpan _))

theorem okSpeed : fatTile.RateOK eqSpeed (fun x => zSpan (z x)) :=
  .variableRate (fun x _ => (rate_q (one_le_zSpan (z x))).left)
    (fun _ _ _ _ _ => by rw [map_add, map_smul, show z eqSpeed = 0 from rfl, smul_zero, add_zero])
    (fun x _ _ hv _ ht => (stable x hv ht).le)

theorem okAxial : fatTile.RateOK ez (fun x => ‖B‖ / zSpan (z x)) := by
  refine .variableRate (fun _ _ => Panel.rate_z (div_pos Zone.bp' (zSpan_pos _))) ?_
    (fun x _ _ hv _ ht => by rw [stable x hv ht])
  intro x _ s hs _
  rw [inv_div] at hs
  rw [shift (a := z x)]
  simpa using hs.trans_lt (div_lt_self (zSpan_pos _) Zone.bp)

open TrigonometricField

variable {F : Field} {x y : Pt} {r A : ℝ}

theorem Close.self (hr : 0 < r) (x) : Close r x x := by
  simp only [Close, sub_self, norm_zero, inv_pos]
  exact ⟨by tfast, div_pos (zSpan_pos _) Zone.bp', hr, Zone.bp', zero_lt_one⟩

theorem Close.span (h : Close r x y) : zSpan (z y) = zSpan (z x) :=
  shift (h.2.1.trans (div_lt_self (zSpan_pos _) Zone.bp))

private def Tiny (r : ℝ) (x v : Pt) : Prop :=
  ‖t v‖ < ‖sig‖⁻¹ ∧ ‖z v‖ < zSpan (z x) / ‖B‖ ∧
    ‖v.1.1.2‖ < r⁻¹ ∧ ‖v.1.2‖ < ‖B‖⁻¹ ∧ ‖v.2‖ < 1

private theorem Close.add (h : Close r x y) {v} (hv : Tiny r x v) : Close r x (y+v) := by
  have H {a b c : 𝓡} {r} (hab : ‖a-b‖ < r) (hc : ‖c‖ < r) : ‖a+c-b‖ < r := by
    rw [add_sub_right_comm]
    exact um_add_lt hab hc
  exact ⟨H h.1 hv.1, H h.2.1 hv.2.1, H h.2.2.1 hv.2.2.1, H h.2.2.2.1 hv.2.2.2.1,
    H h.2.2.2.2 hv.2.2.2.2⟩

theorem point_eq (v : Pt) :
    v = t v • et + z v • ez + v.1.1.2 • ey + v.1.2 • eqSpeed + v.2 • eφ := by
  ext <;> simp [et_base, ez_base, et_prod, ez_prod, t_prod, t_base, z_prod, z_base, ey, eqSpeed, eφ]

theorem promote (hr : 1 ≤ r) (ht : Rate et (fun _ => ‖sig‖) F)
    (hz : Rate ez (fun x => ‖B‖ / zSpan (z x)) F)
    (hy : Rate ey (fun _ => r) F) (hq : Rate eqSpeed (fun _ => ‖B‖) F)
    (hφ : Rate eφ (fun _ => 1) F) (hx : x ∈ fatTile.dom)
    (h : ∀ y ∈ fatTile.dom, Close r x y → ‖F y‖ ≤ A) :
    JetBound (dirs r x) F x A := by
  let S := {y | y ∈ fatTile.dom ∧ Close r x y}
  have H {ρ e} {s : 𝓡} (ok : fatTile.RateOK e ρ) (hf : Rate e ρ F)
      (he : ∀ y, Close r x y → ρ y = ρ x) (hs : ‖s‖ ≤ (ρ x)⁻¹)
      (ht : ∀ t : 𝓡, ‖t‖ < (ρ x)⁻¹ → Tiny r x (t • e)) : SafeDir S F (s • e) :=
    SafeDir.rate ok hf (fun _ h => h.1) (fun _ h => by rwa [he _ h.2])
      (fun _ h _ ht' h' => ⟨h', h.2.add (ht _ (by rwa [he _ h.2] at ht'))⟩)
  have hp := one_pos.trans_le hr
  refine SafeDir.jet (S := S) (fun v hv => ?_) (fun _ hy => h _ hy.1 hy.2) hx ⟨hx, .self hp _⟩
  rw [point_eq v]
  refine .add (.add (.add (.add ?_ ?_) ?_) ?_) ?_
  case' refine_1 =>
    refine H (Panel.rate_tRate .narrow) ht (fun _ _ => rfl) hv.1 ?_
  case' refine_2 =>
    refine H okAxial hz (fun _ h => by rw [h.span]) (by simpa using hv.2.1) ?_
  case' refine_3 =>
    refine H (okY hr) hy (fun _ _ => rfl) hv.2.2.1 ?_
  case' refine_4 =>
    refine H okQ hq (fun _ _ => rfl) hv.2.2.2.1 ?_
  case' refine_5 =>
    refine H okφ hφ (fun _ _ => rfl) (by simpa using hv.2.2.2.2) ?_
  all_goals
    intro t ht'
    have hs : 0 < ‖sig‖ := by tfast
    have hz' := div_pos (zSpan_pos (z x)) Zone.bp'
    have hb := Zone.bp'
    simp only [Tiny, et_prod, et_base, ez_prod, ez_base, t_prod, t_base, z_prod, z_base,
      ey, eqSpeed, eφ, Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero,
      smul_zero, smul_eq_mul, mul_zero, mul_one, norm_zero, inv_pos, zero_lt_one,
      Width.tRate_narrow, inv_div, inv_one] at hz' ht' ⊢
    repeat' apply And.intro
    all_goals first | assumption | trivial

end

/-! ## Lifts -/

open Compact TrigonometricField

theorem winding_zero (n) (v : Coord) : winding n (v, 0) = 0 := mul_zero _

theorem pd_turn (n) (v : Coord) (f) :
    pd (v, 0) (turn n f) = turn n (pd v f) := by
  simp [turn, pd_modulate (winding_ok n), winding_zero, pd_fst]

theorem rate_turn (n) {v : Coord} {ρ} {f} (hf : Rate v ρ f) :
    Rate (v, 0) (ρ ∘ Prod.fst) (turn n f) := by
  obtain ⟨A, h⟩ := hf
  refine ⟨A, fun x hx k => ?_⟩
  rw [pdn_map (pd_turn n v), turn_apply _ _ hx, norm_mul, norm_wave, one_mul]
  exact h _ hx.1 k

theorem wave_Z {d} (hd : wave d = 1) (n : ℤ) : wave (n*d) = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, wave_add, ih, hd, mul_one]
  | pred n ih => rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, wave_add, ih,
      ← star_wave, hd, star_one, mul_one]

theorem lift_star (f) : Packet.lift (star f) = star (Packet.lift f) := by
  symm
  induction f using Pack.induction with
  | single i f =>
    rw [Pack.star_single, Packet.lift_single,
      Packet.lift_single, turnLift_eq, turnLift_eq, ← star_chirp]
    ext x hx
    rw [star_apply, turn_apply _ _ hx, turn_apply _ _ hx, Label.n_neg, Int.cast_neg, neg_mul,
      star_mul', star_wave, ← star_mul', star_apply]
  | add f g hf hg => rw [map_add, star_add, star_add, hf, hg, map_add]
  | closed => exact isClosed_eq Packet.lift.continuous.star (Packet.lift.continuous.comp continuous_star)

theorem lift_single_zero (f) : Packet.lift (Pack.single 0 f) = fst f := by
  rw [Packet.lift_single, turnLift_eq, chirp_zero, one_mul]
  ext x hx
  simp [turn_apply _ _ hx, fst_apply _ hx]

theorem lift_one : Packet.lift 1 = 1 := by
  simpa [Pack.single_zero_one] using lift_single_zero (1 : TrigonometricField qSlab)

theorem lift_periodic (f) : Periodic (Packet.lift f) := by
  intro x hx φ d hd
  rw [← (Packet.hasSum_lift_apply f ⟨hx, trivial⟩).tsum_eq,
    ← (Packet.hasSum_lift_apply f ⟨hx, trivial⟩).tsum_eq]
  simp only [mul_add, wave_add, wave_Z hd, mul_one]

private theorem via_turn {f : Qpkt} {v ρ} (ok : fatTile.RateOK v ρ)
    (h : ∀ i : Label, Rate v ρ (turn (Label.n i) (chirp i * f i))) :
    Rate v ρ (Packet.lift f) := by
  rw [← (Packet.hasSum_lift f).tsum_eq]
  exact tsum_induction Rate.zero (fun _ _ => Rate.add) (isClosed_rate ok) h

theorem lift_φ (f) : Rate eφ (fun _ => 1) (Packet.lift f) := by
  refine via_turn okφ fun i => Rate.modulate (Rate.of_pd_eq_zero (fun _ _ => zero_le_one) ?_)
    (winding_ok _) (fun _ _ => ?_)
  · exact pd_fst_eq_zero _ rfl
  · change ‖(_ : 𝓡) * 1‖ ≤ _
    rw [mul_one]
    exact IsUltrametricDist.norm_intCast_le_one ..

private theorem dy_chirp (i) : pd ((0, 1), 0) (chirp i) = 0 := by
  ext x hx
  have e := ((hasDerivAt_const x.1.2 x.1.1).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ x.2)
  refine ((chirp i).along e hx).unique
    ((hasDerivAt_const _ (wave (chirpArg i x))).congr_of_eventuallyEq ?_)
  filter_upwards [e.continuousAt (qSlab.isOpen.mem_nhds hx)] with y hy
  exact chirp_raw _ hy

theorem lift_y {f} {r : ℝ} (hr : 1 ≤ r)
    (hf : ∀ i, Rate ((0, 1), 0) (fun _ => r) ((f : Qpkt) i)) :
    Rate ey (fun _ => r) (Packet.lift f) :=
  via_turn (okY hr) fun i => rate_turn _
    ((Rate.of_pd_eq_zero (fun _ _ => zero_le_one.trans hr) (dy_chirp i)).mul (hf i))

theorem lift_dy (f) : Packet.lift (Packet.pd ((0, 1), 0) f) = dy (Packet.lift f) := by
  rw [← (Packet.hasSum_lift _).tsum_eq, ← ((Packet.hasSum_lift _).map dy dy.continuous).tsum_eq]
  apply tsum_congr
  intro i
  simp [dy, ey, turnLift_eq, pd_turn, pd_mul, dy_chirp]

private theorem x_small (a q) : xRate .narrow a q ≤ ‖B‖ / zSpan a := by
  refine (le_div_iff₀' (zSpan_pos _)).mpr ?_
  rw [zSpan, x_narrow]
  rcases le_total ‖a‖ ‖emissionTimescale‖ with h|h
  · rw [min_eq_right (max_le (by tfast) h), normal_pay _ h, radialRate, ite_eq_right (by simp)]
  · rw [min_eq_left (le_max_of_le_right h)]
    simpa [radialRate] using normal_far_pay .narrow h

private theorem q_small (a q) : qRate .narrow a q ≤ ‖B‖ := by
  rcases le_or_gt ‖a‖ ‖emissionTimescale‖ with h|h
  · rw [q_near _ h, x_pure h, phase_pay]
  · rw [q_far _ h, radialRate, ite_eq_right (by simp)]

theorem lift_z {f} (hf : CompactSym .narrow f) :
    Rate ez (fun x => ‖B‖ / zSpan (z x)) (Packet.lift f) :=
  via_turn okAxial fun i => rate_turn _
    ((hf i).x.mono (fun _ _ => (x_pos ..).le) (fun _ _ => x_small ..))

theorem lift_q {f} (hf : CompactSym .narrow f) :
    Rate eqSpeed (fun _ => ‖B‖) (Packet.lift f) :=
  via_turn okQ fun i => rate_turn _
    ((hf i).unchirp_q.mono (fun _ _ => (q_pos ..).le) (fun _ _ => q_small ..))

theorem lift_t {w f} (hf : CompactSym w f) :
    Rate et (fun _ => w.tRate) (Packet.lift f) :=
  via_turn (Panel.rate_tRate _) fun i => rate_turn _ (hf i).unchirp_t

theorem in_tune {f} (hf : CompactSym .narrow f)
    {x} (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) {i} (he : f i x ≠ 0) :
    ‖Label.k i * x.2 - Label.ω i‖ < 1 :=
  ((hf i).overlap hx he).trans_lt (max_lt (by tfast) (phase_small hz))

theorem active_of_coeff {f} (hf : CompactSym .narrow f)
    {x} (hx : x ∈ qSlab.dom) (hz : ‖B‖ < ‖z x‖) {i} (hi : i ≠ 0) (he : f i x ≠ 0) :
    (Label.pitch i).Active x.2 := by
  obtain ⟨_, hl⟩ := Line.exists_valid x.2
  obtain ⟨ha, _, rfl⟩ := (hl.fit_or_zero (norm_q hx) (in_tune hf hx hz he)).resolve_left hi
  exact ha

theorem lift_cov {f} (hf : CompactSym .narrow f) {x} (hx : x ∈ qSlab.dom)
    (hz : ‖B‖ < ‖z x‖) {l : Line} (hl : l.Valid x.2) (φ) {d} (hd : wave d = 1) :
    Packet.lift f (x, φ + l.m * d) = Packet.lift f (x, φ) := by
  rw [← (Packet.hasSum_lift_apply f ⟨hx, trivial⟩).tsum_eq,
    ← (Packet.hasSum_lift_apply f ⟨hx, trivial⟩).tsum_eq]
  apply tsum_congr
  intro i
  dsimp only
  obtain h|h := eq_or_ne (f i x) 0
  · simp [h]
  have hi := hl.fits (norm_q hx) (in_tune hf hx hz h)
  rw [mul_add, ← mul_assoc _ (l.m : 𝓡), hi.angle, wave_add, wave_Z hd, mul_one]

theorem lift_trivial {f : Qpkt} {x} (hx : x ∈ fatTile.dom)
    (h : ∀ i ≠ 0, f i x.1 = 0) : Packet.lift f x = f 0 x.1 := by
  rw [← (Packet.hasSum_lift_apply f hx).tsum_eq, tsum_eq_single 0]
  · simp [chirp_zero]
  · intro i hi; simp [h i hi]

theorem lift_inactive {f} (hf : CompactSym .narrow f) {x} (hx : x ∈ fatTile.dom)
    (hz : ‖B‖ < ‖z x‖) (hl : (0 : Line).Valid x.1.2) :
    Packet.lift f x = f 0 x.1 :=
  lift_trivial hx fun i hi => by
    by_contra h
    exact (((hl.fit_or_zero (norm_q hx.1) (in_tune hf hx.1 hz h)).resolve_left hi).1.ne_zero rfl)

theorem lift_far {f} (hf : CompactSym .narrow f) {x} (hx : x ∈ fatTile.dom)
    (hz : ‖emissionTimescale‖ < ‖z x‖) :
    Packet.lift f x = f 0 x.1 :=
  lift_trivial hx fun i hi => (hf i).far _ hx.1 hz (mt Label.k_eq_zero.mp hi)

theorem lift_sample {f} (hf : CompactSym .narrow f) {x} (hx : x ∈ physQ.dom)
    (hz : ‖B‖ < ‖z x‖) {l : Line} (hl : l.Valid x.2) :
    Packet.lift f (deckQ.base x, l.phase (t x) (z x) x.2 (deckQ.θ x) (deckQ.ψ x)) =
      deckQ.play f x := by
  have hm := deckQ.dom hx
  rw [← (Packet.hasSum_lift_apply f ⟨hm, trivial⟩).tsum_eq,
    ← (deckQ.hasSum_play_apply f hx).tsum_eq]
  apply tsum_congr
  intro i
  dsimp only
  obtain h|h := eq_or_ne (f i (deckQ.base x)) 0
  · simp [h]
  have hi := hl.fits (norm_q hm) (in_tune hf hm hz h)
  rw [← mul_apply, (hf i).unchirp hm, ← mul_assoc, ← wave_add, hi.phase,
    add_assoc (Label.ω i * _) (↑(Label.m i) * _)]
  exact congrArg (fun a => wave a * _) ((add_right_comm _ _ _).trans (by
    rw [show Label.ω i * (z x / x.2 - t x) =
      phase i (t (deckQ.base x)) (z (deckQ.base x))
        (deckQ.base x).2 from rfl, add_neg_cancel, zero_add]))

open Packet in
theorem lift_promote {f} (hf : CompactSym .narrow f) {r : ℝ} (hr : 1 ≤ r)
    (hy : ∀ i, TrigonometricField.Rate ((0, 1), 0) (fun _ => r) (f i)) {x} (hx : x ∈ fatTile.dom)
    {A : ℝ} (h : ∀ y ∈ fatTile.dom, Close r x y → ‖lift f y‖ ≤ A) :
    JetBound (dirs r x) (lift f) x A :=
  promote hr (lift_t hf) (lift_z hf) (lift_y hr hy)
    (lift_q hf) (lift_φ _) hx h

end HarmonicTransfer.Fat

namespace HarmonicTransfer

open Analysis.AsymptoticField Fat Packet
open scoped FastPack

namespace Packet
export Fat (lift_star lift_one lift_single_zero lift_periodic lift_φ lift_y lift_dy)
end Packet

namespace CompactSym
export Fat (lift_t lift_z lift_q lift_sample lift_inactive lift_far lift_cov lift_promote)

theorem lift_jet [Scale] {f} (hf : CompactSym .narrow f) {r : ℝ} (hr : 1 ≤ r)
    (hy : ∀ i, TrigonometricField.Rate ((0, 1), 0) (fun _ => r) (f i)) {x} (hx : x ∈ fatTile.dom) :
    JetBound (dirs r x) (lift f) x ‖f‖ :=
  hf.lift_promote hr hy hx fun y _ _ =>
    (TrigonometricField.norm_apply_le _ y).trans (norm_lift_le _)

end CompactSym

namespace Line.Active
export Fat (line_ω)
end Line.Active

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
