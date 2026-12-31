module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoShiftAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Chip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.ExteriorRHarborLighthouse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cutting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilMantle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SoloTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Replay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CanvasDeliver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aurora.GeoAuroraOK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Metro.Metro
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasFoundation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# The metric and graphs at launch

Reflecting proof (ADS gend). The fixed triad can replace the moving
pivot for testing analyticity. Then we develop radius geometry of
the buffered shell, with methods for continuation there. We translate
the wall conditions. We show how to obtain the prepayment interface
after Spoke.

To obtain Spoke itself, apply the solver interfaces to the draw. Read off optical
analyticity and comparisons from the sensor and payload theories;
continue the field equations, dial motion and symmetries a little
through the shell. For wall gauge, radial fitting continues and the
wall value is clean near the cut by neutrality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sea

set_option autoImplicit false

-- Common ambient assumptions for internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc Wave Wave.Pr Wave.Lab Screen Screen.Pulse
open scoped Matrix

variable [Request] [Design] [Block]

variable [ArcTheory] [ElemTheory] [KmanTheory] [Beacon]

/-! ## Changing pivots -/

section Pivot

lemma roll_eq (Q : KMat 3 3) (φ : K) (v : KV 3) :
    Pose.roll Q φ v = (Q * turntable φ * Qᵀ) *ᵥ v := by
  have e (u : KV 3) : ksp (AxK.rot φ (ktx 0 u)) = turntable φ *ᵥ u := by
    ext i
    fin_cases i <;> simp [AxK.rot, turntable, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, sub_eq_add_neg] <;> rfl
  rw [Pose.roll, e, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]

lemma pivot {w : ℝ} {A : Type} [Arcs A] {P Q : KMat 3 3} {f : KV 4 → A}
    (hp : Price 0 P) (hq : Price 0 Q) (hd : High w (Q-P))
    (h : Pose.Around w P f) : Pose.Around w Q f := by
  intro x hx a ha hm
  have hx' : Price (s 800) (ksp x) :=
    price_krad_iff.mp ((show Price (s 800) (3 * massUnit) by zprice []).of_le
      (krad_nonneg _) hx.2)
  let r (M : KMat 3 3) (t : K) := Pose.roll M (a t).2.1 (ksp x)
  have har M : Arc (r M) := by
    unfold r
    simp only [roll_eq]
    have hy := Yaw.turn_arc ha.snd.fst
      (fun _ ht => ((hm ht).2.1.sub (hm zero_mem_delta).2.1).price.mono (by price []))
    exact (((Arc.const M).mul hy).mul (.const _)).bilinear (.const _) (Matrix.mulVecBilin K K)
  let b (t : K) :=
    ((a t).1, (a t).2.1, (a t).2.2 + massUnit⁻¹ • (r Q t - r P t))
  have hab : Arc b :=
    ⟨ha.fst, ha.snd.fst, ha.snd.snd.add ((Arc.const _).smul ((har Q).sub (har P)))⟩
  have mb : Set.MapsTo b delta (Pose.poseSet w) := by
    intro t ht
    refine ⟨(hm ht).1, (hm ht).2.1, (hm ht).2.2.add ?_⟩
    rw [show r _ _ = _ from roll_eq Q _ _, show r _ _ = _ from roll_eq P _ _,
      ← Matrix.sub_mulVec]
    generalize (a t).2.1 = φ
    rw [show Q * turntable φ * Qᵀ - P * turntable φ * Pᵀ =
      (Q-P) * turntable φ * Qᵀ + P * turntable φ * (Q-P)ᵀ by
        rw [sub_mul, sub_mul, Matrix.transpose_sub, mul_sub]; abel]
    zprice [hx', hd, hp, hq, Yaw.price (Yaw.turn_ortho φ)]
  have e (t) : Pose.pose P x (b t) = Pose.pose Q x (a t) := by
    simp only [Pose.pose, b, smul_add, smul_inv_smul₀ massUnit_pos.ne', r]
    congr 1
    abel
  simpa only [e] using h x hx hab mb

theorem view : ViewTheory where
  compact h g d := ⟨pivot h g (by simpa only [neg_sub] using d.neg), pivot g h d⟩

end Pivot

/-! ## The radius -/

abbrev w : ℝ := Beacon.pilot.width

abbrev rad (x : KV 4) := krad (ksp x)
abbrev iw : ℝ := w + (s 800 : ℝ)
abbrev ow : ℝ := c 170

variable [BeaconOK]

lemma w₀ : 0 ≤ w := by price [BeaconOK.worthy.width_lo]
lemma w₁ : w ≤ s 405 := by price [BeaconOK.worthy.width_hi]
lemma ow_le : ow ≤ iw := by price [w₀]
lemma iw₁ : iw ≤ s 840 := by price [w₁]

variable {x y : KV 4} {p : ℝ} {r : K}

lemma rad_nn (x) : 0 ≤ rad x := krad_nonneg _
lemma rad_tx (t : K) (x) : rad (ktx t x) = krad x := by rw [rad, ksp_ktx]

lemma edge_mono : Monotone edge := by
  intro r r' h
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (mon_pos _).le)) (mon_pos _).le)
    (by karith)

lemma edge_pos : 0 < edge 5 := by
  unfold edge
  exact div_pos (mul_pos (mon_pos _) (by karith [mon_pos Beacon.pilot.width])) (by karith)

lemma edge_lt : edge 6 < 1/4 := by
  unfold edge
  zprice +sign [w₀]

lemma rad_high (h : High p (x-y)) : High p (rad x - rad y) := by
  obtain ⟨q, hq, h⟩ := h
  have h' : Price q (ksp x - ksp y) := h.ksp
  exact h'.krad_sub.high hq

lemma moat_iff : x ∈ moat ↔ HaloLE iw (edge 5) (rad x) ∧ HaloLE ow (rad x) 1 := by
  change (angleAt x ∈ lane w ∨ High ow (angleAt x - wallAngle)) ↔ _
  have e (u : K) :
      (u ∈ lane w ∨ High ow (u-wallAngle)) ↔
      HaloLE iw (bottomAngle w) u ∧ HaloLE ow u wallAngle := by
    rw [mem_lane w₀]
    constructor
    · rintro (⟨lo, hi⟩|h)
      · exact ⟨lo, hi.mono (by price [])⟩
      · exact ⟨.le (by zprice +sign [exact_bottom w₀, exactPrice_wallAngle, wallAngle_pos, h]),
          .ball' h⟩
    rintro ⟨lo, hi⟩
    exact (HaloLE.upper_iff.mp hi).imp (fun g => ⟨lo, .le g⟩) id
  have hot (u v : K) (p : ℝ) : HaloLE p (2*u) (2*v) ↔ HaloLE p u v := by
    rw [HaloLE.mul_left_iff (by karith) (show ExactPrice 0 (2:K) by zprice []), sub_zero]
  rw [e, angleAt, haloLE_angle (by price [w₀]) (sector_bottom w₀),
    angle_haloLE (by price []) sector_wall,
    bottomAngle, rho_bodyAngle, rho_wall,
    show massUnit * (3+5*mon w) = 2 * edge 5 by unfold edge; karith,
    rhoAt, hot]
  exact and_congr_right fun _ => by simpa only [mul_one] using! hot (rad x) 1 ow

theorem moat_stay (hx : x ∈ moat) : kBall iw x ⊆ moat := by
  rw [moat_iff] at hx
  intro y hy
  have h := rad_high hy
  exact moat_iff.mpr ⟨hx.1.trans (.ball h), (HaloLE.ball' (h.mono ow_le)).trans hx.2⟩

theorem moat_sea : moat ⊆ sea w ow := by
  intro x hx
  rw [moat_iff] at hx
  have h : 3/2*massUnit = edge 0 := by unfold edge; karith
  have g := (HaloLE.le (show 3/2*massUnit ≤ edge 5 from h.symm ▸ edge_mono (by karith))).trans hx.1
  exact ⟨(HaloLE.lower_rel_iff (by zprice [])).mp g, HaloLE.upper_iff.mp hx.2⟩

theorem six_five : shell6 ⊆ shell5 :=
  fun _ hx => ⟨(edge_mono (by karith)).trans hx.1, hx.2⟩

lemma five_lane (hx : x ∈ shell5) : angleAt x ∈ lane w :=
  lane_closed ((angleAt_mem_Icc ..).mpr hx)

lemma five_moat : shell5 ⊆ moat := fun _ hx => Or.inl (five_lane hx)
lemma six_moat : shell6 ⊆ moat := six_five.trans five_moat

lemma wall_half (h : High ow (rad x - 1)) : 1/2 ≤ rad x := by
  have := show -1/2 < rad x - 1 from by zprice +sign [h]
  karith [this]

lemma wall_moat (h : High ow (rad x - 1)) : x ∈ moat :=
  moat_iff.mpr ⟨.le ((edge_mono (by karith)).trans
    (edge_lt.le.trans ((show (1:K)/4≤1/2 by karith).trans (wall_half h)))), .ball' h⟩

lemma z_rel (x) : (kZ x + 1) * ((rad x - 1)*(rad x + 1)) = -2 * kZ x := by
  have e : kZ x = 2 / (1 + (rad x)^2) - 1 := by rw [rad, krad_sq]; rfl
  rw [e]
  field_simp
  ring

lemma high_z (hp : 0 ≤ p) (h : High p (kZ x)) : High p (rad x - 1) := by
  zprice +sign [hp, h, z_rel x, rad_nn x]

lemma zero_z (h : kZ x = 0) : rad x = 1 := by
  have e := z_rel x
  rw [h, zero_add, one_mul, mul_zero, mul_eq_zero] at e
  rcases e with e | e <;> karith [e, rad_nn x]

lemma wall_six (h : rad x = 1) : x ∈ shell6 :=
  ⟨(show edge 6 < rad x by karith [h, edge_lt]).le, h.le⟩

/-! ## Continuing from strictly interior points -/

/-- A safe disk: throughout the moat use the basic width `iw`;
in the wall halo we can also use `ow`. -/
def Safe (p : ℝ) (x : KV 4) : Prop :=
  (p = iw ∧ x ∈ moat) ∨ (p = ow ∧ High ow (rad x - 1))

namespace Safe

lemma mem (h : Safe p x) : x ∈ moat := h.elim And.right fun a => wall_moat a.2

lemma width (h : Safe p x) : ow ≤ p := by
  rcases h with ⟨rfl, _⟩|⟨rfl, _⟩
  · exact ow_le
  · exact le_rfl

lemma shift (h : Safe p x) (e : rad y = rad x) : Safe p y := by
  simp only [Safe, moat_iff, e]
  simpa only [Safe, moat_iff] using h

lemma stay (h : Safe p x) (hy : y ∈ disc p x) : Safe p y := by
  rcases h with ⟨rfl, h⟩|⟨rfl, h⟩
  · exact .inl ⟨rfl, moat_stay h hy⟩
  · exact .inr ⟨rfl, by simpa only [sub_add_sub_cancel] using (rad_high hy).add h⟩

lemma rad_price (h : Safe p x) : Price 0 (rad x) :=
  (moat_iff.mp h.mem).2.price (rad_nn _) (by zprice []) (by price [])

end Safe

open Filter

lemma pinch {a : K} (p : ℝ) (ha : 0 < a) :
    ∃ ε : K, 0 < ε ∧ ε < a ∧ High p ε := by
  obtain ⟨q, hq⟩ := exists_low ha.ne'
  exact ⟨mon (max p q + 1), mon_pos _, by zprice +sign [hq, ha], by zprice []⟩

lemma inward {a : K} (ha : 0 < a) (ha' : a < 1)
    (lo : HaloLE p a (rad x)) (hi : HaloLE p (rad x) 1) :
    ∃ y ∈ disc p x, rad y ∈ Set.Ioo a 1 := by
  obtain ⟨ε, h0, h1, h⟩ := pinch p (sub_pos.mpr ha')
  obtain ⟨r, hr, e⟩ : ∃ r ∈ Set.Ioo a 1, High p (r-rad x) := by
    rcases lt_or_ge a (rad x) with l|l
    · rcases lt_or_ge (rad x) 1 with u|u
      · exact ⟨_, ⟨l, u⟩, by zprice []⟩
      exact ⟨1-ε, ⟨by karith [h1], by karith [h0]⟩, by
        rw [sub_right_comm]
        unfold HaloLE at hi
        zprice +sign [h, u, hi]⟩
    exact ⟨a+ε, ⟨by karith [h0], by karith [h1]⟩, by
      rw [add_sub_right_comm]
      unfold HaloLE at lo
      zprice +sign [h, l, lo]⟩
  let n := KSph.toSph (ksp x)
  refine ⟨ktx (x 0) (r • n.val), ?_, ?_⟩
  · have eq : ktx (x 0) (rad x • n.val) = x := by simp [n, rad, KSph.krad_smul_toSph]
    rw [mem_disc]
    conv => rhs; rhs; rw [← eq]
    rw [← ktx_sub, sub_self, ← sub_smul]
    exact High.ktx .zero (by zprice [KSph.exactPrice_val n, e])
  · rw [rad_tx, krad_smul, KSph.krad_val, mul_one, abs_of_pos (ha.trans hr.1)]
    exact hr

def Core (x : KV 4) : Prop := rad x ∈ Set.Ioo (edge 5) 1

lemma Core.five (hx : Core x) : x ∈ shell5 := ⟨hx.1.le, hx.2.le⟩

lemma anchored (hx : x ∈ moat) : ∃ p, Safe p x ∧ ∃ y ∈ disc p x, Core y := by
  obtain ⟨lo, hi⟩ := moat_iff.mp hx
  have lt : edge 5 < 1 := (edge_mono (by karith)).trans_lt
    (edge_lt.trans (by karith))
  rcases HaloLE.upper_iff.mp hi with h|h
  · exact ⟨iw, .inl ⟨rfl, hx⟩, inward edge_pos lt lo (.le h)⟩
  exact ⟨ow, .inr ⟨rfl, h⟩, inward edge_pos lt (lo.mono ow_le) hi⟩

lemma wall_inward {a : K} (ha : 0 < a) (ha' : a < 1)
    (h : High p (rad x-1)) : ∃ y ∈ disc p x, rad y ∈ Set.Ioo a 1 :=
  inward ha ha' ((HaloLE.le ha'.le).trans (.ball h)) (.ball' h)

lemma line_disc (hy : y ∈ disc p x) : ∃ v, Price p v ∧ ∃ t ∈ delta, x = y + t • v := by
  obtain ⟨q, l, h⟩ := (mem_disc.mp hy).sub_symm
  refine ⟨(mon (q-p))⁻¹ • (x-y), by zprice [h], mon (q-p), ?_, ?_⟩
  · rw [mem_delta]; zprice [l]
  · rw [smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel]

lemma inner_line {a : K} (hy : rad y ∈ Set.Ioo a 1) (v : KV 4) :
    ∀ᶠ t in nhdsZ (0 : K), rad (y + t • v) ∈ Set.Ioo a 1 := by
  obtain ⟨q, hq⟩ := exists_low (sub_pos.mpr hy.1).ne'
  obtain ⟨r, hr⟩ := exists_low (sub_pos.mpr hy.2).ne'
  obtain ⟨b, hb⟩ := exists_price v
  filter_upwards [eventually_high_nhdsZ (max q r - b)] with t h
  rw [sub_zero] at h
  let u := rad (y+t • v)
  have d : High (max q r) (u-rad y) := rad_high (by
    rw [add_sub_cancel_left]; zprice [hb, h])
  constructor
  · change a < u
    apply sub_pos.mp
    zprice +sign [d, hq, sub_pos.mpr hy.1, sub_add_sub_cancel u (rad y) a]
  · change u < 1
    apply sub_pos.mp
    zprice +sign [d, hr, sub_pos.mpr hy.2, sub_add_sub_cancel 1 (rad y) u]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

lemma thru_disc {f g : KV 4 → A} (hf : Hol f (disc p x)) (hg : Hol g (disc p x))
    {a : K} (hy : y ∈ disc p x) (hi : rad y ∈ Set.Ioo a 1)
    (e : ∀ u, rad u ∈ Set.Ioo a 1 → f u = g u) : f x = g x := by
  obtain ⟨v, hv, t, ht, he⟩ := line_disc hy
  rw [← disc_eq hy] at hf hg
  rw [he]
  exact (hf.line hv).eqOn_of_eventuallyEq (hg.line hv) ((inner_line hi v).mono
    fun _ h => e _ h) ht

theorem continue_core {f g : KV 4 → A}
    (hf : ∀ p x, Safe p x → Hol f (disc p x))
    (hg : ∀ p x, Safe p x → Hol g (disc p x))
    (e : ∀ x, Core x → f x = g x) : Set.EqOn f g moat := by
  intro x hx
  obtain ⟨p, h, y, hy, hi⟩ := anchored hx
  exact thru_disc (hf p x h) (hg p x h) hy hi e

/-- Continuation also works for analytic motion. First a two-variable lemma:
it suffices to check column analyticity near zero, since analyticity is closed
under limits and thus can be transported along rows by Taylor expansion. -/
lemma cross {f : K → K → A} (hr : ∀ t ∈ delta, Arc (f t))
    (hc : ∀ᶠ u in nhdsZ 0, Arc (fun t => f t u)) {u} (hu : u ∈ delta) :
    Arc (fun t => f t u) := by
  have key (n : ℕ) : Arc (fun t => coeffZ (f t) n) := by
    induction n generalizing f with
    | zero =>
      simp only [coeffZ_zero]
      have h := of_eventually_nhdsZ hc
      exact h
    | succ n ih =>
      have hz := of_eventually_nhdsZ hc
      have hd : Arc (fun t => shiftZ (f t) 0) := by
        refine arc_of_limZ (g := fun u t => u⁻¹ • (f t u - f t 0))
          (puncturedZ_le (hc.mono fun _ h => (Arc.const _).smul (h.sub hz))) ?_
        intro t ht
        simpa only [shiftZ, slopeZ_zero, smul_eq_mul, mul_one, zero_add] using
          ((hr t ht).hasDifZ zero_mem_delta 1).limZ
      refine (ih (fun t ht => (hr t ht).shift) ?_).congr (fun _ ht => (hr _ ht).coeffZ_shift _)
      refine hc.mono fun u h => ?_
      rcases eq_or_ne u 0 with rfl|h'
      · exact hd
      · exact ((Arc.const u⁻¹).smul (h.sub hz)).congr fun _ _ => by
          dsimp only
          rw [← smul_shiftZ, inv_smul_smul₀ h']
  exact arc_of_convs (fun _ => Arc.sum fun i _ => (Arc.const _).smul (key i))
    fun t ht => (hr t ht).convs_sum_range hu

theorem continue_arc {f : K → KV 4 → A}
    (hf : ∀ t ∈ delta, ∀ p x, Safe p x → Hol (f t) (disc p x))
    (h : ∀ x, Core x → Arc (fun t => f t x))
    (hx : x ∈ moat) : Arc (fun t => f t x) := by
  obtain ⟨p, hx, y, hy, hi⟩ := anchored hx
  obtain ⟨v, hv, u, hu, he⟩ := line_disc hy
  rw [he]
  exact cross (fun t ht => (hf t ht p y (hx.stay hy)).line hv)
    ((inner_line hi v).mono fun _ hy => h _ hy) hu

/-! ## Wall gauge algebra -/

def radialError (g : KV 4 → KMat 4 4) (x : KV 4) :=
  g x *ᵥ ktx 0 (ksp x)

lemma hol_radial {g : KV 4 → KMat 4 4} (h : Hol g (disc p x)) :
    Hol (radialError g) (disc p x) :=
  fun _ ha hm => (h ha hm).bilinear ((Arc.const _).ktx ha.ksp) (Matrix.mulVecBilin K K)

lemma radvar {g} : FG.RadialVar g x ↔ radialError g x = 0 := by rfl

lemma radial {g} :
    FG.Radial g x ↔ radialError g x = radialError kBg x := by
  rw [FG.Radial, radvar]
  change (g x - kBg x) *ᵥ _ = _ ↔ _
  rw [Matrix.sub_mulVec, sub_eq_zero]
  rfl

lemma tube (h : rad x ≤ 1) : x ∈ kTube := by
  change ksp x ⬝ᵥ ksp x ≤ 1
  rw [← krad_sq]
  exact pow_le_one₀ (rad_nn _) h

variable [Loom]
variable {s₀ : Speed} {R : K} {g h : LabTen}

lemma radial_G (fit : FitG s₀ R g) {θ} (hz : High ow (kZ x))
    (hg : Hol (g θ) (disc ow x)) : FG.Radial (g θ) x := by
  obtain ⟨a, ha, e⟩ := fit.radial
  have p : 0 ≤ ow := by price []
  obtain ⟨y, hy, i⟩ := wall_inward (fit.radii.1.trans_lt ha.1) ha.2 (high_z p hz)
  have bg : Hol kBg (disc ow x) :=
    disc_eq hy ▸ (tightZ_kBg.regularZ p).hol y (tube i.2.le)
  exact radial.mpr (thru_disc (hol_radial hg) (hol_radial bg) hy i
    fun u hu => radial.mp (e θ u ⟨hu.1.le, hu.2.le⟩))

lemma radial_H (fit : FitH s₀ R h) {θ} (hp : 0 ≤ p) (hz : High p (kZ x))
    (hh : Hol (stamp s₀.ν h θ) (disc p x)) :
    radialError (stamp s₀.ν h θ) x = 0 := by
  obtain ⟨a, ha, e⟩ := fit.radial
  obtain ⟨y, hy, i⟩ := wall_inward (fit.radii.1.trans_lt ha.1) ha.2 (high_z hp hz)
  exact thru_disc (hol_radial hh) (.const _) hy i fun u hu =>
    radvar.mp (e _ u ⟨hu.1.le, hu.2.le⟩)

variable [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Collar.ShiftAPI]
open Collar (frame invFrame border shift wtilt tang block)

lemma against (σ : Speed) {g} :
    FG.Radial g x ↔ (g x - shift σ.d0 σ.Ω x) *ᵥ ktx 0 (ksp x) = 0 := by
  have h := Collar.radial_shift σ.d0 σ.Ω x
  rw [radial, ← radial.mp h, Matrix.sub_mulVec, sub_eq_zero]
  rfl

lemma wall_pt (t : K) (n : KV 3) : Collar.pt 0 t n = ktx t n := by
  simp [Collar.pt, Collar.rad]
  rfl

lemma wall_form (h : kZ x = 0) : ∃ n : KS2, x = ktx (x 0) n.val := by
  have e : ksp x ⬝ᵥ ksp x = 1 := by rw [← krad_sq, ← rad, zero_z h, one_pow]
  exact ⟨⟨_, e⟩, (by simp)⟩

lemma pack_zero (t : K) (n : KV 3) (g : KV 4 → KMat 4 4) :
    FG.pack g 0 t n = (frame 0 n)ᵀ * g (ktx t n) * frame 0 n := by
  simp [FG.pack, wall_pt, Collar.co]

variable {θ θ' : Phase} {t : K} {n : KS2} {σ : Speed}

lemma drive_local (h : g θ (ktx t n.val) = g θ' (ktx t n.val)) :
    drive σ g θ (t, n) = drive σ g θ' (t, n) := by
  simp only [drive, dDrive, inert, coef, FG.coef_zero, FG.wall, FG.gamma, pack_zero, h]

lemma drive_pair (σ : Speed) (g h : LabTen) :
    drive σ (g+h) θ (t, n) = drive σ g θ (t, n) + dDrive σ h θ (t, n) := by
  simp only [drive, dDrive, inert, coef, FG.coef_zero, FG.wall, FG.gamma, pack_zero,
    Pi.add_apply, mul_add, add_mul, Matrix.submatrix_add]
  exact add_sub_right_comm ..

lemma border_sub {A B : KMat 3 3} (h : Price p (A-B)) :
    Price p (border A - border B) := by
  rw [price_matrix_iff]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Collar.border, Collar.block_succ]
  exact h _ _

lemma price_spin {v w : KV 3} (hv : Price 0 v) (hw : Price 0 w) :
    Price 0 (Collar.spin v w) := by
  intro i
  unfold Collar.spin
  split
  · zprice [hv, hw]
  split <;> zprice [hv, hw]

lemma price_vmv {v w : KV 3} (hv : Price 0 v) (hw : Price 0 w) :
    Price 0 (Matrix.vecMulVec v w) := by
  intro i j
  change Price 0 (v i * w j)
  zprice [hv i, hw j]

lemma price_wco (n : KS2) (hs : Price 0 σ) : Price 0 (wCo σ n) := by
  have hn := (KSph.exactPrice_val n).price
  have ho : Price 0 σ.Ω := hs.2.1
  have hd : Price 0 σ.d0 := hs.1
  unfold wCo Collar.wtilt
  refine Price.add (by zprice []) (price_vmv (.sub ?_ (price_spin ho hn)) hn)
  zprice [hd, hn]

lemma price_iframe (n : KS2) : Price 0 (invFrame 0 n.val) := by
  have hn := (KSph.exactPrice_val n).price
  have hp : Price 0 (Collar.proj n.val) := Price.sub (by zprice []) (price_vmv hn hn)
  rw [Collar.invFrame, show Collar.slope (0 : K) = -1 by norm_num [Collar.slope],
    show Collar.rad (0 : K) = 1 by norm_num [Collar.rad]]
  simp only [inv_neg, inv_one, neg_smul, one_smul]
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Collar.block_succ]
  · exact (hn _).neg
  · exact hn _
  exact hp _ _

lemma sandwich {m : ℕ} (A B C : KMat m m) (h : B*A = 1) :
    Aᵀ * (Bᵀ * C * B) * A = C := by
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, mul_assoc _ B, h,
    Matrix.transpose_one, one_mul, mul_one]

/-- Radial gauge + drive price control recover the full wall bound. -/
lemma wall_price (pos : 0 < 1 + σ.d0) (hs : Price 0 σ)
    (sy : (g θ (ktx t n.val)).IsSymm)
    (radial : FG.Radial (g θ) (ktx t n.val))
    (price : Price p (drive σ g θ (t, n))) :
    Price p (g θ (ktx t n.val) - shift σ.d0 σ.Ω (ktx t n.val)) := by
  let W := wCo σ n
  have d : W.det = 1 + σ.d0 := Collar.det_wtilt _ _ n.2
  have dn : IsUnit W.det := (pos.trans_eq d.symm).ne'.isUnit
  let F := frame 0 n.val
  have ga : Price p (FG.gamma (g θ) 0 t n.val - Wᵀ * tang 0 n.val * W) := by
    have e : Price p (Wᵀ * drive σ g θ (t, n) * W) := by
      zprice [price, show Price 0 W from price_wco n hs]
    simp only [drive, dDrive, inert, coef, FG.coef_zero, mul_sub, sub_mul] at e
    rw [sandwich W W⁻¹ _ (Matrix.nonsing_inv_mul _ dn)] at e
    exact e
  let R := g θ (ktx t n.val) - shift σ.d0 σ.Ω (ktx t n.val)
  have zero : |(0:K)| < 2 := by norm_num
  have e : Price p (Fᵀ * R * F) := by
    have sh := Collar.col_shift zero n.2 t σ.d0 σ.Ω
    simp only [wall_pt, Collar.co, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero,
      one_pow, one_smul] at sh
    rw [← wall_pt] at radial sy
    dsimp only [F, R]
    rw [mul_sub, sub_mul, sh, ← pack_zero, radial.pack_border zero n.2 sy]
    exact border_sub ga
  change Price p R
  rw [← sandwich _ F R (Collar.frame_invFrame zero n.2)]
  zprice [e, price_iframe n]

lemma wall_eq (pos : 0 < 1 + σ.d0) (hs : Price 0 σ)
    (sy : (g θ (ktx t n.val)).IsSymm)
    (radial : FG.Radial (g θ) (ktx t n.val))
    (zero : drive σ g θ (t, n) = 0) :
    g θ (ktx t n.val) = shift σ.d0 σ.Ω (ktx t n.val) := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_low (sub_ne_zero.mpr h)
  have b := wall_price (p:=q+1) pos hs sy radial (zero ▸ Price.zero)
  zprice [b, hq]

/-! ## Stamping over the loop -/
variable [Dress] [DressBasic] [Lens] [ViewTheory]

lemma repeats {A} {f : TField A} {U} (hp : PerT f U) (θ) :
    RepeatsOn (stamp Dress.speed.ν f θ) U := by
  intro t x hx j hj
  let m := Dress.D / 2 * j
  have hm : IntK m := DressBasic.timing.even.mul hj
  have hk : Phase.Label (m • Dress.speed.ν) := by
    intro i b
    change IntK (Dress.D / 2 * j * Dress.speed.ν i b)
    rw [mul_right_comm]
    exact (DressBasic.timing.phase i b).mul hj
  have eq : loop * j = 2 * K.pi * m := by unfold m loop; ring
  rw [eq, stamp, ktx_zero, hp.time _ _ _ hx m hm, add_smul, mul_smul _ m, ← add_assoc]
  unfold stamp
  rw [ktx_zero]
  exact hp.phase _ hx _ _ hk

lemma sure {U Q}
    (su : shell6 ⊆ U) (hp : PerT g U) (hi : InvtT g U)
    (sy : ∀ θ x, x ∈ U → (g θ x).IsSymm)
    (hr : RegularZ (s 840) (stamp Dress.speed.ν g 0) shell6)
    (pose : Pose.Around w Q (stamp Dress.speed.ν g 0))
    (qh : Price (s 510) (Q-Lens.tri))
    (qh' : Price (0.45 * (s 600 : ℝ)) (Lens.tri - 1)) :
    Sure (stamp Dress.speed.ν g 0) where
  symm x hx := sy _ _ (su hx)
  invt _ _ hx := by
    simp only [stamp, ktx_zero]
    exact hi _ _ _ (su hx)
  repeats t x hx := repeats hp _ t x (su hx)
  regular := hr
  bowl := by
    have ht : Price 0 Lens.tri := by zprice [qh']
    exact (ViewTheory.compact (by zprice [ht, qh]) ht
      (qh.high (by price [w₁]))).mp pose

/-! ## Payback after Spoke -/
variable [Shade] [Spoke]

lemma paid_near {T : ℝ} (ht : 2 * (s 930 : ℝ) ≤ T) {z : Dial} (hz : Vol z)
    (hn : Price (T/2 - s 849) (z-Dress.z₀)) (x) (hx : x ∈ shell6) :
    Price (T/2 - s 850) (central z x - central Dress.z₀ x) := by
  let d := mon (T/2 - s 850)
  let f := fun t => Dress.z₀ + (t * d⁻¹) • (z-Dress.z₀)
  have b : FullLine f := by
    refine ⟨?_, fun t ht' => ⟨?_, ?_⟩⟩
    · intro i
      exact (Arc.const _).add ((Arc.id.mul (.const _)).mul (.const _))
    · exact DressBasic.vol.lifts.add ((LiftsOn.const _).mul
        (hz.lifts.sub DressBasic.vol.lifts))
    · unfold f
      rw [add_sub_cancel_left]
      intro i
      change Price _ ((t*d⁻¹)*(z-Dress.z₀) i)
      unfold d
      zprice [hn i, mem_delta.mp ht']
  have e₀ : f 0 = Dress.z₀ := by simp [f]
  have ed : f d = z := by
    unfold f d
    rw [mul_inv_cancel₀ (mon_pos _).ne', one_smul, add_sub_cancel]
  have hd : d ∈ delta := mem_delta.mpr (by unfold d; zprice [ht])
  have h := (Spoke.arc b 0 (six_moat hx)).price_sub
    (fun _ ht => (Spoke.tablet (b.vol _ ht)).price _ (six_moat hx)) hd zero_mem_delta
    (show Price (T/2 - s 850) _ by rw [sub_zero]; exact .mon _)
  rwa [zero_add, ed, e₀] at h

theorem chip : Chip where
  toPay {T f z h r} ht hz hn he fit reg pose eq sm dr := by
    have b := Spoke.tablet hz
    have su : shell6 ⊆ shell r 1 := fun _ hx => ⟨he.trans hx.1, hx.2⟩
    have sr := sure su fit.toPerT fit.invt fit.symm reg pose b.pivot Spoke.tri_price
    refine ⟨hz, hn.mono (by price []), paid_near ht hz hn, sr, fun _ hx => sm _ _ hx, ?_, ?_, ?_⟩
    · intro x hx
      have e := eq (0 + x 0 • Dress.speed.ν) x hx
      simp only [dB, stamped₂, unstamp, add_sub_cancel_right] at e
      exact e
    · exact fun x hx high => radial_H fit (by price []) high (reg.hol x hx)
    intro x hx
    have hs := wall_six (zero_z hx)
    let θ := 0 + x 0 • Dress.speed.ν
    let tot := Dress.g z + h
    have sy : (tot θ x).IsSymm := (b.sure.symm _ hs).add (sr.symm _ hs)
    have ra : FG.Radial (tot θ) x := by
      apply (against Dress.speed).mpr
      change (stone z 0 x + stamp Dress.speed.ν h 0 x - backdrop x) *ᵥ _ = 0
      rw [add_sub_right_comm, Matrix.add_mulVec, b.radial _ (hx ▸ High.zero), zero_add]
      exact radial_H fit (by price []) (hx ▸ High.zero) (reg.hol x hs)
    change Price _ (tot θ x - backdrop x)
    obtain ⟨n, e⟩ := wall_form hx
    rw [e] at sy ra ⊢
    apply wall_price fit.pos (Spoke.speed.mono (by price [])) sy ra
    unfold tot
    rw [drive_pair]
    exact dr _ _

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.G.Launch.Sea.view
  SmoothBranching.ADS.Ext.G.Launch.Sea.chip

section
open ZoomCalc Wave Wave.Pr Wave.Lab Screen Screen.Pulse
open scoped Matrix

open WGeo
open Echo.Rays (Dir)

variable [Request] [Design] [Block] [Loom]
variable [ArcTheory] [ElemTheory] [KmanTheory]
  [Cal.ZoomTheory] [Hyp.ZoomAPI] [Collar.Theory] [Collar.ShiftAPI]
variable [Tidy] [Portal] [Solo] [Kiosk.Feedback] [Beacon] [BeaconOK]
  [Dress] [Lens] [Shade] [Draw]
variable [DressBasic] [DrawOK] [DrawLens] [DrawEra]
variable [TidyTheory] [PortalTheory] [SoloTheory] [PayloadTheory] [ReplayTheory]
variable [SensorTheory] [Mantle] [ViewTheory]

variable {z z' : Dial} {φ : Phase} {p : ℝ} {x : KV 4}

/-! ## Main inputs -/

abbrev hi : ℝ := 1 + a₁

lemma on_top (h : Vol z) :
    Enabled Beacon.pilot (c 114) Draw.topPlan Dress.speed
      (Draw.target z) (some Draw.marks) Draw.χ :=
  DrawOK.enabled h (DialTier.top z)

lemma speed : Price (s 550) Dress.speed :=
  (on_top DressBasic.vol).speed.mono (by price [])

lemma tri : Lens.triᵀ * Lens.tri = 1 := by
  have c := (SoloTheory.soloed (on_top DressBasic.vol)).cast
  rw [DrawLens.tri, Draw.Q, Draw.reg, ← c.axes]
  exact c.picture.valid.axes.1

lemma tri_price : Price (0.45 * (s 600 : ℝ)) (Lens.tri - 1) :=
  DrawLens.tri.symm ▸ DrawOK.Q_near DressBasic.vol

lemma pivot_price (h : Vol z) : Price (s 510) (Draw.Q z - Lens.tri) := by
  rw [← sub_sub_sub_cancel_right (Draw.Q z) Lens.tri 1]
  zprice [DrawOK.Q_near h, tri_price]

lemma parcel (h : Vol z) (hp : DialTier p z) :
    Payload (stage p z) (Draw.reg z) (Dress.g z) Beacon.pilot := by
  have er := DrawEra.era h hp
  rw [DrawLens.plan, Draw.reg, ← DrawOK.plan_s p] at er
  rw [stage, DrawLens.plan, DrawOK.eq_grow, Draw.reg, ← DrawOK.plan_s p]
  apply (DrawOK.enabled h hp).payload (by price []) (DrawOK.plan_u _) (DrawOK.plan_q _) er tri
  rw [DrawOK.plan_s]
  exact (pivot_price h).sub_symm

lemma payload (h : Vol z) :
    Payload (stage hi z) (Draw.reg z) (Dress.g z) Beacon.pilot :=
  parcel h (DialTier.top z)

lemma fill (h : Vol z) :
    BodyFill Beacon.pilot (c 114) Draw.topPlan Dress.speed (Draw.target z) (Dress.g z) := by
  rw [DrawOK.eq_grow]
  exact (PortalTheory.grown (on_top h)).fill

lemma thru (h : Vol z) :
    Through w (Dress.g z) := by
  rw [DrawOK.eq_grow]
  exact (on_top h).through (by price [])

lemma cut (z : Dial) (σ) : (Shade.front z).cut σ = Lens.cut := by
  rw [DrawLens.front, DrawLens.cut]; rfl

lemma cut_price (n) : Price (s 570) (Lens.cut n - K.pi / 2) := by
  let H := (payload DressBasic.vol).ready
  have p := H.price .plus 0 wallAngle n track_wall
  rw [H.plus] at p
  change Price _ ((Shade.front Dress.z₀).cut _ n - 1 * wallAngle) at p
  rwa [cut, one_mul] at p

lemma cut_width : RegularZ (1 + 3 * a₁ / 5) Lens.cut Set.univ :=
  DrawLens.cut.symm ▸ DrawOK.cut_reg

lemma cut_regular : RegularZ 2 Lens.cut Set.univ :=
  cut_width.weaken (by price [])

/-! ## Graph estimates -/

lemma lane_tube : lane w ⊆ Sensor.tube :=
  ((lane_voyage w₀).trans (voyage_track w₀)).trans (kThick_anti (by price []))

lemma mended (h : Vol z) :
    Sensor.Mended Draw.topPlan Dress.speed.ν (Draw.reg z) (Shade.front z) :=
  DrawLens.front.symm ▸ Cutting.mended h (DialTier.top z)

lemma through_angle {f : K → K} (hf : Hol f (disc (c 159) wallAngle))
    (hb : ∀ x ∈ Glass.band, Price p (f x))
    {χ : K} (hx : χ ∈ lane w) : Price p (f χ) := by
  rcases hx.2 with h|h
  · exact hb _ ⟨(lane_afloat w₀ hx).pos.le, h⟩
  have d : Price (c 180) (χ - wallAngle) := (mem_disc.mp h).price
  let m := mon (c 159 : ℝ)
  let v : Bool → K := fun b => bif b then m else -m
  have ex (b) : ExactPrice (c 159) (v b) := by cases b <;> unfold v m <;> simp <;> zprice []
  have a b := hf.line (ex b).price
  obtain ⟨t, te, h⟩ := arc_exists_test a (show (0 : ℝ) < 1 by price [])
  obtain ⟨b, sg⟩ : ∃ b, t*v b ≤ 0 := by
    rcases le_total 0 (t*m) with l|l
    · exact ⟨false, by simpa [v]⟩
    · exact ⟨true, l⟩
  have y : wallAngle + t • v b ∈ Glass.band :=
    ⟨by zprice +sign [te, ex b, exactPrice_wallAngle, wallAngle_pos], add_le_of_nonpos_right sg⟩
  have z := h b p (hb _ y) ((χ-wallAngle)/v b) (by zprice [d, ex b])
  rwa [smul_eq_mul, div_mul_cancel₀ _ (show v b ≠ 0 by zprice [ex b]), add_sub_cancel] at z

lemma near_face (hz : Vol z) (σ θ) {χ : K} (hx : χ ∈ lane w) (n) :
    Price (2 * (s 800 : ℝ)) ((Shade.front z).face σ θ χ n -
      (Shade.front Dress.z₀).face σ θ χ n) := by
  let f z χ := (Shade.front z).face σ θ χ n
  have ha {z} (h : Vol z) : Hol (f z) (disc (c 159) wallAngle) := by
    have a := ((mended h).regular σ θ).hol (wallAngle, n)
      ⟨⟨wallAngle_pos.le, le_rfl⟩, Set.mem_univ _⟩
    exact fun _ hg hm => a (hg.pair (.const n)) (fun _ ht =>
      mem_kBall_prod.mpr ⟨hm ht, mem_kBall⟩)
  apply through_angle ((ha hz).sub (ha DressBasic.vol)) _ hx
  intro y hy
  simp only [f, DrawLens.front, Draw.splice, WGeo.splice]
  rw [add_sub_add_comm]
  have l := DrawOK.cut_near hz σ n
  have l₀ := DrawOK.cut_near DressBasic.vol σ n
  zprice [l.sub_symm, l₀.sub_symm, Price.smoothTransition (5*(y-1)), DrawOK.face_near hz σ θ y n hy]

/-! ## Structural properties on the moat -/

lemma gate_five : gate ≤ edge 5 :=
  (show gate = edge 0 by unfold gate edge; karith).trans_le (edge_mono (by karith))

lemma gate_push : gate + (5/2) * ftn * mon w = edge 5 := by unfold gate edge; karith

lemma five_gate : shell5 ⊆ shell gate 1 :=
  fun _ h => ⟨gate_five.trans h.1, h.2⟩

lemma six_gate : shell6 ⊆ shell gate 1 := six_five.trans five_gate

lemma sure_g (h : Vol z) : Sure (central z) := by
  have a : ReachPose w (Draw.Q z) Dress.speed.ν (Dress.g z) := by
    rw [DrawOK.eq_grow]
    exact ReplayTheory.grow_pose (on_top h)
  have b := (fill h).fit
  exact sure six_gate b.toPerT b.invt b.symm (a.regular.mono six_gate) a.around
    (pivot_price h) tri_price

lemma regular_g (h : Vol z) :
    RegularZ (s 840) (Function.uncurry (Dress.g z)) (Set.univ ×ˢ moat) :=
  ((thru h).regular.weaken iw₁).mono (Set.prod_mono_right moat_sea)

lemma joint (h : Vol z) (hx : Safe p x) (θ) :
    Hol (Function.uncurry (Dress.g z)) (kBall p (θ, x)) := by
  have hs := moat_sea hx.mem
  rcases hx with ⟨rfl, _⟩|⟨rfl, hx⟩
  · exact (thru h).regular.hol _ ⟨Set.mem_univ _, hs⟩
  exact (thru h).wall _ _ hs (wall_half hx)

lemma hol_g (h : Vol z) (θ) (p x) (hx : Safe p x) : Hol (Dress.g z θ) (disc p x) :=
  fun _ ha hm => joint h hx θ ((Arc.const θ).pair ha)
    (fun _ ht => mem_kBall_prod.mpr ⟨mem_kBall, hm ht⟩)

lemma hol_stone (h : Vol z) (θ) (p x) (hx : Safe p x) : Hol (stone z θ) (disc p x) := by
  let φ (y : KV 4) := θ + y 0 • Dress.speed.ν
  intro a ha hm
  have ar : Arc (fun t => φ (a t)) := Phase.arc_iff.mpr
    fun i => (Arc.const (θ i)).add ((ha.apply 0).smul (.const (Dress.speed.ν i)))
  refine joint h hx (φ x) (ar.pair ha)
    (fun t ht => mem_kBall_prod.mpr ⟨?_, hm ht⟩)
  change High p (φ (a t) - φ x)
  unfold φ
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  have l : High p (a t 0 - x 0) := (mem_disc.mp (hm ht)).apply 0
  simpa only [add_zero] using! l.smul_price (speed.2.2.mono (by price []) : Price 0 Dress.speed.ν)

lemma symm (h : Vol z) (θ) (hx : x ∈ moat) : (stone z θ x).IsSymm := by
  refine continue_core (f := fun y => (stone z θ y)ᵀ) ?_ (hol_stone h θ)
    (fun y hy => (fill h).fit.symm _ y (five_gate hy.five)) hx
  intro p y hy a ha hm
  exact arc_matrix_iff.mpr (fun i j => arc_matrix_iff.mp (hol_stone h θ p y hy ha hm) j i)

def delay (τ : K) (x : KV 4) := ktx (x 0 + τ) (ksp x)
lemma delay_tx (τ t : K) (x : KV 3) : delay τ (ktx t x) = ktx (t+τ) x := by
  rw [delay, ktx_zero, ksp_ktx]

lemma time_symm (h : Vol z) {τ θ θ'}
    (hs : ∀ t x, ktx t x ∈ shell gate 1 →
      Dress.g z θ' (ktx (t+τ) x) = Dress.g z θ (ktx t x))
    {t x} (hx : ktx t x ∈ moat) :
    Dress.g z θ' (ktx (t+τ) x) = Dress.g z θ (ktx t x) := by
  rw [← delay_tx]
  refine continue_core (f := fun y => Dress.g z θ' (delay τ y)) ?_ (hol_g h θ) ?_ hx
  · intro p x hx a ha hm
    refine hol_g h θ' p (delay τ x) (hx.shift (by rw [delay, rad_tx]))
      (((ha.apply 0).add (.const _)).ktx ha.ksp) ?_
    intro t ht
    have e := mem_disc.mp (hm ht)
    dsimp only [delay]
    rw [mem_disc, ← ktx_sub, add_sub_add_right_eq_sub]
    exact (e.apply 0).ktx e.ksp
  · intro y hy
    have e := five_gate hy.five
    rw [← ktx_ksp y] at e ⊢
    rw [delay_tx]
    exact hs _ _ e

lemma deck (h : Vol z) : DeckT (Dress.g z) moat :=
  fun θ _ _ hx => time_symm h ((fill h).fit.deck θ) hx

lemma per (h : Vol z) : PerT (Dress.g z) moat where
  phase _ hx θ _ hk := continue_core (hol_g h _) (hol_g h θ)
    (fun y hy => (fill h).fit.phase y (five_gate hy.five) _ _ hk) hx
  time θ _ _ hx _ hj := time_symm h (fun _ _ hy => (fill h).fit.time θ _ _ hy _ hj) hx

lemma invt (h : Vol z) : InvtT (Dress.g z) moat := by
  intro θ t x hx
  let m (y : KV 4) := ktx (y 0) (-ksp y)
  have hi : Set.EqOn (fun y => Dress.g z θ (m y))
      (fun y => mirDisk * Dress.g z θ y * mirDisk) moat := by
    refine continue_core ?_ ?_ ?_
    · intro p y hy a ha hm
      refine hol_g h θ p (m y) (hy.shift (by simp [m, rad_tx, krad_neg]))
        ((ha.apply 0).ktx ha.ksp.neg) ?_
      intro t ht
      have e := mem_disc.mp (hm ht)
      unfold m
      dsimp only
      rw [mem_disc, ← ktx_sub, neg_sub_neg]
      exact (e.apply 0).ktx e.ksp.sub_symm
    · exact fun p y hy a ha hm =>
        ((Arc.const _).mul (hol_g h θ p y hy ha hm)).mul (.const _)
    · intro y hy
      have e := five_gate hy.five
      rw [← ktx_ksp y] at e ⊢
      simpa [m] using (fill h).fit.invt θ _ _ e
  simpa [m] using hi hx

lemma price_stone (h : Vol z) (θ) (hx : x ∈ moat) : Price 0 (stone z θ x) :=
  (thru h).price _ _ (moat_sea hx)

def Weather : Prop := BoundAF w 2 1 (s 260) (Beacon.pilot.g - schwarz 1)

lemma det (weather : Weather) (h : Vol z) (θ) (hx : x ∈ moat) :
    let d := (stone z θ x).det
    d < 0 ∧ ExactPrice 0 d := by
  obtain ⟨p, hx, y, hy, hi⟩ := anchored hx
  obtain ⟨lt, ex, -⟩ := Mantle.test (payload h) weather θ (y 0) _ (dirAt y)
    (five_lane hi.five)
  let d x := (stone z θ x).det
  change d (pt _ _ _) < 0 at lt
  change ExactPrice 0 (d (pt _ _ _)) at ex
  rw [pt_at] at lt ex
  have dp (u) (hu : u ∈ disc p x) : Price 0 (d u) := by
    simpa only [mul_zero] using (price_stone h θ (hx.stay hu).mem).detZ
  have hd : Hol d (disc p x) := (hol_stone h θ p x hx).detZ
  have sub : High 0 (d x - d y) := by
    simpa only [zero_add, sub_self] using
      hd.high_sub_disc dp mem_kBall hy (mem_disc.mp hy).sub_symm
  change d x < 0 ∧ ExactPrice 0 (d x)
  constructor <;> zprice +sign [lt, ex, sub]

lemma inverse (weather : Weather) (h : Vol z) (θ) (hx : x ∈ moat) :
    Price 0 (stone z θ x)⁻¹ := by
  simpa using (price_stone h θ hx).matrix_invZ (det weather h θ hx).2.low

/-! ## Wall values -/

lemma radial_g (h : Vol z) (θ) (hx : High ow (kZ x)) : FG.Radial (Dress.g z θ) x :=
  radial_G (fill h).fit hx (hol_g h θ _ x (.inr ⟨rfl, high_z (by price []) hx⟩))

lemma quiet (h : Vol z) {t} (ht : High ow (t-wallAngle)) (θ n) :
    drive Dress.speed (Dress.g z) θ (t, n) = 0 := by
  have e (a b) : drive Dress.speed (Dress.g z) a (t, n) =
      drive Dress.speed (Dress.g z) b (t, n) := by
    let x := ktx t n.val
    have w : pt t wallAngle n = x := by
      unfold pt x
      rw [rho_wall, div_self (by karith), one_smul]
    apply drive_local
    let v := x 0 • Dress.speed.ν
    have g := (payload h).neutral .plus n (a-v) (b-v) t wallAngle
      ⟨by simpa only [show Dir.plus.val = 1 from rfl, one_mul] using! ht, mem_kBall, mem_kBall⟩
    simp only [Stage.on, w, stamp] at g
    change Dress.g _ (a-v+v) _ = Dress.g _ (b-v+v) _ at g
    rwa [sub_add_cancel, sub_add_cancel] at g
  have s := (fill h).drive.signal
  have d := s.deck θ t n
  rw [s.odd, e (θ + Phase.deck) θ] at d
  ext i j
  exact neg_eq_self.mp (congrFun (congrFun d i) j)

lemma wall (h : Vol z) (θ) (hx : kZ x = 0)
    (zero : ∀ θ n, drive Dress.speed (Dress.g z) θ (x 0, n) = 0) :
    stone z θ x = backdrop x := by
  let θ' := θ + x 0 • Dress.speed.ν
  have sy := (fill h).fit.symm θ' x (six_gate (wall_six (zero_z hx)))
  have ra := radial_g h θ' (hx ▸ High.zero)
  change Dress.g z θ' x = backdrop x
  obtain ⟨n, e⟩ := wall_form hx
  rw [e] at sy ra ⊢
  exact wall_eq (fill h).fit.pos (speed.mono (by price [])) sy ra (zero _ _)

/-! ## Field equations through the moat -/

lemma zero_of_res {g : KV 4 → KMat 4 4}
    (hd : (g x).det ≠ 0) (hz : Collar.z x ≠ 0)
    (h : FG.res (EE.Spot.vol g) g x = 0) : WAction.B kZ g x = 0 := by
  rw [FG.res, FG.stripM_of_ne hz,
    smul_eq_zero_iff_right (inv_ne_zero (pow_ne_zero _ hz))] at h
  let G := g x
  let E := WAction.B kZ g x
  change (2 * Cal.rt G.det) • (G⁻¹ * E * G⁻¹) = 0 at h
  rw [smul_eq_zero_iff_right (mul_ne_zero two_ne_zero (Cal.rt_pos hd).ne')] at h
  have e := congrArg (fun v => G * v * G) h
  have u := hd.isUnit
  rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ u,
    one_mul, mul_assoc, Matrix.nonsing_inv_mul _ u, mul_one, mul_zero, zero_mul] at e
  exact e

lemma ein (weather : Weather)
    (h : Vol z) (θ) (hx : x ∈ moat) : WAction.B kZ (stone z θ) x = 0 := by
  obtain ⟨p, hx, y, hy, i⟩ := anchored hx
  have zp := (tightZ_kZ.regularZ (show 0 ≤ p by price [hx.width])).hol y (tube i.2.le)
  have hz : Hol kZ (disc p x) := disc_eq hy ▸ zp
  have pass : Metro.Pass p (stone z θ) x :=
    ⟨⟨hol_stone h θ p x hx, fun _ hu => price_stone h θ (hx.stay hu).mem⟩,
     (det weather h θ hx.mem).2.low⟩
  apply thru_disc (pass.op hz) (Hol.const 0) hy i
  intro u hu
  change Core u at hu
  have d := det weather h θ (five_moat hu.five)
  have nz : kZ u ≠ 0 := fun e => hu.2.ne (zero_z e)
  apply zero_of_res d.1.ne nz
  have eq := (fill h).eqn (θ + u 0 • Dress.speed.ν) u
  rw [gate_push] at eq
  have b := eq hu.five
  simp only [Lab.res, stamped, unstamp, add_sub_cancel_right] at b
  exact b

/-! ## Symmetry as dial translates -/

lemma relation (φ : Phase) :
    Lab.Relation Dress.speed Dress.speed (fun θ θ' => θ' = θ + φ) where
  d0 := rfl
  omega := rfl
  nonempty := ⟨0, _, rfl⟩
  deck := by rintro _ _ rfl; rw [add_right_comm]
  flow := by rintro _ _ rfl _; rw [add_right_comm]

lemma target (h : Vol z) (h' : Vol z') (ht : Twist φ z z') :
    AgreeW (fun θ θ' => θ' = θ + φ) (Draw.target z') (Draw.target z) := by
  rintro θ _ rfl
  exact DrawOK.twist h h' ht θ

lemma twist (h : Vol z) (h' : Vol z') (ht : Twist φ z z') (θ) (hx : x ∈ moat) :
    stone z' θ x = stone z (θ+φ) x := by
  apply continue_core (hol_stone h' θ) (hol_stone h _) _ hx
  intro y hy
  rw [stone, stone, DrawOK.eq_grow z, DrawOK.eq_grow z']
  exact (PortalTheory.orbit (on_top h') (on_top h) rfl (relation φ)
    (target h h' ht)).1 (add_right_comm ..) (five_gate hy.five)

lemma good (h : Vol z) : Sensor.Good Dress.speed (Draw.reg z) :=
  (Cutting.chord h (DialTier.top z)).good

lemma twist_face (h : Vol z) (h' : Vol z') (ht : Twist φ z z')
    (σ θ) {χ} (hx : χ ∈ lane w) (n) :
    (Shade.front z').face σ θ χ n = (Shade.front z).face σ (θ+φ) χ n := by
  have agr := (TidyTheory.orbit (on_top h').toBaseDoor.openDoor
    (on_top h).toBaseDoor.openDoor rfl (relation φ) (target h h' ht)).1
  have eq : ∀ x ∈ kTube, stamp Dress.speed.ν (Draw.reg z') θ x =
      stamp Dress.speed.ν (Draw.reg z) (θ+φ) x := fun _ h => agr (add_right_comm ..) h
  obtain ⟨-, a, b⟩ := SensorTheory.orb (good h') (good h) eq
  simp only [DrawLens.front, Draw.splice, Draw.glass, WGeo.splice, a, b _ _ _ (lane_tube hx)]

/-! ## Testing families along analytic motion

Use a single motion as parameter space; use standard
(constant) representations on this space so no lifting
jointly in the dial is needed. -/

open Echo

structure Key where
  z : Dial

local instance : Reps Key Key := Reps.standard _

def fam : Family Key where
  k := c 114
  plan _ := Draw.topPlan
  dom := {x | Vol x.z}
  paths x f := FullLine (fun t => (x t).z) ∧ f = fun _ => id

lemma valid : fam.Valid where
  lower := (on_top DressBasic.vol).valid.lower
  plan _ h := (on_top h).valid
  joint := (on_top DressBasic.vol).valid.strip.joint _
  mapsTo h _ ht := h.1.vol _ ht
  slide := by
    rintro x _ ⟨_, rfl⟩
    exact (on_top DressBasic.vol).valid.strip.slide

lemma joint_std {A R B S : Type} [Reps A R] [Reps B S] [Nonempty S]
    {f : Key → A → B} {U}
    (h : ∀ x ∈ U, Lifts (f x)) :
    LiftsOn (Function.uncurry f) (U ×ˢ Set.univ) := by
  classical
  let F : Ultra.Hy (Key → R → S) :=
    fun x y => if hx : x ∈ U then (h x hx).model y else Classical.ofNonempty
  refine ⟨Function.uncurry F, ?_⟩
  intro a ha r hr
  apply ((h _ ha.1).models ha.2 hr.2).congr
  have e : Ultra.Ev (r.1 = a.1) := hr.1
  refine e.mono fun er => ?_
  simp only [Function.uncurry, F, er, dite_eq_left ha.1]

lemma use_grow :
    UseGrow Beacon.pilot fam (fun _ => Dress.speed)
      (fun k => Draw.target k.z) (some Draw.marks) (fun _ => Draw.χ) where
  valid := valid
  enabled _ h := on_top h
  speed := ⟨fun _ h => (on_top h).speed, .const _, fun _ => .const _⟩
  face := by
    refine Family.Face.mk (fun _ h => (on_top h).face) (fun _ h => (on_top h).cost)
      (joint_std (U:=fam.dom) (f := fun k => Function.uncurry (Draw.target k.z))
        fun _ h => (on_top h).face.regularZ.liftsOn) ?_
    rintro x _ ⟨h, rfl⟩ θ p
    simp only [Box.turnW_id]
    exact DrawOK.arc h θ p
  rest _ h := h.2
  tone := ⟨(on_top DressBasic.vol).lifts.comp LiftsOn.id.snd (fun _ h => h.2),
    fun _ _ => .const _⟩

lemma use_open :
    UseOpen fam (lumen/2 - PredMeter) (fun _ => Dress.speed)
      (fun k => Draw.target k.z) where
  valid := valid
  cold _ h := (on_top h).cold
  enough := (on_top DressBasic.vol).toBaseDoor.openDoor.enough
  speed := use_grow.speed.mono (by price [])
  face := use_grow.face
  signal _ h := (on_top h).signal

lemma lead_eq (h : Vol z) :
    (lead Beacon.pilot Draw.topPlan.s Dress.speed (Draw.target z)).Q = Draw.Q z :=
  (SoloTheory.soloed (on_top h)).cast.axes

section
variable {line : K → Dial}

lemma path (h : FullLine line) : fam.paths (fun t => ⟨line t⟩) (fun _ => id) :=
  ⟨h, rfl⟩

lemma arc_g (h : FullLine line) (θ) (hx : x ∈ shell gate 1) :
    Arc (fun t => Dress.g (line t) θ x) := by
  simp only [DrawOK.eq_grow, SoloTheory.grow_eq]
  refine ((SoloTheory.tracks use_grow).arc (path h) ?_).arc θ x hx
  intro t ht
  have ht' := h.vol _ ht
  have h₀ := h.vol _ zero_mem_delta
  change High w ((lead _ Draw.topPlan.s _ (Draw.target (line t))).Q -
    (lead _ Draw.topPlan.s _ (Draw.target (line 0))).Q)
  rw [lead_eq ht', lead_eq h₀,
    ← sub_sub_sub_cancel_right (Draw.Q _) (Draw.Q _) Lens.tri]
  exact ((pivot_price ht').sub (pivot_price h₀)).high (by price [w₁])

lemma arc (h : FullLine line) (θ) (hx : x ∈ moat) :
    Arc (fun t => stone (line t) θ x) :=
  continue_arc (fun _ ht => hol_stone (h.vol _ ht) θ)
    (fun _ i => arc_g h _ (five_gate i.five)) hx

variable [Box.StepTheory]

lemma arc_reg (h : FullLine line) (θ) (x) (hx : x ∈ kTube) :
    Arc (fun t => Draw.reg (line t) θ x) := by
  have a := (TidyTheory.family_metric use_open).bulk.arc (path h) θ x hx
  simp only [Box.turnT_id] at a
  change Arc (fun t => Draw.reg (line t) θ x - bgT Dress.speed θ x) at a
  simpa only [sub_add_cancel] using a.add (.const (bgT Dress.speed θ x))

lemma arc_face (h : FullLine line) (σ θ) {χ} (hx : χ ∈ lane w) (n) :
    Arc (fun t => (Shade.front (line t)).face σ θ χ n) := by
  have af := SensorTheory.arc_face (fun _ ht => good (h.vol _ ht)) (.const Dress.speed)
    (arc_reg h) σ θ
  have aw := af _ n (lane_tube (lane_wall w₀))
  have ac : Arc (fun t => (Draw.glass (line t)).cut σ n) := by
    cases σ with
    | plus => exact aw.congr fun _ ht =>
        (SensorTheory.adjusted (good (h.vol _ ht))).plus θ n
    | minus => exact (aw.add (.const K.pi)).congr fun _ ht =>
        eq_sub_iff_add_eq.mp ((SensorTheory.adjusted (good (h.vol _ ht))).minus θ n)
  rw [DrawLens.front]
  exact (af _ n (lane_tube hx)).add
    ((Arc.const _).mul ((Arc.const _).sub ac))

end

theorem tablet (weather : Weather) (hz : Vol z) : Tablet z where
  tier {_} _ := by rw [DrawLens.plan, DrawOK.plan_p]
  payload hp := ⟨_, parcel hz hp⟩
  pivot := DrawLens.Q.symm ▸ pivot_price hz
  cut := cut z
  even σ θ {_} hx n := (mended hz).even σ θ _ n (lane_tube hx)
  near := near_face hz
  regular := regular_g hz
  per := per hz
  deck := deck hz
  invt := invt hz
  sure := sure_g hz
  price θ {_} hx := price_stone hz θ hx
  inverse θ {_} hx := inverse weather hz θ hx
  det θ {_} hx := (det weather hz θ hx).1
  symm θ {_} hx := symm hz θ hx
  ein θ {_} hx := ein weather hz θ hx
  radial θ {_} hx := (against Dress.speed).mp (radial_g hz _ hx)
  wall θ {_} hx ht := wall hz θ hx (quiet hz ht)

theorem launch [Box.StepTheory] (weather : Weather) : Spoke where
  worthy := BeaconOK.worthy
  close := weather
  speed := speed
  tri := tri
  tri_price := tri_price
  cut_even := DrawLens.cut.symm ▸ DrawOK.cut_even
  cut_regular := cut_regular
  cut_width := cut_width
  cut_price := cut_price
  tablet := tablet weather
  station θ {_} hx := wall DressBasic.vol θ hx (fun _ _ => by rw [DrawOK.stationary]; rfl)
  twist_face := twist_face
  twist {_ _ _} h h' t θ {_} hx := twist h h' t θ hx
  arc_face := arc_face
  arc {_} h θ {_} hx := arc h θ hx

theorem spoke [Box.StepTheory] [Aurora] [Aurora.OK] : Spoke :=
  launch Aurora.OK.weather.close

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.G.Launch.Sea.spoke

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sea
