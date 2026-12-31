module

import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Weave.Shutter
import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ports
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Once


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.AssayBounds

open PressureLaw (cost)
open Analysis.AsymptoticField FrameRegistration RegularStages PortObservation Set Ball Age
open scoped FastCol DelayedFeedback.FastGL

section

open Tests (I_epoch left_lt_one)

variable [Scale] [Params]
variable [Width] [Width.Poly] [Tests.Instrument]
variable [Beacon] [Registry]

/-- Geometry tangent, on the payload v. -/
structure Points [Score] (c : Case BPort) (v : Payload.X) : Prop where
  angle (t : Tm) :
    angles (note v) t = Mask.cut 0.129 last t
      (let θ := Beacon.beat c.k
       let s := Tangent.slope c.k c.offset.1 t
       ((θ.spin, θ.lam, Registry.TF c.k t), s, s • Registry.Z t))
  beacon (t : Tm) : beacon v t = Mask.cut 1 last t (c.j (Age.up t))
  position : ∀ t ∈ cavity, placement v t = -(lag c.d t • HarmonicTransfer.Slot.boost)
  k : ∀ t ∈ cavity, regular v t = Registry.h c.k t + lag c.d t • Score.H' t
  warp : childWarp v = c.w

section
variable [Activation.Screens] [FrameRegistration.Ops]
  [AmbientField.StageMaps] [CascadeTransport.Express] [CascadeTransport.Fleet]
  [CapsuleExposure.Gates] [WakeConstruction.Palette]
    [Activation.Engine] [PortObservation.Op] [Score] [TangentLaw]
variable {m : Mode} {f : Film} {c : Case BPort}

lemma Sweep.points (h : Sweep c f) (hq : RegularStages.Quiet f) (hv : Valid m f) :
    Points c f.beamIn.vel := by
  have note_eq (t) :
      lookNote (note f.beamIn.vel) t = Tangent.note c.k c.d c.offset.1 t :=
    congrArg (fun x => x.1.2.1) (h.look hq hv t)
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_, h.w⟩
  · refine (congrArg anglesOfNote (note_eq t)).trans ?_
    dsimp only [Tangent.note, Mask.cut]
    split <;> rfl
  · exact congrArg (fun x => x.1.1.2.2.2.2.1) (h.look hq hv t)
  · refine (congrArg (fun x => x.2.2.1) (note_eq t)).trans ?_
    change 1 ≤ t ∧ t < last at ht
    simp only [Tangent.note, Mask.cut, ite_eq_left ht, Tangent.center, smul_neg]
  · refine (congrArg (fun x => x.1.1) (note_eq t)).trans ?_
    simp only [Tangent.note, Mask.cut,
      ite_eq_left (show 0.129 ≤ t ∧ t < last from ⟨le_trans (by norm_num) ht.1, ht.2⟩),
      Tangent.current]

end

/-! ## Geometry prices -/

variable [Score]
variable {c : Case BPort} {v : Payload.X} {t : Tm} {l : Kind}

namespace Points

variable (p : Points c v)
include p

lemma beacon_pre (ht : t ∈ Ico 0 1) : PortObservation.beacon v t = 0 :=
  (p.beacon t).trans (ite_eq_right (fun h => ht.2.not_ge h.1))

lemma beacon_dn (ht : t ∈ life) : PortObservation.beacon v (dn t) = c.j t :=
  (p.beacon _).trans ((ite_eq_left (dn_mem ht)).trans
    (congrArg (MCad.apply c.j) (good.up_dn t)))

private lemma frame (L : ℝ) (t : Tm)
    (hb : ‖Beacon.beat c.k‖ ≤ L)
    (hf : t ∈ stamp → ‖Registry.TF c.k t‖ ≤ L) :
    ‖(angles (note v) t).1‖ ≤ L := by
  rw [p.angle, Mask.cut]
  split
  · next h =>
    have ht : t ∈ stamp := ⟨le_trans (by norm_num) h.1, h.2⟩
    simp only [Prod.norm_def, max_le_iff] at hb
    exact max_le hb.2.1.2 (max_le hb.1.1 (hf ht))
  · change ‖(0 : Sim 𝓡)‖ ≤ L
    rw [norm_zero]
    exact (norm_nonneg _).trans hb

variable [HarmonicTransfer.FarApart] [Anchor] [Registry.Law]
  [Tests.Cuts] [Tests.Weight] [Tests.Insertion]

private lemma place (t : Tm) :
    ‖(angles (note v) t).2‖ ≤ PressureLaw.cost 547 *
      if Tests.cut ≤ t then ‖(Tests.offset c.x).1‖ else ‖Beacon.beat c.k‖ := by
  have hs : ‖Tangent.slope c.k c.offset.1 t‖ ≤
      if Tests.cut ≤ t then ‖(Tests.offset c.x).1‖ else ‖Beacon.beat c.k‖ := by
    rw [Tangent.slope]
    split
    · rw [c.scalar]
    · rw [add_zero]
      exact (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  have hz := (Registry.Z.norm_apply_le t).trans Registry.Law.Z_norm
  rw [p.angle, Mask.cut]
  split
  · dsimp only
    rw [Prod.norm_def]
    trop [hz]
  · change ‖(0 : Place)‖ ≤ _
    rw [norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma place_zero (hx : c.x = 0) (ht : t ∈ cavity) : (angles (note v) t).2 = 0 := by
  have h := p.place t
  rw [ite_eq_left (le_trans (by unfold Tests.cut; norm_num) ht.1), hx, map_zero] at h
  simpa using h

variable [Tests.Offer]

private lemma post (hx : ‖c.x‖ ≤ 1) (hcut : Tests.cut ≤ t) :
    ‖(angles (note v) t).2‖ ≤ PressureLaw.cost 547 * shadow :=
  (p.place _).trans (mul_le_mul_of_nonneg_left
    (by rw [ite_eq_left hcut]; exact Tests.Offer.scalar _ hx)
    (Real.exp_pos _).le)

lemma place_tiny (hx : ‖c.x‖ ≤ 1) (ht : t ∈ cavity) :
    ‖(angles (note v) t).2‖ ≤ collected.inner :=
  (p.post hx (le_trans (by unfold Tests.cut; norm_num) ht.1)).trans (by trop [])

variable [Beacon.Price]

lemma angle_tiny (hc : Column purse c l) (t : Tm) :
    ‖angles (note v) t‖ ≤ (PressureLaw.cost 562)⁻¹ := by
  rw [Prod.norm_def]
  refine max_le (p.frame _ _ (hc.beat.trans (by trop []))
    (fun ht => (hc.pin ht).TF.trans (by trop []))) ?_
  apply (p.place t).trans
  split
  · trop [Tests.Offer.scalar _ hc.x]
  · trop [hc.beat]

omit [Tests.Offer] in
lemma angle_pre (hs : Ball.Sun c.k) (ht : t < Tests.left) :
    angles (note v) t = 0 := by
  have hb := beat_quiet hs.1
  apply norm_le_zero_iff.mp
  rw [Prod.norm_def]
  refine max_le (p.frame _ _ (by rw [hb, norm_zero])
    (fun hm => (pin_quiet hs.1 hm ht.le).TF)) ((p.place t).trans ?_)
  have : t < Tests.cut := ht.trans (by unfold Tests.left Tests.cut; norm_num)
  rw [ite_eq_right this.not_ge, hb, norm_zero, mul_zero]

variable [Tests.Weight.OK]

/-- Choose an aperture fee cheap enough for the weighted geometry
variation. For the frame vs the placement slope we pair different
bounds with different fees; choose on whichever term is larger. -/
lemma aperture (hs : Ball.Sun c.k) (hx : ‖c.x‖ ≤ 1)
    {b b' : Tape} (he : Photographed b b') (ht : t ∈ Tests.I) :
    ∃ L, Aperture (b t) shell L ∧
      Tests.G t * (PressureLaw.cost 500 * L * ‖angles (note v) t‖) ≤ Ball.price := by
  have hg := G_pos t
  have hb := beat_quiet hs.1
  have hf : ‖(angles (note v) t).1‖ ≤ PressureLaw.cost 547 / Tests.G t :=
    p.frame _ _ (by rw [hb, norm_zero]; exact div_nonneg (Real.exp_pos _).le hg.le)
      (fun _ => (hs.pin ht).TF)
  have h₀ := he.exposure.outer t (I_life ht)

  rw [Prod.norm_def]
  rcases le_or_gt ‖(angles (note v) t).2‖ ‖(angles (note v) t).1‖ with h | h
  · refine ⟨_, h₀, ?_⟩
    rw [max_eq_left h]
    trop [hf, hg]
  · have hcut : Tests.cut ≤ t := by
      by_contra hn
      have e := p.place t
      rw [ite_eq_right hn, hb, norm_zero, mul_zero] at e
      exact ((norm_nonneg _).trans_lt h).not_ge e
    refine ⟨_, he.dark _ ht hcut, ?_⟩
    rw [max_eq_right h.le]
    trop [p.post hx hcut, hg]

end Points

/-! ## Splitting beam residuals -/

variable [Tests.Weight]

/-- Inputs to the residual split. -/
structure Staged (c : Case BPort) (x : Dot Payload.X) (y : Dot (Ribbon × Ribbon)) (b' : Tape) :
    Prop where
  points : Points c x.vel
  straight : Straight x.val
  photo : Photographed (mainTape x.val) b'
  read : Readout x y

abbrev inward (c : Case BPort) (Y : Tape) := directK (Registry.h c.k) Y

/-- The residual after paying direct terms. -/
def Difference (c : Case BPort) (x : Dot Payload.X) (y : Dot (Ribbon × Ribbon)) (Y : Tape) :
    Prop :=
  Residual x y.val.1 (lag c.d) (y.vel.1 - inward c Y) (y.vel.2 - directJ x.vel Y)

variable [PortObservation.Sharp]
variable {x : Dot Payload.X} {y : Dot (Ribbon × Ribbon)} {b' : Tape}

lemma Staged.split (h : Staged c x y b') {C : Tape} (he : EqOn C 0 cavityᶜ)
    (hc : ∀ t ∈ cavity, C t = lag c.d t • b' t) :
    Difference c x y (mainTape x.vel - C) := by
  apply Sharp.residual h.read h.straight h.photo.exposure
  refine ⟨h.points.position, h.points.k, ?_, ?_⟩
  · intro t ht
    rw [MCad.sub_apply, hc t ht, sub_add_cancel]
  · intro t ht
    exact ⟨by rw [MCad.sub_apply, he (show t ∉ cavity from fun h => ht.2.not_ge h.1),
      Pi.zero_apply, sub_zero], h.points.beacon_pre ht⟩

/-- No clock adjustment needed when the input rate is zero. -/
lemma Staged.still (h : Staged c x y b') (hd : c.d = 0) :
    Difference c x y (mainTape x.vel) := by
  rw [← sub_zero (mainTape x.vel)]
  apply h.split
  · exact fun t _ => MCad.zero_apply _
  · intro t _
    rw [MCad.zero_apply, hd, lag_zero, zero_smul]

/-! ## Bright -/

omit [Score] [Beacon] [Registry] [PortObservation.Sharp] [Tests.Instrument] in
private lemma special_inputs (h : Special purse c) :
    c.d = 0 ∧ Ball.Sun c.k ∧ ‖c.x‖ ≤ 1 := by
  have e : Ball.Sun 0 := by
    refine ⟨fun _ _ => MCad.zero_apply _, ?_⟩
    intro t _
    rw [MCad.zero_apply, norm_zero, mul_zero]
    exact (height_pos ..).le
  rcases h with h | h | ⟨hx, _, hs, _, hd, _⟩
  · exact ⟨h.d0 (by simp), by rw [h.k0 (by simp)]; exact e, h.x⟩
  · exact ⟨h.d0 (by simp), by rw [h.k0 (by simp)]; exact e, h.x⟩
  · exact ⟨hd, hs, by rw [hx, norm_zero]; exact zero_le_one⟩

variable [PortObservation.Reads] [Anchor] [Registry.Law] [Beacon.Price]
variable [Tests.Cuts] [Tests.Weight.OK] [Tests.Insertion] [Tests.Offer]
variable [HarmonicTransfer.FarApart]

lemma Staged.bright (h : Staged c x y b') (hs : Special purse c)
    (hg : Glow Tests.G (mainTape x.vel) collected.outer)
    (hq : EqOn (mainTape x.vel) 0 (Ico 0 Tests.left)) (hz : sideTape x.vel = 0) :
    Ball.Bright y.vel.2 := by
  obtain ⟨hd, hk, hx⟩ := special_inputs hs
  have early (t) (ht : t ∈ Ico (0 : Tm) 1) (L)
      (ha : Aperture (mainTape x.val t) shell L) :
      ‖y.vel.2 t - outside (mainTape x.vel) t‖ ≤
        PressureLaw.cost 500 * L * ‖angles (note x.vel) t‖ := by
    have e := (h.still hd).early_out t ht L ha
    rwa [directJ, hz, map_zero, add_zero, MCad.sub_apply, MCad.add_apply,
      Reads.up_zero _ (show t ∉ cavity from fun h => ht.2.not_ge h.1), zero_add] at e
  constructor
  · intro t ht
    have hp : t ∈ Ico (0 : Tm) 1 := ⟨ht.1, ht.2.trans left_lt_one⟩
    have e := early t hp _ (h.photo.exposure.outer t (epoch_life hp))
    have z : outside (mainTape x.vel) t = 0 :=
      norm_le_zero_iff.mp ((Reads.out_norm_le ..).trans (by rw [hq ht, Pi.zero_apply, norm_zero]))
    rwa [z, sub_zero, h.points.angle_pre hk ht.2, norm_zero, mul_zero, norm_le_zero_iff] at e

  · intro t ht
    obtain ⟨L, ha, hL⟩ := h.points.aperture hk hx h.photo ht
    rw [← sub_add_cancel (y.vel.2 t) (outside (mainTape x.vel) t)]
    apply le_trans (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) (G_pos t).le)
    rw [mul_max_of_nonneg _ _ (G_pos t).le]
    exact max_le ((mul_le_mul_of_nonneg_left (early t (I_epoch ht) _ ha) (G_pos t).le).trans hL)
      (hg t ht)

end

/-!
## Price calculations

The `Ticketing` lemmas estimate each fee, still on **whole**
output histories. We use the beam split/price law to calculate:

* direct inward and outward terms, by transfer/pass-through prices and
  by charges from the ledger (with the actuator award);
* the remainder after removing both direct terms, by geometry and
  clocks, exactly what the Beam residual law prices.

For the inward term we also estimate primitive:

* On K we must use the debt cancellation. In all other columns, after
  removing the award, the pointwise bound on the direct term is enough:
  we can cash in tag sparsity for the full saving.
* For the remainder in R we only need a warp-conditioned estimate on
  child age zero. This is where we use the Mesa mismatch bound. All
  other columns have the refund in place and the inward geometry &
  clock terms are directly small.

`staged_fee` combines both parts into `Ball.Fee`. Then `Sweep.fill`
applies this estimate and the special & slotting estimates to
the actual play. We conclude the sharp claims and invoke the ball
criterion to get resilience at and near a Green fixture.
-/

namespace Ticketing

open MCad

variable [p : Params]

/-- The tight inward allowance. -/
abbrev z := collected.inner

variable (l : Kind)

lemma ordinary_inner (h : l ≠ .K) : (fare l).inner = z := by
  cases l with
  | K => contradiction
  | _ => rfl

variable [HarmonicTransfer.FarApart]

lemma tiny_kFee : Ball.tiny ≤ l.kFee := by
  have h : Ball.tiny ≤ Ball.price := by trop []
  cases l <;> first | exact h | exact le_refl Ball.tiny | change Ball.tiny ≤ Ball.gain; trop []

lemma gain_jFee : Ball.gain ≤ l.jFee := by
  have h : Ball.gain ≤ Ball.price := by trop []
  unfold Kind.jFee; split
  · split; exact le_rfl; exact h
  · exact h

lemma z_inner : z ≤ (fare l).inner := by
  by_cases h : l = .K
  · subst l
    change z ≤ Ball.gain
    trop []
  · exact (ordinary_inner l h).ge

lemma inner_kFee : (fare l).inner ≤ l.kFee := by
  by_cases h : l = .K
  · subst l
    exact le_rfl
  · rw [ordinary_inner _ h]
    exact le_trans (by trop []) (tiny_kFee _)

variable [Scale] {t : Tm} {l}

/-- Tag premium converts into the height allowance,
with the same coefficient provided it's at least z. -/
lemma toll_payment (ht : t ∈ life) {B : ℝ} (hz : z ≤ B) :
    toll B collected.tag t ≤ B * height own t.col :=
  toll_le_height (le_trans (by trop []) hz) (by trop [hz]) (slow_of_life ht)

omit [Scale] in
lemma inner_nonneg (l) : 0 ≤ (fare l).inner := le_trans (by trop []) (z_inner l)

variable [Width] [Width.Poly]
variable {c : Case BPort}

section
/-! ## Direct inward term -/

variable [Beacon] [Registry] [Anchor] [Score] [Registry.Law] [Reads]

lemma inward_regular (hc : Column purse c l) (ht : t ∈ life) :
    ‖down (Registry.h c.k) (dn t)‖ ≤ (fare l).inner * height maskK t.col := by
  by_cases h : l = .K
  · subst l
    have hcav := dn_mem ht
    have hh := (hc.pinned (show dn t ∈ stamp from
      ⟨le_trans (by norm_num) hcav.1, hcav.2⟩)).2
    rw [Reads.down_at _ hcav]
    apply ((plunge _).le_of_opNorm_le
      (Reads.plunge_le (Reads.pole_le hcav)) _).trans
    exact mul_le_mul (by change _ ≤ Ball.gain; trop [])
      (hh.trans (height_emitK (slow_of_life ht))) (norm_nonneg _) (inner_nonneg _)
  · rw [Registry.h, hc.k0 h, map_zero, map_zero]
    change ‖down (0 + (0 : 𝓡) • _) _‖ ≤ _
    rw [zero_smul, add_zero, map_zero, MCad.zero_apply, norm_zero]
    exact mul_nonneg (inner_nonneg _) (height_pos ..).le

variable [Sea] [Tests.Instrument] {Y : Tape}

lemma inward_diff (hc : Column purse c l) (hy : Take (fare l) Y (award c.u)) (ht : t ∈ life) :
    ‖(inward c Y - Tests.beta c.u) t‖ ≤ (fare l).inner * height maskK t.col := by
  have h := hy.inner (dn t) (dn_mem ht)
  rw [award, Age.up, dn, good.up_dn] at h
  rw [MCad.sub_apply, inward, directK, child_apply, MCad.add_apply, add_sub_assoc]
  refine um_add (inward_regular hc ht) (h.trans ?_)
  exact (toll_payment (cavity_subset (dn_mem ht)) (z_inner _)).trans
    (mul_le_mul_of_nonneg_left (height_emit (slow_of_life ht)) (inner_nonneg _))

lemma inward_fee [Tests.Priced] (hc : Column purse c l)
    (hy : Take (fare l) Y (award c.u)) (ht : t ∈ life) :
    ‖inward c Y t‖ ≤ l.kFee * height maskK t.col := by
  have h := (inward_diff hc hy ht).trans
    (mul_le_mul_of_nonneg_right (inner_kFee _) (height_pos ..).le)
  by_cases hu : l = .U
  · subst l
    rw [MCad.sub_apply] at h
    apply um_pass h
    apply ((Tests.beta c.u).norm_apply_le t).trans
    change _ ≤ Ball.price * _
    trop [Tests.norm_beta, hc.u, one_le_height maskK t.col]
  · rwa [hc.u0 hu, map_zero, sub_zero] at h

lemma inward_prim (hc : Column purse c l)
    (hy : Take (fare l) Y (award c.u)) (hd : l = .K → Debt Y (Registry.h c.k) z) :
    IILe 0 last (inward c Y - Tests.beta c.u) Ball.tiny := by
  by_cases hk : l = .K
  · subst l
    rw [hc.u0 (by simp), map_zero, sub_zero]
    intro t ht
    rw [uIcc_of_le good.last_pos.le] at ht
    have td : dn t ∈ Icc 1 last := by
      simpa only [IV.Age.Clock.dn_zero, good.dn_last] using good.dn_strict.monotone.mapsTo_Icc ht
    have e (s) (_ : s ∈ life) :
        (inside Y + down (Registry.h c.k)) (dn s) = inward c Y s := by
      rw [inward, directK, child_apply, add_comm (inside Y)]
    have b := hd rfl (dn t) (Icc_subset_uIcc td)
    rw [Hyper.col_one, ← ii_dn e ht, norm_smul] at b
    rw [Hyper.col_zero]
    trop [b]
  · refine (dust_maskK.iiLe_slow Hyper.slow_zero slow_last (inner_nonneg l) ?_).mono ?_
    · rw [uIoo_of_le good.last_pos.le]
      exact fun t ht => inward_diff hc hy ⟨ht.1.le, ht.2⟩
    · rw [ordinary_inner _ hk]
      trop []

end

section
/-! ## Direct outward term -/

variable [Beacon] [Registry] [Score] [Tests.Instrument] [Reads]
variable {v : Payload.X}

lemma outward_beacon (hc : Column purse c l) (hp : Points c v) (t : Tm) :
    ‖PortObservation.up (beacon v) t‖ ≤ l.jFee * height maskJ t.col := by
  have hg := gain_jFee l
  have hn : 0 ≤ l.jFee := (Real.exp_pos _).le.trans hg
  by_cases ht : t ∈ cavity
  · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ life, dn s = t :=
      ⟨Age.up t, child_mem ht, good.dn_up t⟩
    rw [Reads.up_at _ ht, hp.beacon_dn hs]
    have hh := height_receive (slow_of_life hs).moderate
    apply ((rise _).le_of_opNorm_le (Reads.rise_le (Reads.pole_le ht)) _).trans
    exact mul_le_mul (le_trans (by trop []) hg)
      (((hc.j _).trans hh).trans (height_mono Or.inr)) (norm_nonneg _) hn
  · rw [Reads.up_zero _ ht, norm_zero]
    exact mul_nonneg hn (height_pos ..).le

lemma outward_fee [Sea] {Y : Tape} (hc : Column purse c l) (hp : Points c v)
    (hy : Take (fare l) Y (award c.u))
    (hs : ∀ t ∈ life, ‖outside (sideTape v) t‖ ≤ z)
    (ht : t ∈ life) :
    ‖directJ v Y t‖ ≤ l.jFee * height maskJ t.col := by
  have hj : z ≤ l.jFee := le_trans (by trop []) (gain_jFee _)
  have hn : 0 ≤ l.jFee := le_trans (by trop []) hj
  rw [directJ, MCad.add_apply, MCad.add_apply]
  refine um_add (um_add (outward_beacon hc hp t) ?_) ?_
  · exact ((hy.outer _ ht).trans (toll_payment ht hj)).trans
      (mul_le_mul_of_nonneg_left (height_mono Or.inl) hn)
  · exact ((hs _ ht).trans hj).trans (le_mul_of_one_le_right hn (one_le_height ..))

end

/-! ## Residual -/

omit p [HarmonicTransfer.FarApart] [Width] [Width.Poly] in
lemma ii_one {d : MCad 𝓡} (hd : ‖d‖ ≤ 1) (ht : t ∈ life) : ‖ii 0 t.col d‖ ≤ 1 := by
  rw [← Hyper.col_zero]
  exact IILe.of_slow Hyper.slow_zero (slow_of_life ht) hd t right_mem_uIcc

omit [HarmonicTransfer.FarApart] in
lemma lag_one (hc : Column purse c l) (ht : t ∈ cavity) : ‖lag c.d t‖ ≤ 1 := by
  rw [lag, ite_eq_left ht.1]
  trop [ii_one hc.d (child_mem ht)]

variable [Score] [Beacon] [Registry] [Tests.Instrument]

/-- Claims after subtracting direct terms. -/
structure Remainder (l : Kind) (c : Case BPort) (k j : Ribbon) : Prop where
  inward : ∀ t ∈ life, ‖k t‖ ≤ l.kFee
  outward : ∀ t ∈ life, ‖j t‖ ≤ l.jFee
  prim : l ≠ .R → IILe 0 last k Ball.tiny
  warp : l = .R → Warp c.d c.w (rad (-18)) → IILe 0 1 k (rad (-16))

variable {x : Dot Payload.X} {k₀ k j : Ribbon}

variable [Anchor] [Registry.Law] [Tests.Cuts] [Tests.Weight] [Tests.Insertion]

lemma warp_estimate (hc : Column purse c .R)
    (hp : Points c x.vel)
    (hr : Residual x k₀ (lag c.d) k j)
    (hm : ∀ t ∈ Ico 0 1, ‖k₀ t‖ ≤ z)
    (hw : Warp c.d c.w (rad (-18))) :
    IILe 0 1 k (rad (-16)) := by
  let acc := prim 0 C.last c.d
  have eq (t) (ht : t ∈ Ico (0 : Tm) 1) : acc t = ii 0 t.col c.d :=
    traces_prim _ _ _ t (life_range (epoch_life ht))
  apply (hr.warp z (rad (-18)) hm acc ?_ ?_ ?_ ?_ ?_).mono (by trop [])
  · intro t ht
    rw [eq t ht]
    exact ii_one hc.d (epoch_life ht)
  · intro t ht u hu
    rw [eq t ht, eq u hu, ii_sub]
    exact (norm_ii_le (fun s _ => (c.d.norm_apply_le s).trans hc.d)).trans_eq (mul_one _)
  · intro t ht
    rw [eq t ht, hp.warp]
    exact hw t ht
  · exact fun _ ht => hp.place_zero (hc.x0 (by simp)) (dn_mem (epoch_life ht))
  · intro t ht
    rw [lag, ite_eq_left (dn_mem (epoch_life ht)).1, Age.up, dn, good.up_dn, eq t ht]

variable [Tests.Offer] [Beacon.Price]

lemma remainder (hc : Column purse c l) {b' : Tape}
    (hp : Points c x.vel)
    (hr : Residual x k₀ (lag c.d) k j)
    (hm : ∀ t ∈ Ico 0 1, ‖k₀ t‖ ≤ z)
    (he : Exposure (mainTape x.val) b') :
    Remainder l c k j := by
  have tiny' (hl : l ≠ .R) (t) (ht : t ∈ life) : ‖k t‖ ≤ Ball.tiny := by
    apply (hr.inward _ ht).trans
    rw [hp.warp, hc.d0 hl, lag_zero, hc.w0 hl, MCad.zero_apply]
    trop [hp.place_tiny hc.x (dn_mem ht)]
  constructor
  · intro t ht
    by_cases hl : l = .R
    · subst l
      apply (hr.inward _ ht).trans
      rw [hp.warp, hp.place_zero (hc.x0 (by simp)) (dn_mem ht)]
      change _ ≤ Ball.price
      trop [lag_one hc (dn_mem ht), (c.w.norm_apply_le t).trans hc.w]
    · exact (tiny' hl t ht).trans (tiny_kFee _)
  · intro t ht
    have ha := hp.angle_tiny hc t
    rcases lt_or_ge t 1 with ht' | ht'
    · apply (hr.early_out t ⟨ht.1, ht'⟩ _ (he.outer _ ht)).trans
      exact le_trans (by trop [ha]) (gain_jFee _)
    have hh : t ∈ cavity := ⟨ht', ht.2⟩
    apply (hr.cavity_out t hh).trans
    by_cases hl : l = .R
    · subst l
      change _ ≤ Ball.price
      trop [ha, lag_one hc hh]
    · rw [hc.d0 hl, lag_zero]
      exact le_trans (by trop [ha]) (gain_jFee _)
  · intro hl
    have hn : 0 ≤ Ball.tiny := by trop []
    apply (IILe.of_bound Hyper.slow_zero.moderate slow_last.moderate hn ?_).mono
    · rw [Hyper.col_zero, sub_zero]
      exact mul_le_of_le_one_left hn slow_last.norm_col
    · rw [uIoo_of_le good.last_pos.le]
      exact fun t ht => tiny' hl t ⟨ht.1.le, ht.2⟩
  · rintro rfl
    exact warp_estimate hc hp hr hm

/-! ## Fee -/

variable [Reads] [Tests.Priced] [Sea]

lemma staged_fee (hc : Column purse c l) {y : Dot (Ribbon × Ribbon)} {Y b' : Tape}
    (h : Staged c x y b')
    (hm : ∀ t ∈ Ico 0 1, ‖y.val.1 t‖ ≤ z)
    (hr : Difference c x y Y)
    (hy : Take (fare l) Y (award c.u))
    (hd : l = .K → Debt Y (Registry.h c.k) z)
    (hs : ∀ t ∈ life, ‖outside (sideTape x.vel) t‖ ≤ z)
    (d w : MCad 𝓡) :
    Fee c ⟨y.vel.1, y.vel.2, d, w⟩ l := by
  have r := remainder hc h.points hr hm h.photo.exposure
  have hi := inward_prim hc hy hd
  have restore (t : Tm) {f g : Ribbon} {A m}
      (hr : ‖(f - g) t‖ ≤ A) (hd : ‖g t‖ ≤ A * height m t.col) :
      ‖f t‖ ≤ A * height m t.col := by
    rw [MCad.sub_apply] at hr
    exact um_transfer hd hr
      (le_mul_of_one_le_right ((norm_nonneg _).trans hr) (one_le_height ..))
  constructor
  · exact fun t ht => restore t (r.inward t ht) (inward_fee hc hy ht)
  · exact fun t ht => restore t (r.outward t ht) (outward_fee hc h.points hy hs ht)
  · intro hl
    change IILe _ _ (y.vel.1 - _) _
    rw [← sub_add_sub_cancel y.vel.1 (inward c Y)]
    exact (r.prim hl).add hi
  · rintro rfl hw
    rw [hc.u0 (by simp), map_zero, sub_zero] at hi
    change IILe _ _ y.vel.1 _
    rw [← sub_add_cancel y.vel.1 (inward c Y)]
    exact (r.warp rfl hw).add ((hi.restrict left_mem_uIcc
      (Icc_subset_uIcc ⟨zero_le_one, good.one_lt_last.le⟩)).mono (by trop []))

end Ticketing

open Ticketing

/-! ## The filled table -/

section

wvariable Plateau Receipted Stage TangentLaw Op.Law Rest.Law Beacon.Price
  HarmonicTransfer.FarApart

def orders (f : Film) : Output :=
  ⟨f.beam.vel.1, f.beam.vel.2, f.slotting.vel.2.1, f.slotting.vel.2.2⟩

variable {m : Mode} {f : Film} {c : Case BPort}

wvariable PortObservation.Sharp Reads Registry.Law Tests.Insertion Tests.Priced Tests.Offer
  Tests.Weight.OK

lemma Sweep.fill (hv : Valid m f) (hg : Green m f.head.val) (h : Sweep c f) :
    Rate c (orders f) ∧
    (Mega purse c → ‖f.issue.vel.1‖ ≤ purse) ∧
    (∀ l, Column purse c l → Fee c (orders f) l) ∧
    (Special purse c → Bright (orders f).j) := by
  have hdr := Plateau.header hv hg
  have hq := hdr.toQuiet
  obtain ⟨b', bills⟩ := Receipted.post hv hg h
  have hs : Staged c f.beamIn f.beam b' :=
    ⟨h.points hq hv, straight_rest (hq.pose hv) _ rfl hq.w, bills.photo, Op.Law.read hv.beam⟩
  refine ⟨?_, bills.issue, ?_, ?_⟩
  · -- Slotting tangent.
    have s (t) : lookSlotting f.slotting.vel t = Tangent.slotting c.k c.d t :=
      congrArg (fun x => x.1.1.1) (h.look hq hv t)
    apply slot_rate
    · exact fun t ht => congrArg (fun x => x.2.1) ((s t).trans (ite_eq_left ht))
    · exact fun t ht => congrArg (fun x => x.2.2) ((s t).trans (ite_eq_left ht))
  · intro l hc
    have hm (t) (ht : t ∈ Ico (0 : Tm) 1) :=
      (hdr.mismatch t ht).trans (show _ ≤ z by trop [])
    obtain ⟨C, he, hc', hy, hd⟩ := bills.pay hc
    exact staged_fee hc hs hm (hs.split he hc') hy hd (bills.side hc) _ _
  · intro hsp
    exact hs.bright hsp (bills.glow hsp) (bills.blank hsp).1 (bills.blank hsp).2

wvariable Running Tests.Meter PanelLaw

lemma sharp {p : Fixture} (hp : p.Good) (hg : Green p.mode p.head) :
    Ball.Sharp purse p.plant p.orders := by
  have bill (c : Case BPort) :=
    Sweep.fill (hp.valid c) (by rw [hp.head]; exact hg) (hp.case c)
  refine ⟨purse_mem, fun c => (bill c).1, ?_, fun c => (bill c).2.2.1, fun c => (bill c).2.2.2⟩
  intro c hc
  rw [hp.dyn]
  exact (bill c).2.1 hc

end

theorem table :
    WStep (Receipted Plateau Running PanelLaw ProbeLaw
      Tests.Weight.OK Tests.Priced Tests.Offer Tests.Insertion Tests.Meter
      Beacon.Price Registry.Law Rest.Law Stage TangentLaw
      PortObservation.Reads Op.Law PortObservation.Sharp
      HarmonicTransfer.FarApart)
      (: Resilient) := by
  filter_upwards
  intros
  refine ⟨fun hp hg hq => Weave.ready (ProbeLaw.stamp hp) (sharp hp hg)
    (ProbeLaw.stamp hq)⟩

end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes
