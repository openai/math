module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Local coordinates for echo boxes

Construct canonical lenses. See qecho and the interface in Geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Region

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Rays Set

variable [Zoom]

/-! ## Angular offsets -/

variable {p q r : ℝ}

lemma unit {n} (a : KSph n) : Price 0 a.1 := a.exactPrice_val.price

lemma shift_pos {a b : K} (ha : Low p a) (hp : 0 < a) (hd : High p (b-a)) : 0 < b := by
  have h := hd.abs_lt ha
  rw [abs_of_pos hp, abs_lt] at h
  linarith

lemma unit_dot {n} (a : KSph n) {v} (h : Price q v) :
    Price q (a.1 ⬝ᵥ v) := by simpa only [zero_add] using (unit a).kdot h

lemma unit_dot_shift {n} {a : KSph n} {v} (h : Price q (v-a.1)) :
    Price q ((a.1 ⬝ᵥ v) - 1) := by simpa only [dotProduct_sub, a.2] using unit_dot a h

lemma unit_dot_exact {n} {a : KSph n} {v} (hq : 0 < q) (h : Price q (v-a.1)) :
    ExactPrice 0 (a.1 ⬝ᵥ v) :=
  ExactPrice.one.also ((unit_dot_shift h).high hq)

lemma unit_dot_pos {n} {a : KSph n} {v} (hq : 0 < q) (h : Price q (v-a.1)) :
    0 < a.1 ⬝ᵥ v :=
  shift_pos ExactPrice.one.low zero_lt_one ((unit_dot_shift h).high hq)

lemma scalar {n} (a : KSph n) {c : K} (h : Price q c) :
    Price q (c • a.1) := by simpa only [add_zero] using h.smul (unit a)

lemma to_price {n} {a : KSph n} {v} (h : Price q (v-a.1)) :
    Price q ((KSph.toSph v).1 - a.1) := by
  have ht := scalar (KSph.toSph v) h.krad_sub
  rw [sub_smul, KSph.krad_smul_toSph, KSph.krad_val, one_smul] at ht
  simpa only [sub_sub_sub_cancel_left] using h.sub ht

lemma to_scalar {n} (a : KSph n) {c : K} (hc : 0 < c) : KSph.toSph (c • a.1) = a := by
  have he := KSph.krad_smul_toSph (c • a.1)
  rw [krad_smul, abs_of_pos hc, KSph.krad_val, mul_one] at he
  exact Subtype.ext (smul_right_injective _ hc.ne' he)

def tilt (a : KS2) (w : Vec) := a.1 + cross3 w a.1

lemma tilt_dot (a : KS2) (w) : a.1 ⬝ᵥ tilt a w = 1 := by
  rw [tilt, dotProduct_add, a.2, dot_kcross3_right, add_zero]

lemma tilt_low (a : KS2) (w) : Low 0 (tilt a w) := by
  rintro ⟨_, hq, h⟩
  have ht := unit_dot a h
  rw [tilt_dot] at ht
  exact hq.not_ge (ht.le ExactPrice.one.low)

lemma tilt_shift (a : KS2) {w} (h : Price q w) :
    Price q (tilt a w - a.1) := by
  rw [tilt, add_sub_cancel_left]
  simpa only [add_zero] using h.kcross3 (unit a)

lemma push_zero (a : KS2) : moveN a.1 0 = a := by
  rw [moveN, zero_kcross3, add_zero, KSph.toSph_val_self]

lemma push_add (a w : Vec) (c : K) : moveN a (c • a + w) = moveN a w := by
  rw [moveN, moveN, add_kcross3, smul_kcross3, kcross3_self, smul_zero, zero_add]

lemma orth (a b : Vec) : a ⬝ᵥ diffN a b = 0 := by
  rw [diffN, dotProduct_smul, dot_kcross3_left, smul_zero]

lemma recover_offset (a : KS2) (w) :
    diffN a.1 (moveN a.1 w).1 = w - (a.1 ⬝ᵥ w) • a.1 := by
  have ht := (tilt_low a w).ne_zero
  have hr := ((tilt_low a w).krad).ne_zero
  change diffN _ (KSph.toSph (tilt a w)).1 = _
  rw [KSph.val_toSph ht, diffN, dotProduct_smul, tilt_dot, smul_eq_mul, mul_one, inv_inv, kcross3_smul,
    smul_inv_smul₀ hr, tilt, kcross3_add, kcross3_self, zero_add, kcross3_cross3, a.2, one_smul]

lemma recover_angle {a b : KS2} (h : 0 < a.1 ⬝ᵥ b.1) (c : K) :
    moveN a.1 (c • a.1 + diffN a.1 b.1) = b := by
  rw [push_add, moveN, diffN, smul_kcross3, kcross3_cross3', a.2, one_smul,
    dotProduct_comm b.1, smul_sub, inv_smul_smul₀ h.ne', add_sub_cancel, to_scalar b (inv_pos.mpr h)]

lemma push_price (a : KS2) {w} (h : Price q w) :
    Price q ((moveN a.1 w).1 - a.1) :=
  to_price (tilt_shift a h)

lemma cross_price {a : KS2} {v} (h : Price q (v-a.1)) :
    Price q (cross3 a.1 v) := by
  have e := (unit a).kcross3 h
  rwa [zero_add, kcross3_sub, kcross3_self, sub_zero] at e

lemma offset_price {a b : KS2} (hq : 0 < q) (h : Price q (b.1-a.1)) :
    Price q (diffN a.1 b.1) :=
  (unit_dot_exact hq h).inv_smul_price_iff.mpr (by rw [add_zero]; exact cross_price h)

def crossLin : Vec →ₗ[K] Vec →ₗ[K] Vec :=
  LinearMap.mk₂ K cross3 add_kcross3 (fun _ _ _ => smul_kcross3 ..)
    kcross3_add (fun _ _ _ => kcross3_smul ..)

variable {X S : Type} [Reps X S] {U : Set X}

lemma lifts_cross {a b : X → Vec} (ha : LiftsOn a U) (hb : LiftsOn b U) :
    LiftsOn (fun i => cross3 (a i) (b i)) U :=
  let ⟨f, h⟩ := ha; let ⟨v, g⟩ := hb
  ⟨fun i => cross3 (f i) (v i), fun _ hi _ hr => (h hi hr).cross3 (g hi hr)⟩

lemma lifts_dot {n} {a b : X → Fin n → K} (ha : LiftsOn a U) (hb : LiftsOn b U) :
    LiftsOn (fun i => a i ⬝ᵥ b i) U :=
  let ⟨f, h⟩ := ha; let ⟨v, g⟩ := hb
  ⟨fun i => f i ⬝ᵥ v i, fun _ hi _ hr => (h hi hr).kdot (g hi hr)⟩

lemma push_lifts {a : X → KS2} {w : X → Vec} (ha : LiftsOn a U) (hw : LiftsOn w U) :
    LiftsOn (fun i => moveN (a i).1 (w i)) U :=
  liftsOn_toSph.comp (ha.ksph_val.add (lifts_cross hw ha.ksph_val))
    fun _ _ => (tilt_low _ _).ne_zero

lemma offset_lifts {a b : X → Vec} (ha : LiftsOn a U) (hb : LiftsOn b U)
    (h : ∀ i ∈ U, a i ⬝ᵥ b i ≠ 0) :
    LiftsOn (fun i => diffN (a i) (b i)) U :=
  ((lifts_dot ha hb).inv h).smul (lifts_cross ha hb)

lemma push_arc [KGeom] {a : K → KS2} {w : K → Vec} (ha : Arc a) (hw : Arc w)
    (h : ∀ t ∈ delta, Price 0 (w t)) :
    Arc (fun t => moveN (a t).1 (w t)) :=
  (ha.ksph_val.add (hw.bilinear ha.ksph_val crossLin)).toSph
    fun _ ht => ⟨(unit _).also (tilt_shift _ (h _ ht)), tilt_low _ _⟩

lemma offset_arc [ArcTheory] {a b : K → Vec} (ha : Arc a) (hb : Arc b)
    (h : ∀ t ∈ delta, ExactPrice q (a t ⬝ᵥ b t)) :
    Arc (fun t => diffN (a t) (b t)) :=
  ((ha.kdot hb).inv (fun _ ht => (h _ ht).price) (h _ zero_mem_delta).low).smul
    (ha.bilinear hb crossLin)

/-! ## Neighborhoods -/

variable {x y z : KESU} {L : K → K}
local notation "s" => Rays.s
lemma weighted_angle (h : Price p (y.2.1 - x.2.1)) :
    Price p (s x • (n y - n x)) := by
  rw [smul_sub]
  refine Price.sub_trans (b := s y • n y) ?_ ?_
  · rw [← sub_smul]
    simpa only [add_zero] using (price_s_sub h.chi_sub).sub_symm.smul (price_n _)
  · rw [s_smul_n, s_smul_n]; exact h.imQ

lemma priced_angle {a : ℝ} (hs : ExactPrice a (s x)) (h : Price (p+a) (y.2.1 - x.2.1)) :
    Price p (n y - n x) := by
  simpa only [inv_smul_smul₀ hs.ne_zero] using hs.inv_smul_price_iff.mpr (weighted_angle h)

lemma close_to_box (hL : Width L) (hu : ∀ σ, Low q (L (co x σ))) (hc : kClose (p+q) y x) :
    Adj L p x y := by
  change Price _ (_ - _) ∧ Price _ (_ - _) at hc
  by_cases hx : Core L x
  · obtain ⟨a, ht⟩ := hL.exactAt x.1
    have le : p+a ≤ p+q := by
      gcongr; exact (hx.exact_co hL ht .plus).price.le (hu _)
    exact (Adj.core_at_iff hx ht).mpr ⟨hc.1.mono le, hc.2.mono le⟩
  · obtain ⟨a, hs⟩ := exists_exact (s_ne hx)
    have le : p+a ≤ p+q := by
      gcongr; exact (polar_co hx hL hs .plus).le (hu _)
    refine Adj.of_polar hx (fun σ => ?_) (priced_angle hs (hc.2.mono le))
    simpa only [add_sub_cancel_right] using (price_co_sub hc.1 hc.2.chi_sub σ).div (hu σ)

lemma close_box (hL : Width L) (hu : ∀ t, Price (-q) (L t)⁻¹) (hc : kClose (p+q) x y) :
    Adj L p x y := by
  refine close_to_box hL (q := q) ?_ ⟨Price.sub_symm hc.1, Price.sub_symm hc.2⟩
  intro σ
  obtain ⟨_, ht⟩ := hL.exactAt (co x σ)
  exact ht.low.mono (neg_le_neg_iff.mp ((hu _).le ht.inv.low))

lemma collar (hL : Width L) (x : KESU) (p : ℝ) :
    ∃ r, ∀ y ∈ near L x, ∀ z ∈ kBall r y, Adj L p y z := by
  obtain ⟨a, ha⟩ := hL.exactAt (co x .plus)
  obtain ⟨b, hb⟩ := hL.exactAt (co x .minus)
  refine ⟨p + max a b, ?_⟩
  rintro y ⟨_, hq, hy⟩ z ⟨_, hr, hz⟩
  refine close_to_box hL (q := max a b) ?_ ⟨Price.mono hz.1 hr.le, Price.mono hz.2 hr.le⟩
  intro σ; cases σ
  · exact (hy.exact_co hL hq _ ha).low.mono (le_max_left ..)
  · exact (hy.exact_co hL hq _ hb).low.mono (le_max_right ..)

lemma wide_patch (hL : Width L) (hp : 0 < p) (x : KESU) :
    ∃ r, kThick r (patchSet L p x) ⊆ patchSet L p x :=
  let ⟨_, h⟩ := collar hL x p
  ⟨_, fun _ ⟨_, hy, hz⟩ => Adj.trans hy hL hp (h _ (patch_subset hp hy) _ hz)⟩

lemma wide_near (hL : Width L) (x : KESU) :
    ∃ r, kThick r (near L x) ⊆ near L x :=
  let ⟨_, h⟩ := collar hL x 1
  ⟨_, fun _ ⟨_, hy, hz⟩ => near_trans hL hy ⟨1, zero_lt_one, h _ hy _ hz⟩⟩

/-- Canonical lenses also have a direct comparison with adjacency. -/
structure Sharp (L : K → K) (p : ℝ) (x : KESU) (F : Patch → KESU) (B : KESU → Patch) :
    Prop where
  width : Width L
  pos : 0 < p
  push {q : ℝ} : 0 < q → ∀ {u}, Price (q-p) u → Adj L q x (F u)
  pop {q : ℝ} : 0 < q → ∀ {y}, Adj L q x y → Price (q-p) (B y)
  left : LeftInvOn B F (disc (-p) 0)
  right : LeftInvOn F B (near L x)
  lifts : LiftsOn F (disc (-p) 0)
  lifts' : LiftsOn B (near L x)
  hol : Hol F (disc (-p) 0)
  hol' : Hol B (near L x)

omit [Zoom] in
lemma big {A : Type} [AddCommGroup A] [Prices A] {u : A} :
    u ∈ disc (-p) 0 ↔ ∃ q, 0 < q ∧ Price (q-p) u := by
  change High _ (u-0) ↔ _
  rw [sub_zero]
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r+p, by linarith, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨_, hq, h⟩; exact ⟨_, by linarith, h⟩

lemma Sharp.lens {F B} (h : Sharp L p x F B) : Lens L p x F B :=
  { h with
    zero := by
      have e : B x = 0 := by
        by_contra hn
        obtain ⟨r, hr⟩ := exists_exact hn
        obtain ⟨q, hq⟩ := exists_gt (max (r+p) 0)
        have hl := (h.pop ((le_max_right ..).trans_lt hq) (.refl _)).le hr.low
        linarith [(le_max_left ..).trans_lt hq]
      exact e ▸ (h.right (mem_near ..))
    maps := fun _ hu =>
      let ⟨_, hq, hs⟩ := big.mp hu; ⟨_, hq, h.push hq hs⟩
    maps' := fun _ ⟨_, hq, hy⟩ => big.mpr ⟨_, hq, h.pop hq hy⟩ }

lemma exact_span {t} (ht : ExactPrice q (L t)) :
    ExactPrice (p+q) (spanAt L p t) := ExactPrice.mon p |>.mul ht

lemma span_ne (hL : Width L) (p t) : spanAt L p t ≠ 0 :=
  mul_ne_zero (mon_pos _).ne' (hL.pos _).ne'

/-! ## Cartesian coordinates -/

namespace XYZ
variable {v w : Vec}

def root (b : K) (v : Vec) :=
  let t := K.sqrt (1 - v ⬝ᵥ v)
  if b < 0 then -t else t

lemma tiny (hv : High 0 v) : High 0 ((1 - v ⬝ᵥ v) - 1) := by
  obtain ⟨_, hq, h⟩ := hv
  rw [sub_right_comm, sub_self, zero_sub]
  exact ((h.kdot h).neg.high (by linarith))

lemma ok (hv : High 0 v) : 0 < 1 - v ⬝ᵥ v :=
  shift_pos ExactPrice.one.low zero_lt_one (tiny hv)

lemma exact (hv : High 0 v) : ExactPrice 0 (1 - v ⬝ᵥ v) :=
  ExactPrice.one.also (tiny hv)

lemma sq (hv : High 0 v) (b) : root b v ^ 2 = 1 - v ⬝ᵥ v := by
  simp only [root]; split <;> simp [K.sq_sqrt (ok hv).le]

lemma unit_root (hv : High 0 v) (b) :
    (packQ v (root b v)) ⬝ᵥ (packQ v (root b v)) = 1 := by
  rw [kdot_Q, imQ_packQ, reQ_packQ, ← pow_two, sq hv]; ring

lemma val (hv : High 0 v) (b) :
    (fromXYZ b v).1 = packQ v (root b v) :=
  congrArg Subtype.val (KSph.toSph_val_self ⟨_, unit_root hv b⟩)

lemma xyz (hv : High 0 v) (b) : KS3.xyz (fromXYZ b v) = v :=
  (congrArg imQ (val hv b)).trans (imQ_packQ ..)

lemma side (hv : High 0 v) (b) : KS3.z (fromXYZ b v) < 0 ↔ b < 0 := by
  rw [show KS3.z (fromXYZ b v) = _ from
    (congrArg reQ (val hv b)).trans (reQ_packQ ..)]
  have hp := K.sqrt_pos.mpr (ok hv)
  simp only [root]
  split
  · exact iff_of_true (neg_lt_zero.mpr hp) ‹_›
  · exact iff_of_false hp.asymm ‹_›

lemma inv {b} {y : KS3} (hb : KS3.z y < 0 ↔ b < 0) : fromXYZ b y.xyz = y := by
  have hs : 1 - y.xyz ⬝ᵥ y.xyz = y.z ^ 2 := by
    rw [← krad_sq]; linarith [y.sq_xyz_add_sq_z]
  have hz : root b y.xyz = y.z := by
    simp only [root, hs, K.sqrt_sq_eq_abs, ←hb]
    split
    · rw [abs_of_neg ‹_›, neg_neg]
    · exact abs_of_nonneg (not_lt.mp ‹_›)
  change KSph.toSph (packQ _ (root ..)) = _
  rw [hz, KS3.xyz, KS3.z, packQ_imQ_reQ, KSph.toSph_val_self]

lemma price {x y : KS3} (hz : Low 0 x.z)
    (hs : y.z < 0 ↔ x.z < 0) (hv : Price p (y.xyz-x.xyz)) :
    Price p (y.1-x.1) := by
  have hn : Low 0 (y.z+x.z) := by
    refine hz.of_abs_le ?_
    by_cases h : x.z < 0
    · rw [abs_of_neg h, abs_of_neg (add_neg (hs.mpr h) h)]; linarith [hs.mpr h]
    · have hy := not_lt.mp (hs.not.mpr h)
      rw [abs_of_nonneg (not_lt.mp h), abs_of_nonneg (add_nonneg hy (not_lt.mp h))]; linarith
  have he : (y.z-x.z)*(y.z+x.z) =
      -(krad y.xyz-krad x.xyz)*(krad y.xyz+krad x.xyz) := by
    linear_combination y.sq_xyz_add_sq_z - x.sq_xyz_add_sq_z
  refine .of_imQ_reQ hv ?_
  change Price p (y.z-x.z)
  have hc := (hv.krad_sub.neg.mul (y.price_xyz.krad.add x.price_xyz.krad)).div hn
  rwa [← he, mul_div_cancel_right₀ _ hn.ne_zero, add_sub_cancel_right] at hc

def pack : (Vec × K) →ₗ[K] (Fin 4 → K) where
  toFun z := packQ z.1 z.2
  map_add' _ _ := kpackQ_add ..
  map_smul' _ _ := kpackQ_smul ..

lemma lifts (b) {u : X → Vec} (hu : LiftsOn u U) (h : ∀ i ∈ U, High 0 (u i)) :
    LiftsOn (fun i => fromXYZ b (u i)) U := by
  have hz : LiftsOn (fun i => root b (u i)) U := by
    have h0 := ((LiftsOn.const 1).sub (lifts_dot hu hu)).sqrt
    simp only [root]; split
    · exact h0.neg
    · exact h0
  refine liftsOn_toSph.comp ((hu.pair hz).linear pack) ?_
  intro i hi
  have he : packQ (u i) (root b (u i)) ≠ 0 :=
    (KSph.exactPrice_val (⟨_, unit_root (h i hi) b⟩ : KS3)).ne_zero
  exact he

lemma arc [ElemTheory] (b) {u : K → Vec} (hu : Arc u) (h : ∀ i ∈ delta, High 0 (u i)) :
    Arc (fun i => fromXYZ b (u i)) := by
  have hz : Arc (fun i => root b (u i)) := by
    have e i hi := exact (h i hi)
    have e0 := e 0 zero_mem_delta
    have h0 := ((Arc.const _).sub (hu.kdot hu)).sqrt e0.low
      (fun i hi => (e i hi).price.sub e0.price)
    simp only [root]; split
    · exact h0.neg
    · exact h0
  exact KSph.arc_iff.mpr (((hu.pair hz).linear pack).congr fun i hi => (val (h i hi) b).symm)

end XYZ

/-- Broad notion of Cartesian regime; useful at overlap with polar. -/
structure Pole (L : K → K) (x : KESU) (a : ℝ) : Prop where
  width : Width L
  axis : High 0 (s x)
  radius : Price a (s x)
  center : ExactPrice a (L x.1)
  ray (σ) : ExactPrice a (L (co x σ))

lemma core_pole (hL : Width L) (hx : Core L x) : ∃ a, Pole L x a :=
  let ⟨_, ht⟩ := hL.exactAt x.1
  ⟨_, hL, hx.high_s_zero hL, (hx.high_s ht).price, ht, hx.exact_co hL ht⟩

variable {a : ℝ} {u : Patch}

namespace Pole
variable (h : Pole L x a)
include h

lemma close : Adj L q x y ↔ kClose (q+a) y x :=
  ⟨fun hy => ⟨hy.price_time h.width (fun σ => (h.ray σ).price),
    hy.price_val h.width h.radius h.center.price⟩,
   close_to_box h.width (fun σ => (h.ray σ).low)⟩

lemma stable (hy : y ∈ near L x) : Pole L y a := by
  obtain ⟨_, hq, hy⟩ := hy
  have hs := hy.price_s h.width (fun σ => (h.ray σ).price)
  have ha := (h.width.price _).le h.center.low
  have ht := hy.price_time h.width (fun σ => (h.ray σ).price)
  exact ⟨h.width, h.axis.also (hs.high (by linarith)), h.radius.also (hs.mono (by linarith)),
    h.width.exact_of_sub h.center (ht.high (by linarith)), fun σ => hy.exact_co h.width hq σ (h.ray σ)⟩

lemma height : ExactPrice 0 x.z := exact_z h.axis

lemma xyz : High 0 (KS3.xyz x.2) := by rw [← high_krad_iff, ← s_eq]; exact h.axis

lemma side (hy : y ∈ near L x) : y.z < 0 ↔ x.z < 0 := by
  have hy' := h.stable hy
  obtain ⟨_, hq, hy⟩ := hy
  have hd := ((hy.price_val_base h.width).reQ).high hq
  change High 0 (y.z-x.z) at hd
  by_cases hx : 0 < x.z
  · exact iff_of_false (shift_pos h.height.low hx hd).asymm hx.asymm
  · refine iff_of_true ?_ ((not_lt.mp hx).lt_of_ne h.height.ne_zero)
    exact (not_lt.mp (fun h' => hx (shift_pos hy'.height.low h' hd.sub_symm))).lt_of_ne
      hy'.height.ne_zero

lemma input (hu : u ∈ disc (-p) 0) :
    High 0 (KS3.xyz x.2 + spanAt L p x.1 • u.2) := by
  obtain ⟨_, hq, hu⟩ := big.mp hu
  have ha := (h.width.price _).le h.center.low
  exact h.xyz.add (((exact_span h.center).price.smul hu.2).high (by linarith))

lemma xyz_cart (hu : u ∈ disc (-p) 0) :
    KS3.xyz (cartMap L p x u).2 = KS3.xyz x.2 + spanAt L p x.1 • u.2 :=
  XYZ.xyz (h.input hu) _

lemma sharp [ElemTheory] [KGeom] (hp : 0 < p) :
    Sharp L p x (cartMap L p x) (cartIn L p x) where
  width := h.width
  pos := hp
  push hq u hu := by
    have hd := big.mpr ⟨_, hq, hu⟩
    have hs := (exact_span (p := p) h.center).price
    refine h.close.mpr ⟨?_, XYZ.price h.height.low (XYZ.side (h.input hd) _) ?_⟩
    · change Price _ (_ - _)
      dsimp [cartMap]
      rw [add_sub_cancel_left]; exact (hs.mul hu.1).mono (by linarith)
    · rw [h.xyz_cart hd, add_sub_cancel_left]; exact (hs.smul hu.2).mono (by linarith)
  pop _ y hy := by
    have hs := exact_span (p := p) h.center
    have hc := h.close.mp hy
    exact ⟨hs.div_price_iff.mpr (Price.mono hc.1 (by linarith)),
      hs.inv_smul_price_iff.mpr ((Price.imQ hc.2).mono (by linarith))⟩
  left u hu := by
    have hn := span_ne h.width p x.1
    rw [cartIn, h.xyz_cart hu, add_sub_cancel_left, inv_smul_smul₀ hn, cartMap]
    simp [hn]
  right y hy := by
    have hn := span_ne h.width p x.1
    dsimp [cartMap, cartIn]
    rw [mul_div_cancel₀ _ hn, add_sub_cancel, smul_inv_smul₀ hn, add_sub_cancel,
      XYZ.inv (h.side hy)]
  lifts :=
    ((LiftsOn.const _).add ((LiftsOn.const _).mul (LiftsOn.id.fst))).pair
      (XYZ.lifts _ ((LiftsOn.const _).add ((LiftsOn.const _).smul LiftsOn.id.snd))
        fun _ hu => h.input hu)
  lifts' :=
    ((LiftsOn.id.fst.sub (.const _)).div (.const _) (fun _ _ => span_ne h.width _ _)).pair
      ((LiftsOn.const _).smul
        ((tightZ_xyz.lifts_univ.comp LiftsOn.id.snd fun _ _ => mem_univ _).sub (.const _)))
  hol := fun _ hu hm =>
    ((Arc.const _).add ((Arc.const _).mul hu.fst)).pair
      (XYZ.arc _ ((Arc.const _).add ((Arc.const _).smul hu.snd))
        fun _ ht => h.input (hm ht))
  hol' := by
    intro y hy _
    simp only [cartIn, div_eq_mul_inv]
    exact ((hy.fst.sub (.const _)).mul (.const _)).pair
      ((Arc.const _).smul ((tightZ_xyz.hol_univ hy.snd fun _ _ => mem_univ _).sub (.const _)))

end Pole

/-! ## Polar coordinates (including rim variant) -/

def angle (x : KESU) := KSph.toSph (KS3.xyz x.2)

lemma xyz_ne (hx : s x ≠ 0) : KS3.xyz x.2 ≠ 0 :=
  krad_eq_zero.not.mp (by rwa [← s_eq])

lemma angle_val (hx : s x ≠ 0) : (angle x).1 = n x := by
  rw [angle, KSph.val_toSph (xyz_ne hx), ← s_eq]; rfl

lemma on_polar (hL : Width L) (hx : ¬ Core L x) (hs : ExactPrice a (s x))
    (hy : y ∈ near L x) : ExactPrice a (s y) :=
  let ⟨_, hq, hy⟩ := hy; hy.exact_s hL hq hx hs

lemma lifts_polar {f : X → K} {g : X → KS2} (hf : LiftsOn f U) (hg : LiftsOn g U) :
    LiftsOn (fun i => KS3.polar (f i) (g i)) U :=
  let ⟨F, h⟩ := hf; let ⟨G, k⟩ := hg
  ⟨fun i => S3.polar (F i) (G i), fun _ hi _ hr => (h hi hr).polar (k hi hr)⟩

lemma lifts_chi {f : X → KESU} (hf : LiftsOn f U) :
    LiftsOn (fun i => χ (f i)) U :=
  let ⟨F, h⟩ := hf
  ⟨fun i => S3.chi (F i).2, fun _ hi _ hr => (h hi hr).snd.chi⟩

lemma sexact (hs : ExactPrice a (s x)) : ExactPrice a (KS3.xyz x.2) := by
  rwa [← exactPrice_krad_iff, ← s_eq]

lemma arc_chi [KPolarAPI] {f : K → KESU} (hf : Arc f)
    (h : ∀ t ∈ delta, ExactPrice a (s (f t))) :
    Arc (fun t => χ (f t)) := hf.snd.chi (fun t ht => sexact (h t ht))

section
variable [KGeom]

lemma lifts_angle {f : X → KESU} (hf : LiftsOn f U) (h : ∀ i ∈ U, s (f i) ≠ 0) :
    LiftsOn (fun i => angle (f i)) U :=
  liftsOn_toSph.comp (tightZ_xyz.lifts_univ.comp hf.snd fun _ _ => mem_univ _)
    fun _ hi => xyz_ne (h _ hi)

lemma lifts_n {f : X → KESU} (hf : LiftsOn f U) (h : ∀ i ∈ U, s (f i) ≠ 0) :
    LiftsOn (fun i => n (f i)) U :=
  (lifts_angle hf h).ksph_val.congr fun _ hi => angle_val (h _ hi)

lemma arc_angle {f : K → KESU} (hf : Arc f)
    (h : ∀ t ∈ delta, ExactPrice a (s (f t))) :
    Arc (fun t => angle (f t)) :=
  (tightZ_xyz.hol_univ hf.snd (fun _ _ => mem_univ _)).toSph
    (fun t ht => sexact (h t ht))

lemma arc_n {f : K → KESU} (hf : Arc f)
    (h : ∀ t ∈ delta, ExactPrice a (s (f t))) :
    Arc (fun t => n (f t)) :=
  (arc_angle hf h).ksph_val.congr fun _ hi => angle_val (h _ hi).ne_zero

end

structure Frame (L : K → K) (p : ℝ) (x : KESU) (i : Bool) : Prop where
  width : Width L
  pos : 0 < p
  polar : ¬ Core L x
  rim : i = true → Rim L p x

namespace Frame

/-- The two longitudinal coordinates. In the rim variant, normal first. -/
def coord : Bool → KESU → Dir → K
  | false => co
  | true => fun x => (fun | .plus => χ x | .minus => x.1)

def site : Bool → KESU → Dir → K
  | false => co
  | true => fun x _ => mid x

def radius : Bool → (Dir → K) → K
  | false, b => (b .minus - b .plus) / 2
  | true, b => b .plus

def clock : Bool → (Dir → K) → K
  | false, b => (b .plus + b .minus) / 2
  | true, b => b .minus

def write (i : Bool) (b : Dir → K) (a : KS2) : KESU :=
  (clock i b, KS3.polar (radius i b) a)

lemma rd (i : Bool) (x) : radius i (coord i x) = χ x := by
  cases i
  · simp only [radius, coord, co_plus, co_minus]; ring
  · rfl

lemma ck (i : Bool) (x) : clock i (coord i x) = x.1 := by
  cases i
  · simp only [clock, coord, co_plus, co_minus]; ring
  · rfl

lemma made (i : Bool) (x) : write i (coord i x) (angle x) = x := by
  rw [write, rd, ck]
  exact Prod.ext rfl (KS3.polar_chi _)

variable {i : Bool} {b : Dir → K}

lemma reads (hr : radius i b ∈ Ioo 0 K.pi) (a : KS2) :
    coord i (write i b a) = b := by
  have h : χ (write i b a) = radius i b := KS3.chi_polar _ hr.1.le hr.2.le
  funext σ
  cases i
  · cases σ
    · rw [coord, co_plus, h]; simp only [write, clock, radius]; ring
    · rw [coord, co_minus, h]; simp only [write, clock, radius]; ring
  · cases σ
    · exact h
    · rfl

lemma rd_price {c} (h : ∀ σ, Price q (b σ - c σ)) :
    Price q (radius i b - radius i c) := by
  cases i
  · rw [radius, radius, ← sub_div, sub_sub_sub_comm]
    simpa only [sub_zero] using ((h .minus).sub (h .plus)).div exactPrice_two.low
  · exact h .plus

lemma in_range (hs : Low a (s x)) (h : High a (radius i b - χ x)) :
    radius i b ∈ Ioo 0 K.pi := by
  have hf := h.abs_lt hs
  rw [abs_of_nonneg (s_nonneg _), abs_lt] at hf
  have ht : s x ≤ χ x :=
    le_trans (le_abs_self _) ((K.abs_sin_le_abs _).trans (abs_of_nonneg (χ_nonneg x)).le)
  have hp : s x ≤ K.pi - χ x := by
    rw [Rays.s, ← K.sin_pi_sub]
    exact le_trans (le_abs_self _) ((K.abs_sin_le_abs _).trans
      (abs_of_nonneg (sub_nonneg.mpr (χ_le_pi x))).le)
  constructor <;> linarith

def code (x : KESU) (u : Patch) : Dir → K
  | .plus => u.1
  | .minus => n x ⬝ᵥ u.2

lemma code_price (x : KESU) (h : Price q u) (σ) : Price q (code x u σ) := by
  cases σ
  · exact h.1
  · exact ((price_n x).kdot h.2).mono (zero_add _).ge

section

def span (L p x i) (σ) := spanAt L p (site i x σ)

def step (L p x i) (u : Patch) (σ) := coord i x σ + span L p x i σ * code x u σ

def push (L p x i) (u : Patch) := write i (step L p x i u) (moveN (n x) (mon p • u.2))

def diff (L p x i) (y : KESU) (σ) := (coord i y σ - coord i x σ) / span L p x i σ

def pop (L : K → K) (p : ℝ) (x : KESU) (i : Bool) (y : KESU) : Patch :=
  (diff L p x i y .plus,
    diff L p x i y .minus • n x + (mon p)⁻¹ • diffN (n x) (n y))

end

local notation "W" => span L p x i
local notation "S₁" => step L p x i
local notation "F" => push L p x i
local notation "D" => diff L p x i
local notation "G" => pop L p x i

lemma diff_price {σ} (ha : ExactPrice a (L (site i x σ))) :
    Price (q-p) (D y σ) ↔ Price (q+a) (coord i y σ-coord i x σ) := by
  rw [diff, span, (exact_span ha).div_price_iff, show q-p+(p+a)=q+a by ring]

variable (h : Frame L p x i)
include h

lemma nz (σ) : W σ ≠ 0 := span_ne h.width _ _

lemma site_co {σ} (ha : ExactPrice a (L (site i x σ))) : ExactPrice a (L (co x σ)) := by
  cases i
  · exact ha
  · exact (h.rim rfl).exact_co h.width h.pos ha σ

lemma pos_site (hs : ExactPrice a (s x)) (σ) : Price (p+a) (W σ) := by
  obtain ⟨b, hb⟩ := h.width.exactAt (site i x σ)
  exact (exact_span hb).price.mono (by
    gcongr; exact (polar_co h.polar h.width hs σ).le (h.site_co hb).low)

lemma forward (hy : Adj L q x y) (σ) : Price (q-p) (D y σ) := by
  obtain ⟨_, ha⟩ := h.width.exactAt (site i x σ)
  rw [diff_price ha]
  cases i
  · exact hy.price_co h.width ha.price
  · have hc := fun j => ((h.rim rfl).exact_co h.width h.pos ha j).price
    cases σ
    · exact hy.price_χ h.width hc
    · exact hy.price_time h.width hc

lemma backward (hd : ∀ σ, Price (q-p) (D y σ)) (hn : Price q (n y - n x)) :
    Adj L q x y := by
  refine Adj.of_polar h.polar (fun σ => ?_) hn
  obtain ⟨_, ha⟩ := h.width.exactAt (site i x σ)
  rw [(h.site_co ha).div_price_iff]
  cases i
  · exact (diff_price ha).mp (hd σ)
  · exact price_co_sub ((diff_price (i := true) (σ := .minus) ha).mp (hd .minus))
      ((diff_price (i := true) (σ := .plus) ha).mp (hd .plus)) σ

lemma active : s x ≠ 0 := s_ne h.polar

lemma angle : (Region.angle x).1 = n x := angle_val h.active

lemma range (hu : u ∈ disc (-p) 0) : radius i (S₁ u) ∈ Ioo 0 K.pi := by
  obtain ⟨a, hs⟩ := exists_exact h.active
  obtain ⟨q, hq, hu⟩ := big.mp hu
  refine in_range hs.low ⟨q+a, by linarith, ?_⟩
  rw [← rd i x]
  exact rd_price fun σ => by
    rw [step, add_sub_cancel_left]
    exact ((h.pos_site hs σ).mul (code_price x hu σ)).mono (by linarith)

lemma coord_push (hu : u ∈ disc (-p) 0) : coord i (F u) = S₁ u :=
  reads (h.range hu) _

lemma n_push (hu : u ∈ disc (-p) 0) : n (F u) = (moveN (n x) (mon p • u.2)).1 :=
  n_polar _ _ _ (h.range hu).1 (h.range hu).2

lemma diff_push (hu : u ∈ disc (-p) 0) (σ) : D (F u) σ = code x u σ := by
  rw [diff, h.coord_push hu, step, add_sub_cancel_left, mul_div_cancel_left₀ _ (h.nz σ)]

lemma pop_code (y σ) : code x (G y) σ = D y σ := by
  cases σ
  · rfl
  · dsimp only [code, pop]
    rw [dotProduct_add, dotProduct_smul, dot_n h.active, dotProduct_smul, orth, smul_zero, add_zero,
      smul_eq_mul, mul_one]

lemma step_pop (y) : S₁ (G y) = coord i y := by
  funext σ
  rw [step, h.pop_code, diff, mul_div_cancel₀ _ (h.nz σ), add_sub_cancel]

lemma left (hu : u ∈ disc (-p) 0) : G (F u) = u := by
  rw [pop, h.n_push hu, h.diff_push hu, h.diff_push hu]
  refine Prod.ext rfl ?_
  dsimp only [code]
  rw [← h.angle, recover_offset, dotProduct_smul, smul_eq_mul, mul_smul, smul_sub,
    inv_smul_smul₀ (mon_pos _).ne', inv_smul_smul₀ (mon_pos _).ne', add_sub_cancel]

lemma ny (hy : y ∈ near L x) : (Region.angle y).1 = n y :=
  let ⟨_, hq, hy⟩ := hy; angle_val (s_ne (hy.polar_right h.width hq h.polar))

lemma dot (hy : y ∈ near L x) :
    0 < n x ⬝ᵥ n y ∧ ExactPrice 0 (n x ⬝ᵥ n y) := by
  obtain ⟨_, hq, hy⟩ := hy
  have h' := hy.price_n h.polar
  rw [← h.angle] at h' ⊢
  exact ⟨unit_dot_pos hq h', unit_dot_exact hq h'⟩

lemma right (hy : y ∈ near L x) : F (G y) = y := by
  rw [push, h.step_pop]
  have hd := (h.dot hy).1
  dsimp only [pop]
  rw [← h.angle, ← h.ny hy] at hd ⊢
  rw [smul_add, smul_inv_smul₀ (mon_pos _).ne', smul_smul, recover_angle hd, made]

omit h in
lemma m_price (hu : Price (q-p) u) : Price q (mon p • u.2) :=
  ((Price.mon p).smul hu.2).mono (by linarith)

lemma out (hq : 0 < q) (hu : Price (q-p) u) : Adj L q x (F u) := by
  have hd := big.mpr ⟨_, hq, hu⟩
  refine h.backward (fun σ => by rw [h.diff_push hd]; exact code_price x hu σ) ?_
  rw [h.n_push hd, ← h.angle]
  exact push_price _ (m_price hu)

lemma back (hq : 0 < q) (hy : Adj L q x y) : Price (q-p) (G y) := by
  have hn := hy.price_n h.polar
  rw [pop]
  rw [← h.angle, ← h.ny ⟨_, hq, hy⟩] at hn ⊢
  exact ⟨h.forward hy _,
    (scalar _ (h.forward hy _)).add
      ((ExactPrice.mon p).inv_smul_price_iff.mpr (by
        rw [sub_add_cancel]; exact offset_price hq hn))⟩

section
omit h

lemma lifts_write (i : Bool) {b : X → Dir → K} {g : X → KS2}
    (hb : ∀ σ, LiftsOn (fun t => b t σ) U) (hg : LiftsOn g U) :
    LiftsOn (fun t => write i (b t) (g t)) U := by
  cases i
  · unfold write
    simp only [clock, radius, div_eq_mul_inv]
    exact (((hb _).add (hb _)).mul (.const _)).pair
      (lifts_polar (((hb _).sub (hb _)).mul (.const _)) hg)
  · exact (hb .minus).pair (lifts_polar (hb .plus) hg)

lemma arc_write [KPolarAPI] {b : K → Dir → K} {g : K → KS2}
    (hb : ∀ σ, Arc (fun t => b t σ)) (hg : Arc g)
    (hr : ∀ t ∈ delta, radius i (b t) ∈ Ioo 0 K.pi) :
    Arc (fun t => write i (b t) (g t)) := by
  have hp t ht := (Price.real Real.pi).of_le (hr t ht).1.le (hr t ht).2.le
  unfold write
  refine Arc.pair ?_ (Arc.polar ?_ hg fun t ht => (hp t ht).sub (hp 0 zero_mem_delta))
  · cases i
    · simp only [clock, div_eq_mul_inv]; exact ((hb _).add (hb _)).mul (.const _)
    · exact hb .minus
  · cases i
    · simp only [radius, div_eq_mul_inv]; exact ((hb _).sub (hb _)).mul (.const _)
    · exact hb .plus

lemma lifts_coord (i) {f : X → KESU} (hf : LiftsOn f U) (σ) :
    LiftsOn (fun t => coord i (f t) σ) U := by
  cases i
  · exact hf.fst.sub ((LiftsOn.const _).mul (lifts_chi hf))
  · cases σ; exact lifts_chi hf; exact hf.fst

lemma arc_coord [KPolarAPI] (i) {f : K → KESU} (hf : Arc f)
    (hs : ∀ t ∈ delta, ExactPrice a (s (f t))) (σ) :
    Arc (fun t => coord i (f t) σ) := by
  cases i
  · exact hf.fst.sub ((Arc.const _).mul (arc_chi hf hs))
  · cases σ; exact arc_chi hf hs; exact hf.fst

end

lemma lifts : Lifts F := by
  unfold push
  rw [← h.angle]
  refine lifts_write _ (fun σ => ?_)
    (push_lifts (.const _) ((LiftsOn.const _).smul LiftsOn.id.snd))
  refine (LiftsOn.const _).add ((LiftsOn.const _).mul ?_)
  cases σ
  · exact LiftsOn.id.fst
  · exact lifts_dot (.const _) LiftsOn.id.snd

variable [KGeom]

lemma hol [KPolarAPI] : Hol F (disc (-p) 0) := by
  intro f hf hm
  unfold push
  rw [← h.angle]
  refine arc_write (fun σ => ?_) (push_arc (.const _) ((Arc.const _).smul hf.snd)
    (fun t ht => ?_)) (fun _ ht => h.range (hm ht))
  · refine (Arc.const _).add ((Arc.const _).mul ?_)
    cases σ
    · exact hf.fst
    · exact (Arc.const _).kdot hf.snd
  · obtain ⟨_, hq, hf⟩ := big.mp (hm ht)
    exact (m_price hf).mono hq.le

lemma lifts' : LiftsOn G (near L x) := by
  obtain ⟨_, hs⟩ := exists_exact h.active
  have ld (σ) : LiftsOn (fun y => D y σ) (near L x) :=
    ((lifts_coord i .id σ).sub (.const _)).div (.const _) (fun _ _ => h.nz σ)
  have ln : LiftsOn n (near L x) :=
    lifts_n .id (fun _ hy => (on_polar h.width h.polar hs hy).ne_zero)
  exact (ld _).pair (((ld _).smul (.const _)).add ((LiftsOn.const _).smul
    (offset_lifts (.const _) ln (fun _ hy => (h.dot hy).1.ne'))))

variable [ArcTheory] [KPolarAPI]

lemma hol' : Hol G (near L x) := by
  intro f hf hm
  obtain ⟨_, hs⟩ := exists_exact h.active
  have hs' t ht := on_polar h.width h.polar hs (y := f t) (hm ht)
  have ad (σ) : Arc (fun t => D (f t) σ) := by
    simp only [diff, div_eq_mul_inv]
    exact ((arc_coord i hf hs' σ).sub (.const _)).mul (.const _)
  exact (ad _).pair (((ad _).smul (.const _)).add ((Arc.const _).smul
    (offset_arc (.const _) (arc_n hf hs') (fun _ ht => (h.dot (hm ht)).2))))

lemma sharp : Sharp L p x F G where
  width := h.width
  pos := h.pos
  push hq _ := h.out hq
  pop hq _ := h.back hq
  left _ := h.left
  right _ := h.right
  lifts := h.lifts.mono (subset_univ _)
  lifts' := h.lifts'
  hol := h.hol
  hol' := h.hol'

end Frame

lemma polar (hL : Width L) (hp : 0 < p) (hx : ¬ Core L x) :
    Frame L p x false := ⟨hL, hp, hx, by simp⟩

lemma rim (hL : Width L) (hp : 0 < p) (hx : Rim L p x) :
    Frame L p x true := ⟨hL, hp, hx.not_core hL hp, fun _ => hx⟩

variable [ArcTheory] [ElemTheory] [KGeom] [KPolarAPI]

lemma canonical (hL : Width L) (hp : 0 < p) (x) :
    Sharp L p x (chart L p x) (inChart L p x) := by
  by_cases hc : Core L x
  · rw [chart_core hc, inChart_core hc]
    obtain ⟨_, h⟩ := core_pole hL hc
    exact h.sharp hp
  by_cases hr : Rim L p x
  · rw [chart_rim hL hp hr, inChart_rim hL hp hr]
    exact (rim hL hp hr).sharp
  · rw [chart_polar hc hr, inChart_polar hc hr]
    exact (polar hL hp hc).sharp

/-! ## Metric comparison for arbitrary lenses -/

variable [LocalTheory] {F : Patch → KESU} {B : KESU → Patch}

lemma compare (h : Lens L p x F B) (hq : 0 < q) (hy : y ∈ near L x) (hz : z ∈ near L x) :
    Adj L q y z ↔ Price (q-p) (B z-B y) := by
  have g := canonical h.width h.pos y
  have hs := near_symm h.width hy
  have hz' := near_trans h.width hs hz
  constructor
  · intro had
    have pc := g.pop hq had
    have v := (h.transition g.lens hy).lip (g.lens.maps' hz')
      (tile_large h.pos (mem_tile.mpr .zero)) (pc.sub .zero)
    rwa [g.lens.right hz', g.lens.zero] at v
  · intro pc
    have v := (g.lens.transition h hs).lip (h.maps' hz) (h.maps' hy) pc
    rw [h.right hz, h.right hy, g.lens.zero', sub_zero] at v
    simpa only [g.lens.right hz'] using g.push hq v

lemma image (h : Lens L p x F B) : MapsTo F (tile Patch) (patchSet L p x) := by
  intro u hu
  have hd := tile_large h.pos hu
  refine (compare h h.pos (mem_near ..) (h.maps hd)).mpr ?_
  rw [h.left hd, h.zero', sub_zero, sub_self]
  exact hu

lemma pullback (h : Lens L p x F B) : MapsTo B (patchSet L p x) (tile Patch) := by
  intro y hy
  have v := (compare h h.pos (mem_near ..) (patch_subset h.pos hy)).mp hy
  rw [h.zero', sub_zero, sub_self] at v
  exact v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Region
