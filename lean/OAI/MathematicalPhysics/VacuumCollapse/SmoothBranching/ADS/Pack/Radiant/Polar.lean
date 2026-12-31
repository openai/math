module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant.Film
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The longitude spinor gauge

Geometry of the polar representation used for the radiation amplitudes
(ADS qpackwall). Proves `PolarTheory`.

* Latitude half-angle formulas for the longitude spinor gauge.
* Polar coordinates and inverse chart, including estimates.
* Specialized Jacobian formulas, sphere and bulk.
* Via the radial gauge factor, passing from polar to radiation amplitudes
  is unitary in each direction and globally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped KArith

open ZoomCalc KSpin Matrix
open scoped ComplexConjugate
variable [Zoom]

/-! ## The two half-angle factors -/

def clip (v : K) := min 1 (max (-1) v)

theorem clip_id {v : K} (h : |v| ≤ 1) : clip v = v := by
  rw [clip, max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]

theorem clip_cell {v : K} (h : |clip v| < 1) : clip v = v := by
  rcases min_choice 1 (max (-1) v) with e|e
  · exact ((abs_lt.mp h).2.ne e).elim
  rcases max_choice (-1) v with a|a
  · exact ((abs_lt.mp h).1.ne' (e.trans a)).elim
  exact e.trans a

theorem clip_neg (v : K) : clip (-v) = -(clip v) := by
  rw [clip, clip, ← max_neg_neg, ← min_neg_neg, neg_neg, min_max_distrib_left,
    min_eq_right (by karith)]

theorem height_sq (v : K) : K.sqrt (1-v^2)^2 = 1-(clip v)^2 := by
  have e := KS2.fore_east_sq 0 (KS2.longitude 0 v)
  rw [KS2.east_lon, KS2.fore_lon, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero,
    KS2.longitude_val', arr3_2] at e
  exact e

def cosLat (v : K) := K.sqrt ((1+K.sqrt (1-v^2))/2)
def sinLat (v : K) := clip v / (2 * cosLat v)

theorem half_plus_pos (v : K) : 0 < (1+K.sqrt (1-v^2))/2 := by
  karith [K.sqrt_nonneg (1-v^2)]

theorem cosLat_pos (v : K) : 0 < cosLat v := K.sqrt_pos.mpr (half_plus_pos v)

theorem cosLat_sq (v : K) : cosLat v ^ 2 = (1+K.sqrt (1-v^2))/2 :=
  K.sq_sqrt (half_plus_pos v).le

theorem sinLat_sq (v : K) : sinLat v ^ 2 = (1-K.sqrt (1-v^2))/2 := by
  rw [sinLat, div_pow]
  refine (div_eq_iff (pow_ne_zero _ (mul_ne_zero two_ne_zero (cosLat_pos v).ne'))).mpr ?_
  rw [mul_pow, cosLat_sq]
  karith [height_sq v]

theorem mul_sinLat (v : K) : 2 * cosLat v * sinLat v = clip v :=
  mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (cosLat_pos v).ne')

theorem cosLat_neg (v : K) : cosLat (-v) = cosLat v := by
  rw [cosLat, neg_sq]; rfl

theorem sinLat_neg (v : K) : sinLat (-v) = -sinLat v := by
  rw [sinLat, clip_neg, cosLat_neg, neg_div]; rfl

theorem lonSp_eq (φ v : K) : lonSp φ v =
    arr4 (K.cos (φ/2) * cosLat v) (K.sin (φ/2) * cosLat v)
      (-K.sin (φ/2) * sinLat v) (K.cos (φ/2) * sinLat v) := by
  rw [lonSp]
  have : K.sqrt (1-(min 1 (max (-1) v))^2) = K.sqrt (1-v^2) :=
    K.sqrt_eq (K.sqrt_nonneg _) (height_sq v)
  simp only [this]
  rfl

theorem lonSp_zero (v : K) : lonSp 0 v = arr4 (cosLat v) 0 0 (sinLat v) := by
  simp only [lonSp_eq, zero_div, K.cos_zero, K.sin_zero, neg_zero, one_mul, zero_mul]

/-! ## Rotation formulas -/

theorem az_val (φ : K) : (KS3.az φ).1 = arr4 0 0 (K.sin (φ/2)) (K.cos (φ/2)) :=
  let g := (Reads.rep φ).div (.ofNat 2) two_ne_zero
  (KSph.reads_val_of _).uniq (.arr4 .zero .zero g.sin g.cos)

theorem spin_az (φ : K) (x : Sp) :
    spin (KS3.az φ) x =
      arr4 (K.cos (φ/2)*x 0 - K.sin (φ/2)*x 1) (K.sin (φ/2)*x 0 + K.cos (φ/2)*x 1)
           (K.cos (φ/2)*x 2 - K.sin (φ/2)*x 3) (K.sin (φ/2)*x 2 + K.cos (φ/2)*x 3) := by
  rw [spin, qmat_eq, az_val, asReal]
  simp [qa, qb, mat2, mulVec, dotProduct, Fin.sum_univ_two, asSpin, sub_eq_add_neg]

theorem spin_az_lonSp (t φ v : K) :
    spin (KS3.az t) (lonSp φ v) = lonSp (φ+t) v := by
  rw [spin_az, lonSp_eq, lonSp_eq, add_div, K.cos_add, K.sin_add]
  simp only [arr4_0, arr4_1, arr4_2, arr4_3]
  congr 1 <;> karith

theorem lonSp_rotate (φ v : K) : lonSp φ v = spin (KS3.az φ) (lonSp 0 v) := by
  rw [spin_az_lonSp, zero_add]

theorem rotate_longitude (t φ v : K) :
    KS2.rotate (KS3.az t) (KS2.longitude φ v) = KS2.longitude (φ+t) v := by
  apply Subtype.ext
  change (KS3.rotate _ *ᵥ _) = _
  rw [KS3.az_mulVec, KS2.longitude_val', KS2.longitude_val',
    arr3_0, arr3_1, arr3_2, K.cos_add, K.sin_add]
  congr 1 <;> karith

theorem dot_spin (r : KS3) (x y : Sp) : spin r x ⬝ᵥ spin r y = x ⬝ᵥ y := by
  rw [← spIP_re, spIP_spin, spIP_re]

theorem dot_lonSp (φ v : K) : lonSp φ v ⬝ᵥ lonSp φ v = 1 := by
  rw [lonSp_rotate, dot_spin, lonSp_zero, dotProduct, Fin.sum_univ_four,
    arr4_0, arr4_1, arr4_2, arr4_3]
  karith [cosLat_sq v, sinLat_sq v]

theorem lonSp_ne (φ v : K) : lonSp φ v ≠ 0 :=
  fun e => zero_ne_one (by simpa only [e, dotProduct_zero] using dot_lonSp φ v)

theorem dir_lonSp_zero (v : K) : dir (lonSp 0 v) = KS2.longitude 0 v := by
  apply Subtype.ext
  apply smul_right_injective _ (mul_ne_zero two_ne_zero (erg_pos.mpr (lonSp_ne 0 v)).ne')
  dsimp only
  rw [← nullVec_space, erg, dot_lonSp, lonSp_zero, KS2.longitude_val', K.cos_zero, K.sin_zero]
  funext i
  fin_cases i <;> simp [space, nullVec, asSpin, KC.normSq_apply]
  · karith [cosLat_sq v, sinLat_sq v]
  · simpa only [clip] using (show _ = _ * clip v by karith [mul_sinLat v])

theorem dir_lonSp (φ v : K) : dir (lonSp φ v) = KS2.longitude φ v := by
  rw [lonSp_rotate, dir_spin _ (lonSp_ne _ _), dir_lonSp_zero, rotate_longitude, zero_add]

theorem antip_lonSp (φ v : K) : antip (lonSp φ v) = lonSp (φ-K.pi) (-v) := by
  rw [antip, asReal, lonSp_eq, lonSp_eq, sinLat_neg, cosLat_neg, sub_div, K.cos_sub, K.sin_sub]
  simp [asSpin]

theorem phase_smul (θ a : K) (x : Sp) : phase θ (a • x) = a • phase θ x :=
  spC_smul _ a x

theorem lonSp_period (φ v : K) {k : K} (hk : IntK k) :
    lonSp (φ + 2*K.pi*k) v = phase (K.pi*k) (lonSp φ v) := by
  rw [← spin_az_lonSp]
  generalize lonSp φ v = x
  rw [spin_az, show 2*K.pi*k/2 = k*K.pi by karith, mul_comm K.pi k, K.sin_int_mul_pi hk,
    phase_eq_spC]
  have e : KC.phase (k*K.pi) = ↑(K.cos (k*K.pi)) := by
    apply KC.ext <;> simp [K.sin_int_mul_pi hk]
  rw [e, ofK_spC]
  funext i
  fin_cases i <;> simp

theorem dot_polarUnit (r : KS3) (φ v : K) :
    polarUnit r φ v ⬝ᵥ polarUnit r φ v = 1 := by
  rw [polarUnit, dot_spin, dot_lonSp]

theorem dir_polarUnit (r : KS3) (φ v : K) : dir (polarUnit r φ v) = lon r φ v := by
  rw [polarUnit, dir_spin _ (lonSp_ne _ _), dir_lonSp]
  rfl

theorem polarPt_eq (r : KS3) (p : Polar) :
    polarPt r p = (2*K.sqrt p.1) • polarUnit r p.2.1 p.2.2 := rfl

theorem erg_polarPt (r : KS3) (p : Polar) : erg (polarPt r p) = max p.1 0 := by
  rw [polarPt_eq, erg, smul_dotProduct, dotProduct_smul, dot_polarUnit, smul_eq_mul,
    smul_eq_mul]
  karith [K.sq_sqrt' p.1]

theorem dir_polarPt (r : KS3) {E : K} (h : 0 < E) (φ v : K) :
    dir (polarPt r (E, φ, v)) = lon r φ v := by
  have : 2*K.sqrt E ≠ 0 := mul_ne_zero two_ne_zero (K.sqrt_pos.mpr h).ne'
  rw [polarPt_eq, dir_smul this, dir_polarUnit]

theorem polarPt_period (r : KS3) (E φ v : K) {k : K} (hk : IntK k) :
    polarPt r (E, φ + 2*K.pi*k, v) = phase (K.pi*k) (polarPt r (E, φ, v)) := by
  simp only [polarPt]
  rw [lonSp_period _ _ hk, spin_phase, phase_smul]

/-! ## Inverse gauge -/

theorem exists_lon (r : KS3) (n : KS2) : ∃ φ v, |v| ≤ 1 ∧ lon r φ v = n :=
  let m := KS2.rotate r⁻¹ n
  let ⟨φ, e⟩ := KS2.exists_longitude m
  ⟨φ, _, KSph.abs_le_one m 2, by rw [lon, e]; exact rot_back r n⟩

theorem erg_polarPt_of_pos (r : KS3) {E : K} (h : 0 < E) (φ v : K) :
    erg (polarPt r (E, φ, v)) = E := (erg_polarPt ..).trans (max_eq_left h.le)

theorem polarWitness_spec (r : KS3) {z : Sp} (hz : z ≠ 0) :
    let d := polarWitness r z
    0 < d.1.1 ∧ |d.1.2.2| ≤ 1 ∧ z = phase d.2 (polarPt r d.1) := by
  obtain ⟨φ, v, hv, hn⟩ := exists_lon r (dir z)
  have h := erg_pos.mpr hz
  obtain ⟨θ, e⟩ := exists_sp_phase (erg_polarPt_of_pos r h φ v)
    ((dir_polarPt r h φ v).trans hn)
  exact Classical.epsilon_spec (p := fun d : Polar × K =>
    0 < d.1.1 ∧ |d.1.2.2| ≤ 1 ∧ z = phase d.2 (polarPt r d.1))
    ⟨((erg z, φ, v), θ), h, hv, e.symm⟩

theorem phase_eq_of_apply {z : Sp} (hz : z ≠ 0) {θ θ' : K}
    (h : phase θ z = phase θ' z) : KC.phase θ = KC.phase θ' := by
  have g : asSpin z ≠ 0 := by rw [← asSpin_zero]; exact asSpin_injective.ne hz
  exact smul_left_injective KC g (by dsimp only; rw [← asSpin_phase, ← asSpin_phase, h])

theorem lon_unique {r : KS3} {φ v φ' v' : K} (hv : |v| < 1)
    (h : lon r φ v = lon r φ' v') :
    v' = v ∧ ∃ k, IntK k ∧ φ' = φ + 2*K.pi*k := by
  have e := congrArg (KS2.rotate r⁻¹) h
  rw [lon, lon, back_rot, back_rot] at e
  have he := KS2.longitude_z φ hv.le
  rw [e, KS2.longitude_val', arr3_2] at he
  change clip v' = v at he
  have ev := (clip_cell (v := v') (by rwa [he])).symm.trans he
  subst v'
  obtain ⟨k, hk, he⟩ := (KS2.longitude_eq_iff hv).mp e.symm
  exact ⟨rfl, k, hk, by rw [he, mul_comm k]⟩

theorem polar_unique {r : KS3} {E φ v θ E' φ' v' θ' : K}
    (hE : 0 < E) (hv : |v| < 1)
    (h : phase θ (polarPt r (E, φ, v)) = phase θ' (polarPt r (E', φ', v'))) :
    E' = E ∧ v' = v ∧
      ∃ k l, IntK k ∧ IntK l ∧ φ' = φ + 2*K.pi*k ∧ θ' = θ - K.pi*k + 2*K.pi*l := by
  have e := congrArg erg h
  rw [erg_phase, erg_phase, erg_polarPt_of_pos _ hE, erg_polarPt] at e
  change E = max E' 0 at e
  have eE := (max_choice E' 0).resolve_right (fun g => hE.ne' (e.trans g))
  have eq := e.trans eE
  subst E'
  have ed := congrArg dir h
  rw [dir_phase, dir_phase, dir_polarPt _ hE, dir_polarPt _ hE] at ed
  obtain ⟨ev, k, hk, eφ⟩ := lon_unique hv ed
  subst v' φ'
  rw [polarPt_period _ _ _ _ hk, ← phase_add] at h
  have hz : polarPt r (E, φ, v) ≠ 0 := by rwa [← erg_pos, erg_polarPt_of_pos _ hE]
  have hc : K.cos (θ'+K.pi*k - θ) = 1 := by
    rw [← KC.phase_re, KC.phase_sub, phase_eq_of_apply hz h, div_self (KC.phase_ne_zero _)]
    simp
  obtain ⟨l, hl, he⟩ := K.cos_eq_one_iff.mp hc
  exact ⟨rfl, rfl, k, l, hk, hl, rfl, by karith [he]⟩

/-! ## Regularity -/

theorem lifts_cosLat : Lifts cosLat :=
  ((LiftsOn.const 1 |>.add ((LiftsOn.const 1).sub (LiftsOn.id.pow 2)).sqrt).div
    (.const 2) fun _ _ => two_ne_zero).sqrt

theorem lifts_sinLat : Lifts sinLat :=
  ((LiftsOn.const 1).min ((LiftsOn.const (-1)).max .id)).div
    ((LiftsOn.const 2).mul lifts_cosLat)
    fun v _ => mul_ne_zero two_ne_zero (cosLat_pos v).ne'

theorem lifts_lonSp : Lifts (Function.uncurry lonSp) := by
  have h : Lifts (fun p : K × K => p.1 / 2) := LiftsOn.id.fst.div (.const _) fun _ _ => two_ne_zero
  have x : Lifts (fun p : K × K => cosLat p.2) := LiftsOn.id.snd.post lifts_cosLat
  have y : Lifts (fun p : K × K => sinLat p.2) := LiftsOn.id.snd.post lifts_sinLat
  apply LiftsOn.pi
  intro i
  change Lifts (fun p : K × K => lonSp p.1 p.2 i)
  simp only [lonSp_eq]
  fin_cases i
  · exact h.cos.mul x
  · exact h.sin.mul x
  · exact h.sin.neg.mul y
  · exact h.cos.mul y

theorem lifts_unit :
    Lifts (fun x : KS3 × K × K => polarUnit x.1 x.2.1 x.2.2) :=
  (LiftsOn.id.fst.pair (LiftsOn.id.snd.post lifts_lonSp)).post lifts_spin

theorem lifts_polarPt : Lifts (Function.uncurry polarPt) :=
  ((LiftsOn.const 2).mul LiftsOn.id.snd.fst.sqrt).smul
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post lifts_unit)

theorem two : ExactPrice 0 (2:K) := by
  rw [show (2:K) = 1+1 by karith]
  exact ⟨Price.one.add Price.one, ExactPrice.one.low.of_abs_le (by
    rw [abs_one, abs_of_pos (by karith)]
    karith)⟩

theorem height_price (v : K) : Price 0 (K.sqrt (1-v^2)) := by
  apply Price.one.of_abs_le
  rw [abs_one, ← sq_le_one_iff_abs_le_one, height_sq]
  exact sub_le_self _ (sq_nonneg _)

theorem exact_half (v : K) : ExactPrice 0 ((1+K.sqrt (1-v^2))/2) :=
  have h : ExactPrice 0 (1+K.sqrt (1-v^2)) :=
    ⟨Price.one.add (height_price v),
      ExactPrice.one.low.of_abs_le (by
        rw [abs_one]
        exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))⟩
  sub_zero (0:ℝ) ▸ h.div two

theorem exact_cosLat (v : K) : ExactPrice 0 (cosLat v) :=
  zero_div (2:ℝ) ▸ (exact_half v).sqrt (half_plus_pos v).le

section
variable [ElemTheory]

theorem arc_sqrt {p : ℝ} {x : K → K} (a : Arc x) (h : ∀ t ∈ delta, ExactPrice p (x t)) :
    Arc (fun t => K.sqrt (x t)) :=
  a.sqrt (h 0 zero_mem_delta).low (fun t ht =>
    (h t ht).price.sub (h 0 zero_mem_delta).price)

theorem arc_cosLat {v : K → K} {p : ℝ} (a : Arc v)
    (e : ∀ t ∈ delta, ExactPrice p (1-(v t)^2)) : Arc (fun t => cosLat (v t)) := by
  refine arc_sqrt ?_ (fun _ _ => exact_half _)
  simp only [div_eq_mul_inv]
  exact ((Arc.const _).add (arc_sqrt ((Arc.const _).sub (a.pow 2)) e)).mul (.const _)

variable [ArcTheory]

theorem arc_sinLat {v : K → K} {p : ℝ} (a : Arc v) (h : ∀ t ∈ delta, |v t| < 1)
    (e : ∀ t ∈ delta, ExactPrice p (1-(v t)^2)) : Arc (fun t => sinLat (v t)) := by
  have ac : Arc (fun t => clip (v t)) := a.congr fun t ht => (clip_id (h t ht).le).symm
  exact ac.div ((Arc.const _).mul (arc_cosLat a e))
    (fun _ _ => (two.mul (exact_cosLat _)).price) (two.mul (exact_cosLat _)).low

theorem arc_lonSp {φ v : K → K} (aφ : Arc φ) (av : Arc v)
    (hφ : ∀ t ∈ delta, High 0 (φ t - φ 0))
    (h : ∀ t ∈ delta, |v t| < 1)
    {p : ℝ} (hp : ∀ t ∈ delta, ExactPrice p (1-(v t)^2)) :
    Arc (fun t => lonSp (φ t) (v t)) := by
  have a : Arc (fun t => φ t / 2) := by
    simp only [div_eq_mul_inv]
    exact aφ.mul (.const _)
  have e (t : K) (ht : t ∈ delta) : Price 0 (φ t / 2 - φ 0 / 2) := by
    rw [← sub_div]
    exact sub_zero (0:ℝ) ▸ (hφ t ht).price.div two.low
  simp only [lonSp_eq]
  intro i
  fin_cases i
  · exact (a.cos e).mul (arc_cosLat av hp)
  · exact (a.sin e).mul (arc_cosLat av hp)
  · exact (a.sin e).neg.mul (arc_sinLat av h hp)
  · exact (a.cos e).mul (arc_sinLat av h hp)

omit [ElemTheory] [ArcTheory] in
theorem latitude_stable {v w : K} (h : |v| < 1) (e : ExactPrice 0 (1-v^2)) (g : High 0 (w-v)) :
    |w| < 1 ∧ ExactPrice 0 (1-w^2) := by
  have p : Price 0 v := Price.one.of_abs_le (by rw [abs_one]; exact h.le)
  have q : Price 0 w := by simpa only [sub_add_cancel] using g.price.add p
  have d : High 0 ((1-w^2) - (1-v^2)) := by
    rw [show (1-w^2)-(1-v^2) = (v-w)*(v+w) by karith]
    exact zero_add (0:ℝ) ▸ g.sub_symm.mul_price (p.add q)
  constructor
  · have a := d.abs_lt e.low
    rw [abs_of_pos (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one v).mpr h))] at a
    exact (sq_lt_one_iff_abs_lt_one w).mp (by karith [(abs_lt.mp a).1])
  · simpa only [add_sub_cancel] using e.add d

theorem hol_lonSp (φ : K) {v : K} (h : |v| < 1) (e : ExactPrice 0 (1-v^2)) :
    Hol (Function.uncurry lonSp) (disc 0 (φ, v)) := by
  intro x a d
  refine arc_lonSp a.fst a.snd ?_
    (fun t ht => (latitude_stable h e (d ht).snd).1)
    (fun t ht => (latitude_stable h e (d ht).snd).2)
  exact fun _ ht => ((d ht).sub_trans (d zero_mem_delta).sub_symm).fst

omit [ElemTheory] [ArcTheory] in
theorem price_unit {z : Sp} (h : z ⬝ᵥ z = 1) : Price 0 z :=
  fun i => Price.one.of_abs_le (by rw [abs_one]; exact KSph.abs_le_one ⟨z, h⟩ i)

omit [ElemTheory] [ArcTheory] in
theorem price_lonSp (φ v : K) : Price 0 (lonSp φ v) :=
  price_unit (dot_lonSp φ v)

theorem price_sub_lonSp {φ φ' v v' : K} {p : ℝ}
    (h : |v| < 1) (e : ExactPrice 0 (1-v^2))
    (hφ : Price p (φ-φ')) (hv : Price p (v-v')) :
    Price p (lonSp φ v - lonSp φ' v') := by
  rcases le_or_gt p 0 with g | g
  · exact ((price_lonSp _ _).sub (price_lonSp _ _)).mono g
  · have d : Price p ((φ, v)-(φ', v')) := ⟨hφ, hv⟩
    exact ((hol_lonSp φ h e).price_sub_disc (fun _ _ => price_lonSp _ _)
      (by simp [disc]) (d.sub_symm.high g) d).mono (by simp)

end

/-! ## The Jacobian -/

section

variable {B raw : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup raw] [Module ℝ raw] [Reps B raw] [RepsCart B raw]

theorem lifts_rot (r : KS3) : Lifts (KS2.rotate r) :=
  ⟨_, fun _ _ _ h => (Reads.rep r).ks2_rotate h⟩

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory]

theorem kProb2_lon {f : KS2 → B} (hf : Lifts f) (r : KS3) :
    (∫ᶻ n, f n ∂kProb2) =
      (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1, f (lon r φ v) := by
  rw [kProb_integral hf, kArea2_mass, ← kArea2_rotate r hf, kArea2_longitude ((lifts_rot r).post hf)]
  rw [integralZ_swap_finite]
  · rfl
  · exact (LiftsOn.id.snd.longitude LiftsOn.id.fst).post ((lifts_rot r).post hf)

variable [SpinTheory]

theorem kProb3_polar {f : Sp → B} (hf : LiftsOn f spSphere) (r : KS3) :
    (∫ᶻ z, f z.1 ∂kProb3) =
      (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        ∫ᶻ θ, f (phase θ (polarUnit r φ v)) ∂circleZ := by
  rw [kProb3_dir hf]
  have e (φ v : K) : fiberAvg f (lon r φ v) =
      ∫ᶻ θ, f (phase θ (polarUnit r φ v)) ∂circleZ := by
    rw [← dir_polarUnit]
    exact fiberAvg_dir hf _ (dot_polarUnit ..)
  change (∫ᶻ n, fiberAvg f n ∂kProb2) = _
  simpa only [e] using kProb2_lon (lifts_fiberAvg hf) r

theorem volumeZ_polarPt {f : Sp → B} (hf : IntegrableZ f volumeZ) (r : KS3) :
    (∫ᶻ z, f z) =
      ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        ∫ᶻ θ, (∫ᶻ E, (4*K.pi*max E 0) • f (phase θ (polarPt r (E, φ, v)))) ∂circleZ := by
  rw [volumeZ_erg hf]
  refine (kProb3_polar (liftsOn_spJac_int hf) r).trans ?_
  have e (E) : (4*K.pi)⁻¹ * spJac E = 4*K.pi*max E 0 := by
    rw [spJac, inv_mul_eq_div, div_eq_iff (by karith [K.pi_pos])]
    karith
  simp only [← integralZ_smul, smul_smul, e, polarPt_eq, phase_smul]

theorem kProb3_polar_invar {f : Sp → B} (hf : LiftsOn f spSphere)
    (h : ∀ θ z, f (phase θ z) = f z) (r : KS3) :
    (∫ᶻ z, f z.1 ∂kProb3) =
      (4*K.pi)⁻¹ • ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1, f (polarUnit r φ v) := by
  rw [kProb3_polar hf r]
  simp only [h, circleZ_const]

theorem volumeZ_polarPt_invar {f : Sp → B} (hf : IntegrableZ f volumeZ)
    (h : ∀ θ z, f (phase θ z) = f z) (r : KS3) :
    (∫ᶻ z, f z) =
      ∫ᶻ φ in 0..2*K.pi, ∫ᶻ v in -1..1,
        ∫ᶻ E, (4*K.pi*max E 0) • f (polarPt r (E, φ, v)) := by
  rw [volumeZ_polarPt hf r]
  simp only [h, circleZ_const]

end

/-! ## Square-root scales, radial gauge -/

def gauge (E : K) := K.sqrt (4*K.pi*E)

theorem area_pos : 0 < 4*K.pi := by karith [K.pi_pos]

theorem gauge_eq (E : K) : gauge E = K.sqrt (4*K.pi) * K.sqrt E :=
  K.sqrt_mul area_pos.le E

theorem gauge_sq (E : K) : gauge E ^ 2 = 4*K.pi*max E 0 := by
  rw [gauge_eq, mul_pow, K.sq_sqrt area_pos.le, K.sq_sqrt']

theorem gauge_pos {E : K} (h : 0 < E) : 0 < gauge E :=
  K.sqrt_pos.mpr (mul_pos area_pos h)

theorem polar_eq (r : KS3) (x : Rad) (d : Polar) :
    polar r x d = gauge d.1 • x (polarPt r d) := rfl

theorem polar_ne {r : KS3} {x : Rad} {d : Polar} :
    polar r x d ≠ 0 ↔ 0 < d.1 ∧ x (polarPt r d) ≠ 0 := by
  rw [polar_eq]
  rcases le_or_gt d.1 0 with h | h
  · rw [gauge_eq, K.sqrt_nonpos h, mul_zero, zero_smul]
    simp [h.not_gt]
  · simp [(gauge_pos h).ne', h]

theorem lifts_gauge : Lifts gauge :=
  ((LiftsOn.const _).mul LiftsOn.id).sqrt

theorem lifts_polar (r : KS3) {x : Rad} (h : Lifts x) : Lifts (polar r x) :=
  (LiftsOn.id.fst.post lifts_gauge).smul
    ((((LiftsOn.const r).pair LiftsOn.id).post lifts_polarPt).post h)

variable {p q : ℝ}

theorem move_pos {s t : K} (h : 0 < s) (e : Low p s) (g : High p (t-s)) : 0 < t := by
  have d := g.abs_lt e
  rw [abs_of_pos h] at d
  karith [(abs_lt.mp d).1]

theorem price_sub_sqrt {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : Low p s)
    (g : Price q (t-s)) : Price (q-p/2) (K.sqrt t - K.sqrt s) := by
  have a : Low (p/2) (K.sqrt t + K.sqrt s) :=
    (e.sqrt hs).of_abs_le (by
      rw [abs_of_nonneg (K.sqrt_nonneg _)]
      exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
  rw [show K.sqrt t - K.sqrt s = (t-s)/(K.sqrt t + K.sqrt s) from
    (eq_div_iff a.ne_zero).mpr (by karith [K.sq_sqrt hs, K.sq_sqrt ht])]
  exact g.div a

theorem high_sub_sqrt {s t : K} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : Low p s)
    (g : High q (t-s)) : High (q-p/2) (K.sqrt t - K.sqrt s) :=
  let ⟨_, h, d⟩ := g
  ⟨_, sub_lt_sub_right h _, price_sub_sqrt hs ht e d⟩

theorem hol_gauge [ElemTheory] {s : K} (h : Low p s) : Hol gauge (disc p s) := by
  rw [funext gauge_eq]
  exact (Hol.const _).mul (hol_sqrt h)

/-! ## Film pairings -/

theorem reel_band [ElemTheory] (r : KS3) {x : Rad} (hx : RadBand p x) (y : Ang) :
    Band (2*p) (reel (polar r x) y) := by
  refine ⟨(LiftsOn.id.pair (.const y)).post (lifts_polar r hx.band.lifts), ?_, ?_⟩
  · intro E h
    obtain ⟨he, hn⟩ := polar_ne.mp h
    have a := price_erg.mpr (hx.band.support _ hn)
    rw [erg_polarPt_of_pos r he, mul_neg] at a
    exact a
  · intro F c ac d
    by_cases b : ∀ t ∈ delta, polar r x (c t, y) = 0
    · exact (Arc.const _).congr fun _ ht => (b _ ht).symm
    push Not at b
    obtain ⟨u, hu, bu⟩ := b
    obtain ⟨he, hn⟩ := polar_ne.mp bu
    have e := low_erg.mpr (hx.annular _ hn)
    rw [erg_polarPt_of_pos r he] at e
    have D : Set.MapsTo c delta (disc (2*p) (c u)) := fun _ ht =>
      (d ht).sub_trans (d hu).sub_symm
    refine (hol_gauge e ac D).smul (@hx.band.hol (polarPt r (c u, y))
      (fun t => polarPt r (c t, y)) ?_ ?_)
    · simp only [polarPt_eq]
      exact ((Arc.const 2).mul (hol_sqrt e ac D)).smul (.const _)
    · intro t ht
      have hs := high_sub_sqrt he.le (move_pos he e (D ht)).le e (D ht)
      change High p (polarPt r (c t, y) - polarPt r (c u, y))
      simp only [polarPt_eq]
      rw [← sub_smul, ← mul_sub]
      exact ((two.price.mul_high hs).smul_price (price_unit (dot_polarUnit ..))).mono (by linarith)

theorem match_nice [ElemTheory] (r : KS3) {x : Rad} (hx : RadNice x) :
    Match (polar r x) (radiation r x) := by
  obtain ⟨p, hx⟩ := hx
  rw [radiation_eq]
  exact match_project fun y => (reel_band r hx y).softZ

theorem polar_eq_fourier [ElemTheory] [FourierTheory] (r : KS3)
    {x : Rad} (hx : RadNice x) (E φ v : K) :
    polar r x (E, φ, v) =
      (K.sqrt (2*K.pi))⁻¹ • ∫ᶻ t, KC.phase (E*t) • radiation r x (t, φ, v) := by
  rw [← (match_nice r hx).backward]
  exact restore_eq _ _ _

section

variable {x y : Rad}

theorem match_pair [FourierTheory] [ElemTheory]
    (L : Hel →ₗ[K] Hel →ₗ[K] KC) (hL : ∀ a b, L (KC.I • a) (KC.I • b) = L a b)
    (hx : RadNice x) (hy : RadNice y) (r : KS3) (φ v : K) :
    (∫ᶻ E, L (polar r x (E, φ, v)) (polar r y (E, φ, v))) =
      ∫ᶻ t, L (radiation r x (t, φ, v)) (radiation r y (t, φ, v)) := by
  have X := match_nice r hx
  have Y := match_nice r hy
  have a := X.left (φ, v)
  have b := Y.left (φ, v)
  have e := parseval_fourierZ L hL a.lifts a.boundSupportZ b.lifts b.boundSupportZ
    (by rw [X.ft]; exact (X.right _).boundSupportZ)
  rw [X.ft, Y.ft] at e
  exact e

theorem pair_density (L : Hel →ₗ[K] Hel →ₗ[K] KC) (r : KS3) (d : Polar) :
    L (polar r x d) (polar r y d) =
      (4*K.pi*max d.1 0) • L (x (polarPt r d)) (y (polarPt r d)) := by
  rw [polar_eq, polar_eq, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    ← sq, gauge_sq]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Module KC A] [UnitaryCart A] [IsScalarTower K KC A]

theorem kip_common (θ : K) (a b : A) :
    kip (KC.phase θ • a) (KC.phase θ • b) = kip a b := by
  rw [kip_smul_left, kip_smul_right, ← mul_assoc, mul_comm (conj _), KC.mul_conj]
  simp

theorem kip_I (a b : A) : kip (KC.I • a) (KC.I • b) = kip a b := by
  rw [kip_smul_left, kip_smul_right, ← mul_assoc, mul_comm (conj _), KC.mul_conj]
  simp

theorem kip_coord_phase (hx : helic x) (hy : helic y) (θ : K) (z : Sp) (i : Fin 2) :
    kip (x (phase θ z) i) (y (phase θ z) i) = kip (x z i) (y z i) := by
  rw [hx, hy]
  exact kip_common _ _ _

theorem kip_phase (hx : helic x) (hy : helic y) (θ : K) (z : Sp) :
    kip (x (phase θ z)) (y (phase θ z)) = kip (x z) (y z) := by
  simp only [kip_pi, kip_coord_phase hx hy]

theorem angVal_unit {f : Sp → KC} (h : ∀ θ z, f (phase θ z) = f z)
    (u : Sp) (hu : u ⬝ᵥ u = 1) :
    angVal f (dir u) = ∫ᶻ E, spJac E • f ((2*K.sqrt E) • u) := by
  obtain ⟨d, e⟩ := momUnit_spec (dir u)
  obtain ⟨θ, hz⟩ := exists_sp_phase (by rw [erg, erg, hu, e]) d.symm
  unfold angVal spJac
  simp only [← hz, ← phase_smul, h]

theorem lifts_angVal [SpinTheory] {f : Sp → KC} (hf : IntegrableZ f volumeZ)
    (h : ∀ θ z, f (phase θ z) = f z) :
    Lifts (angVal f) := by
  refine liftsOn_descend_dir (n := fun n => n) LiftsOn.id ?_
  have l : Lifts (fun x : KS2 × KS3 => x.2.1) :=
    ⟨(fun x => x.2.1), fun _ _ _ g => g.snd.ksph_val⟩
  refine ((liftsOn_spJac_int hf).comp (l.restrict _) (fun x _ => x.2.2)).congr ?_
  intro x hx
  have d : dir x.2.1 = x.1 := hx.2
  dsimp only
  exact (d ▸ (angVal_unit h _ x.2.2).symm)

theorem angVal_pair (L : Hel →ₗ[K] Hel →ₗ[K] KC)
    (h : ∀ θ z, L (x (phase θ z)) (y (phase θ z)) = L (x z) (y z)) (r : KS3) (φ v : K) :
    angVal (fun z => L (x z) (y z)) (lon r φ v) =
      (4*K.pi) • ∫ᶻ E, L (polar r x (E, φ, v)) (polar r y (E, φ, v)) := by
  rw [← dir_polarUnit]
  refine (angVal_unit h _ (dot_polarUnit ..)).trans ?_
  have e (E : K) : spJac E = 4*K.pi*(4*K.pi*max E 0) := by rw [spJac]; karith
  simp only [← integralZ_smul, pair_density, smul_smul, polarPt_eq, e]

section

variable [ElemTheory] [FourierTheory]

theorem angVal_radiation (hx : RadNice x) (hy : RadNice y) (r : KS3) (φ v : K) :
    angVal (fun z => kip (x z) (y z)) (lon r φ v) =
      (4*K.pi) • ∫ᶻ t, kip (radiation r x (t, φ, v)) (radiation r y (t, φ, v)) := by
  refine (angVal_pair kipLinear (kip_phase hx.ess.2 hy.ess.2) r φ v).trans ?_
  rw [match_pair kipLinear kip_I hx hy]
  rfl

theorem angVal_radiation_apply (hx : RadNice x) (hy : RadNice y) (r : KS3) (φ v : K)
    (i : Fin 2) :
    angVal (fun z => conj (x z i) * y z i) (lon r φ v) =
      (4*K.pi) • ∫ᶻ t, conj (radiation r x (t, φ, v) i) * radiation r y (t, φ, v) i := by
  let e : Hel →ₗ[K] KC := LinearMap.proj i
  let L := kipLinear.compl₁₂ e e
  simp only [← kip_kc]
  refine (angVal_pair (x := x) (y := y) L
    (fun θ z => kip_coord_phase hx.ess.2 hy.ess.2 θ z i) r φ v).trans ?_
  rw [match_pair L (fun a b => kip_I (a i) (b i)) hx hy]
  rfl

end

end

end

section

open ZoomCalc

theorem polarTheory [SpinTheory] [KBridgeTheory] [IntegrationTheory] [GenericTheory]
    [FourierTheory] [ArcTheory] [ElemTheory] : PolarTheory where
  dot_lonSp := dot_lonSp
  dir_lonSp := dir_lonSp
  antip_lonSp := antip_lonSp
  spin_az_lonSp := spin_az_lonSp
  lonSp_period := lonSp_period
  dot_polarUnit := dot_polarUnit
  dir_polarUnit := dir_polarUnit
  erg_polarPt := erg_polarPt
  dir_polarPt := dir_polarPt
  polarPt_period := polarPt_period
  lifts_lonSp := lifts_lonSp
  lifts_polarPt := lifts_polarPt
  arc_lonSp := arc_lonSp
  price_sub_lonSp := price_sub_lonSp
  polarWitness_spec := polarWitness_spec
  polar_unique := polar_unique
  kProb3_polar := kProb3_polar
  kProb3_polar_invar := kProb3_polar_invar
  volumeZ_polarPt := volumeZ_polarPt
  volumeZ_polarPt_invar := volumeZ_polarPt_invar
  angVal_radiation := angVal_radiation
  angVal_radiation_apply := angVal_radiation_apply

/-! ## Global film inner product -/

variable [Zoom] [IntegrationTheory] [PolarTheory] {x y : Rad}

theorem filmIP_polar (r : KS3) (hx : RadNice x) (hy : RadNice y) :
    filmIP (polar r x) (polar r y) = kip2 x y := by
  have h := (hx.ess.softZ.bilinear hy.ess.softZ kipLinear).integrableZ
  refine Eq.trans ?_
    (PolarTheory.volumeZ_polarPt_invar h (kip_phase hx.ess.2 hy.ess.2) r).symm
  have e := pair_density (x := x) (y := y) kipLinear r
  simp only [kipLinear_apply] at e
  simp only [filmIP, e, kipLinear_apply]

theorem filmIP_radiation [FourierTheory] [ElemTheory] (r : KS3)
    (hx : RadNice x) (hy : RadNice y) :
    filmIP (radiation r x) (radiation r y) = kip2 x y := by
  have e := match_pair kipLinear kip_I hx hy r
  simp only [kipLinear_apply] at e
  rw [← filmIP_polar r hx hy]
  simp only [filmIP, e]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.Radiant.polarTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Radiant
