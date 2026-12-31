module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Decode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Codec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Stock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Building and reading catalysts

Provides `CodecTheory` and `Theory`.

* Slot frequencies, lattice and masks.
* Rendering of catalysts for use through real representatives.
* Extraction lemma and exact moments.
* Symmetry and weighted response equality at launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section
open scoped RealArith

section

open ZoomCalc Ultra

variable [Zoom]

variable {r : ℝ} {c : Catalyst K} {beats : K}

/-! Cache the most expensive typeclass searches. -/

namespace CachedSearch

scoped instance : Cart (WSlot K) := inferInstance
scoped instance : Cart (Label K) := inferInstance
scoped instance : RepsCart (WSlot K) (WSlot ℝ) := inferInstance
scoped instance : RepsCart (Label K) (Label ℝ) := inferInstance

end CachedSearch

open scoped CachedSearch

namespace Mask

variable {x : K}

/-! ### Bump width and support -/

def nip (r : ℝ) (x : K) := K.sin (K.pi*x) / maskWidth r

theorem law (x : K) :
    K.sin (K.pi*x) ^ 2 = (1 - (KC.wave x).re)/2 := by
  rw [KC.wave, KC.phase_re,
    show 2*K.pi*x = K.pi*x + K.pi*x by ring, K.cos_add]
  linarith [K.sin_sq_add_cos_sq (K.pi*x)]

theorem periodic (r : ℝ) : PeriodicZ (mask r) := by
  intro x z hz
  simp only [mask, div_pow, law, KC.wave_add_int x (cartInt_k.mp hz)]

theorem range (r : ℝ) (x : K) : mask r x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem sin_le (x : K) : |K.sin (K.pi*x)| ≤ 4 * |x| := by
  have h := K.abs_sin_sub_sin_le (K.pi*x) 0
  rw [K.sin_zero, sub_zero, sub_zero, abs_mul, abs_of_pos K.pi_pos] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Reads.pi_const.le (.ofNat 4) (.of_forall Real.pi_le_four)) (abs_nonneg _))

omit [Zoom] in
theorem sin_lo_real {x : ℝ} (hx : |x| ≤ 1/2) :
    |x| ≤ |Real.sin (Real.pi*x)| := by
  have h : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have hh := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at hh
  linarith [abs_nonneg x]

theorem sin_lo (hx : |x| ≤ 1/2) : |x| ≤ |K.sin (K.pi*x)| := by
  have u : Reads (1/2:K) (1/2) := Reads.one.div (.ofNat 2) two_ne_zero
  have h := ((Reads.rep x).max u.neg).min u
  rw [max_eq_left (abs_le.mp hx).1, min_eq_left (abs_le.mp hx).2] at h
  exact h.abs.le (Reads.pi_const.mul h).sin.abs (.of_forall (sin_lo_real <|
    abs_le.mpr ⟨le_min (le_max_right ..) (by norm_num), min_le_right ..⟩))

theorem pos (r) : 0 < maskWidth r := mon_pos _

theorem nip_le (hx : mask r x ≠ 0) : |nip r x| ≤ 1 := by
  by_contra! h
  apply hx
  apply K.smoothTransition.zero_of_nonpos
  change 2 - 2 * nip r x ^ 2 ≤ 0
  rw [← sq_abs]
  nlinarith

theorem inner (h : 10 * |x| ≤ maskWidth r) : mask r x = 1 := by
  have t : |nip r x| ≤ 1/2 := by
    rw [nip, abs_div, abs_of_pos (pos r), div_le_iff₀ (pos r)]
    linarith [sin_le x, abs_nonneg x]
  apply K.smoothTransition.one_of_one_le
  change 1 ≤ 2 - 2 * nip r x ^ 2
  obtain ⟨u,v⟩ := abs_le.mp t
  nlinarith

theorem support (hx : mask r x ≠ 0) : ∃ i, IntK i ∧ |x-i| ≤ maskWidth r := by
  obtain ⟨i,hi,lt⟩ := IntK.exists_nearest x
  refine ⟨i,hi,(sin_lo lt).trans ?_⟩
  have : mask r (x-i) ≠ 0 := by
    rwa [← periodic r (x-i) i (cartInt_k.mpr hi), sub_add_cancel]
  have h := nip_le this
  rwa [nip, abs_div, abs_of_pos (pos r), div_le_iff₀ (pos r), one_mul] at h

theorem near (hr : 0 < r) {θ shift : K} {s : WSlot K}
    (hp : Price (r * (500*σG)) shift)
    (h : mask r (θ + shift - s.mark r) ≠ 0) :
    s.Near r θ := by
  obtain ⟨i,hi,u⟩ := support h
  have v := (Price.of_mon (p := r * (500*σG)) u).sub hp
  rw [show θ + shift - s.mark r - i - shift = θ - s.mark r - i by ring] at v
  exact ⟨i,hi,v.high (by rarith [hr])⟩

theorem protect (hr : 0 < r) {θ} {s : WSlot K} (h : s.Near r θ) :
    protector r (θ - s.mark r) = 1 := by
  obtain ⟨i,hi,u⟩ := h
  rw [protector, ← sub_add_cancel (θ - s.mark r) i, periodic _ _ _ (cartInt_k.mpr hi)]
  apply inner
  rw [mul_comm]
  exact (le_abs_self _).trans
    ((u.abs.mul_price (.ofNat 10)).mono (by rarith [hr])).abs_lt_mon.le

/-! ### Regularity -/

theorem nip_sub {y : K} (h : Price (r * (500*σG)) (x-y)) :
    Price 0 (nip r x - nip r y) := by
  have q := Price.pi_const.mul h
  rw [mul_sub, zero_add] at q
  simpa only [sub_div, sub_self] using! q.sin_sub.div (ExactPrice.mon (r * (500*σG))).low

theorem hol [ElemTheory] (hr : 0 < r) (x : K) :
    Hol (mask r) (disc (r * (500*σG)) x) := by
  intro f hf v
  have range' {t u} (ht : t ∈ delta) (hu : u ∈ delta) :
      Price (r * (500*σG)) (f t - f u) := by
    have p (t) (ht : t ∈ delta) : Price (r * (500*σG)) (f t - x) := High.price (v ht)
    simpa using (p t ht).sub (p u hu)
  by_cases o : ∀ t ∈ delta, mask r (f t) = 0
  · exact (Arc.const (0:K)).congr (fun t ht => (o t ht).symm)
  push Not at o
  obtain ⟨u,hu,d⟩ := o
  have p (t) (ht : t ∈ delta) : Price 0 (2 - 2 * nip r (f t) ^ 2) := by
    have a : Price 0 (nip r (f u)) := Price.of_mon (by rw [mon_zero]; exact nip_le d)
    have b := (nip_sub (range' ht hu)).add a
    rw [sub_add_cancel] at b
    exact (Price.ofNat 2).sub (((Price.ofNat (A := K) 2).mul (b.pow 2)).mono (by simp))
  have q : Arc (fun t => nip r (f t)) := by
    simp only [nip, div_eq_mul_inv]
    refine (((Arc.const K.pi).mul hf).sin ?_).mul (.const _)
    intro t ht
    rw [← mul_sub]
    exact (Price.pi_const.mul (range' ht High.zero)).mono (by rarith [hr])
  exact ((Arc.const _).sub ((Arc.const _).mul (q.pow 2))).smoothTransition
    (fun t ht => (p t ht).sub (p 0 High.zero))

theorem lifts (r : ℝ) : Lifts (mask r) := by
  change Lifts (fun x => mask r x)
  simp only [mask, div_eq_mul_inv]
  exact ((LiftsOn.const _).sub ((LiftsOn.const _).mul
    ((((LiftsOn.const _).mul .id).sin.mul (.const _)).pow 2))).smoothTransition

theorem cube_low [IntegrationTheory] [GenericTheory] (hr : 0 < r) :
    Low (r * (500*σG)) (maskCube r) := by
  let d := maskWidth r / 10
  have dp : 0 ≤ d := div_nonneg (pos r).le (by norm_num)
  have dz : d ≤ 1 := by
    have h := ((ExactPrice.mon (r * (500*σG))).price.high
      (show 0 < _ by rarith [hr])).abs_lt_mon
    rw [mon_zero] at h
    exact (div_le_self (pos r).le (by norm_num)).trans ((le_abs_self _).trans h.le)
  let f := fun x => mask r x ^ 3
  have l {U} : LiftsOn f U := ((lifts r).mono (Set.subset_univ _)).pow 3
  have e : integralZ (boxZ 0 d) f = d := by
    have z : integralZ (boxZ 0 d) f = integralZ (boxZ 0 d) (fun _ => 1) := by
      refine integralZ_congr' fun x hx => ?_
      rw [boxZ_set_k, Set.uIcc_of_le dp] at hx
      have w : mask r x = 1 := by
        apply inner
        rw [abs_of_nonneg hx.1, mul_comm]
        exact (le_div_iff₀ (by norm_num)).mp hx.2
      simp [f,w]
    rw [z, integralZ_const, boxZ_mass_k, sub_zero, smul_eq_mul, mul_one]
  have : (boxZ d 1).Pos := boxZ_pos_of_le (fun _ => dz)
  have ge : d ≤ maskCube r := by
    change d ≤ integralZ (boxZ 0 1) f
    rw [← boxZ_add_k (b := d) l, e]
    exact le_add_of_nonneg_right
      (integralZ_nonneg l.integrableZ (fun _ _ => pow_nonneg (range _ _).1 3))
  have p : Low (r * (500*σG)) d := by
    simpa only [sub_zero] using!
      (ExactPrice.mon (r * (500*σG))).low.div (.ofNat 10) (by norm_num)
  exact p.of_abs_le (by rw [abs_of_nonneg dp]; exact ge.trans (le_abs_self _))

def cm (r : ℝ) (x : K) := KC.ofK (mask r x)

theorem periodic_cm : PeriodicZ (cm r) :=
  fun x z hz => congrArg KC.ofK (periodic r x z hz)

theorem lifts_cm : Lifts (cm r) := (lifts r).ofK

theorem band [FourierTheory] [ElemTheory] (hr : 0 < r) (x) (hx : CartInt x)
    (h : maskHat r x ≠ 0) : Price (-(r * (500*σG))) x :=
  (hol_iff_fourierCoeffZ lifts_cm periodic_cm).mp
    (fun y _ f b => (hol hr y f b).ofK) x hx h

theorem price (r : ℝ) (x : K) : Price 0 (mask r x) := Price.smoothTransition _

theorem rules [ElemTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    (hr : 0 < r) : MaskRules r where
  periodic := periodic r
  lifts := lifts r
  mem := range r
  hol := hol hr
  inner := inner
  support := support
  near := near hr
  protect := protect hr
  hat_lifts := lifts_fourierCoeffZ lifts_cm
  hat_price := price_fourierCoeffZ
    (lifts_cm.mono (Set.subset_univ _)) (fun x _ => (price r x).ofK)
  band h := band hr _ (cartInt_k.mpr h)
  cube_low := cube_low hr
  cube_price := by
    unfold maskCube
    rw [show (0:ℝ) = 0 + 0 by ring]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact .one)
      (((lifts r).mono (Set.subset_univ _)).pow 3)
      (fun x _ => ((price r x).pow 3).mono (by simp))

theorem repr [FourierTheory] [ElemTheory] [IntegrationTheory]
    (hr : 0 < r) (h : c.Good r) (x : K) :
    (∫ᶻ j, KC.wave (j * x) * maskHat r j ∂c.harmonics) = mask r x := by
  have e : synthZ (maskHat r) = cm r :=
    synthZ_fourierCoeffZ lifts_cm periodic_cm ⟨_,band hr⟩
  change _ = cm r x
  rw [← e, synthZ_apply]
  simp only [waveZ, pairZ_k, smul_eq_mul]
  have l : Lifts (maskHat r) := lifts_fourierCoeffZ lifts_cm
  refine (gridZ_eq_gridBoxZ ((LiftsOn.id.mul (.const x)).wave.mul
    (l.mono (Set.subset_univ _))) (fun i hi u => mem_gridBoxZ_set_k.mpr
      ⟨cartInt_k.mp hi,abs_le.mp ?_⟩)).symm
  have le := (((band hr i hi (right_ne_zero_of_mul u)).high (by rarith [hr])).abs_lt h.band_size.low).le
  rwa [abs_of_pos h.band_pos] at le

end Mask

/-! ## Prices -/

namespace Bounds

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {p : ℝ}

theorem mid {a b x : K} (l : Price p a) (r : Price p b) (u : a ≤ x) (v : x ≤ b) :
    Price p x := by
  cases le_total 0 x with
  | inl h => exact r.of_le h v
  | inr h => exact l.of_abs_le (by rwa [abs_of_nonpos h, abs_of_nonpos (u.trans h), neg_le_neg_iff])

theorem boxPrice {a b x : A} (l : Price p a) (r : Price p b) (hx : x ∈ (gridBoxZ a b).set) :
    Price p x :=
  Cart.price_iff.mpr fun i =>
    mid (Cart.price_iff.mp l i) (Cart.price_iff.mp r i)
      ((mem_gridBoxZ_set.mp hx).2.1 i) ((mem_gridBoxZ_set.mp hx).2.2 i)

theorem floorPrice (h : p ≤ 0) {x : K} (px : Price p x) : Price p x.floor :=
  mid (px.sub (Price.one.mono h)) px (sub_le_iff_le_add.mpr x.lt_floor_add_one.le) x.floor_le

theorem mass [IntegrationTheory] (h : p ≤ 0) {a b : A} (l : Price p a) (r : Price p b) :
    Price (Nat.card (Cart.Index A) * p) (gridBoxZ a b).mass := by
  let := Fintype.ofFinite (Cart.Index A)
  rw [gridBoxZ_mass,
    show _ * p = ∑ _ : Cart.Index A, p by simp [Nat.card_eq_fintype_card]]
  refine Price.prod (fun i _ => ?_)
  rw [max_def]
  split
  · exact ((floorPrice h (Cart.price_iff.mp r i)).add
      (floorPrice h (Cart.price_iff.mp l i).neg)).add (Price.one.mono h)
  · exact .zero

theorem massK [IntegrationTheory] (h : p ≤ 0) {a b : K} (l : Price p a) (r : Price p b) :
    Price p (gridBoxZ a b).mass := by
  simpa only [show Nat.card (Cart.Index K) = 1 by change Nat.card Unit = _; simp, Nat.cast_one, one_mul] using
    mass h l r

theorem massProd [IntegrationTheory] {B R S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] (a b : A × B) :
    (gridBoxZ a b).mass = (gridBoxZ a.1 b.1).mass * (gridBoxZ a.2 b.2).mass := by
  simpa only [integralZ_const, smul_eq_mul, mul_one] using
    gridBoxZ_prod (a := a) (b := b) (LiftsOn.const (1:K))

abbrev Idx := Cart.Index (WSlot K)

theorem count : Nat.card Idx = 25 := by
  let V := Sigma fun _ : Fin 3 => Unit
  let T := V ⊕ V ⊕ (Sigma fun _ : Fin 3 => V)
  change Nat.card ((Unit ⊕ Unit ⊕ T) ⊕ (Unit ⊕ Unit ⊕ V) ⊕ Unit ⊕ Unit ⊕ Unit) = 25
  simp [Nat.card_eq_fintype_card, V, T, Fintype.card_sigma]

/-! ### Marks

Each digit costs at most 3, and consecutive digit places are
spaced by 5 (in units of `r * σG`). -/

variable {s t : WSlot K}

theorem centered (hr : 0 < r) (h : Price (-(r * (3*σG))) s) :
    High 0 (s.mark r - 1/2) := by
  let := Fintype.ofFinite Idx
  rw [WSlot.mark, add_sub_cancel_left]
  refine High.sum (fun j _ => ((Cart.price_iff.mp h _).mul
    ((ExactPrice.mon _).price.pow _)).high ?_)
  push_cast
  rarith [hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hr.le]

theorem digits (hr : 0 < r)
    {n : ℕ} (hn : n = 25) (d : Fin n → K)
    (hd : ∀ j, IntK (d j)) (hp : ∀ j, Price (-(r * (3*σG))) (d j))
    (nz : ∃ j, d j ≠ 0) :
    Low (r * (150*σG)) (∑ j, d j * mon (r * (5*σG)) ^ (j.val+1)) := by
  classical
  obtain ⟨j,hj,min⟩ := wellFounded_lt.has_min {j | d j ≠ 0} nz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  refine (((Variance.int_low (hd j) hj).mul ((ExactPrice.mon _).pow _).low).add
    (High.sum ?_)).mono ?_
  · intro i hi
    by_cases z : d i = 0
    · rw [z, zero_mul]
      exact High.zero
    · have h : j < i :=
        lt_of_le_of_ne (le_of_not_gt (min i z)) (Finset.mem_erase.mp hi).1.symm
      refine ((hp i).mul ((ExactPrice.mon _).price.pow _)).high ?_
      have w : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
      push_cast
      rarith [hr, mul_le_mul_of_nonneg_right w hr.le]
  · have w : (j.val : ℝ) + 1 ≤ 25 := by exact_mod_cast (show j.val+1 ≤ 25 by omega)
    push_cast
    rarith [hr, mul_le_mul_of_nonneg_right w hr.le]

theorem sep (hr : 0 < r)
    (h : Price (-(r * (3*σG))) s) (k : Price (-(r * (3*σG))) t)
    (hs : CartInt s) (ht : CartInt t) (ne : s ≠ t) :
    Low (r * (150*σG)) (s.mark r - t.mark r) := by
  let := Fintype.ofFinite Idx
  rw [WSlot.mark, WSlot.mark, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  refine digits hr ?_ _ (fun _ => (hs _).sub (ht _))
    (fun _ => (Cart.price_iff.mp h _).sub (Cart.price_iff.mp k _)) ?_
  · rw [← Nat.card_eq_fintype_card]; exact count
  · by_contra! g
    apply ne
    exact Cart.coord.injective (funext ((Fintype.equivFin _).symm.surjective.forall.mpr
      (fun j => sub_eq_zero.mp (g j))))

end Bounds

/-! ### Carrier estimates -/

variable {s t : WSlot K}

theorem mid_mem {x} (hx : x ∈ c.rows.set) (p) : mirrorID p x ∈ c.idSet := by
  obtain ⟨u,v,w⟩ := mem_gridBoxZ_set_k.mp hx
  apply mem_gridBoxZ_set_k.mpr
  unfold mirrorID
  split
  · exact ⟨(Plate.Tally.two.integer.mul u).add .one, by linarith, by linarith⟩
  · exact ⟨(Plate.Tally.two.integer.mul u).add .zero, by linarith, by linarith⟩

namespace Carrier
open Bounds

theorem z_mem (m : s.mirror ∈ c.rows.set) : s.z ∈ c.idSet :=
  mid_mem m _

variable {z i : K}

theorem poly {p : ℝ} (hp : p ≤ 0) (hm : Price p c.mirrors)
    (ho : Price p c.offset) (hz : z ∈ c.idSet) :
    Price (p+p) (c.offset*z) := by
  apply ho.mul
  exact boxPrice Price.zero
    ((((Price.ofNat 2).mul hm).mono (by simp)).sub (Price.one.mono hp)) hz

theorem factor (h : c.Good r) (hi : i ∈ c.dilations.set) : ExactPrice 0 (c.factor i) := by
  obtain ⟨u,v⟩ := h.factor_mem i hi
  refine ⟨mid Price.one (.ofNat 2) u v, ?_⟩
  exact ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact u.trans (le_abs_self _))

theorem base (h : c.Good r) (hi : i ∈ c.dilations.set) :
    ExactPrice 0 (1 / c.factor i ^ 2) := by
  simpa using ExactPrice.one.div ((factor h hi).pow 2)

theorem rate_low (h : c.Good r) (hi : i ∈ c.dilations.set) (hz : z ∈ c.idSet) :
    Low 0 (c.rate z i) := by
  apply (base h hi).low.of_abs_le
  rw [abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg _))]
  exact (le_add_of_nonneg_right
    (mul_nonneg h.offset_nonneg (mem_gridBoxZ_set_k.mp hz).2.1)).trans (le_abs_self _)

theorem rate {p : ℝ} (hp : p ≤ 0)
    (h : c.Good r) (hi : i ∈ c.dilations.set) (hz : z ∈ c.idSet)
    (hm : Price p c.mirrors) (ho : Price p c.offset) :
    Price (p+p) (c.rate z i) :=
  ((base h hi).price.mono (add_nonpos hp hp)).add (poly hp hm ho hz)

end Carrier

structure Play (c : Catalyst K) (beats : K) (r : ℝ) : Prop where
  good : c.Good r
  pos : 0 < r
  beats_size : Price (-(r * σG)) beats
  beats_int : IntK beats

namespace Play
open Bounds

theorem taste_one : Price 0 (1 : Taste K) :=
  ⟨fun _ => Price.one, fun _ => Price.one, fun _ _ => Price.one⟩

variable (h : Play c beats r)
include h

theorem lo : Price (-(r * (3*σG))) c.loSlot :=
  let u := h.good.cap_size.price.neg
  ⟨⟨.zero,.zero,taste_one.neg.mono (by rarith [h.pos])⟩, ⟨.zero,u,fun _ => u⟩,.zero,.zero,.zero⟩

theorem hi : Price (-(r * (3*σG))) (c.hiSlot beats) :=
  have w : -(r * (3*σG)) ≤ 0 := by rarith [h.pos]
  have v : -(r * (3*σG)) ≤ -(r*τG) := by rarith [h.pos]
  let u := h.good.cap_size.price
  let o : Price _ (1:K) := Price.one.mono w
  ⟨⟨((Price.natCast nAct).mono w).sub o, (h.beats_size.mono (by rarith [h.pos])).sub o,
    taste_one.mono w⟩, ⟨u,u,fun _ => u⟩,
    (h.good.mirrors_price.mono v).sub o, (h.good.count_price.mono v).sub o, o⟩

theorem slots_mass [IntegrationTheory] :
    Price (-(r * (100*σG))) (c.slots beats).mass := by
  refine (mass (by rarith [h.pos]) h.lo h.hi).mono ?_
  rw [Bounds.count]
  push_cast
  rarith [h.pos]

theorem labels_mass [IntegrationTheory] :
    Price (-(r / 500)) (c.labels beats).mass := by
  rw [labels, loLabel, hiLabel, massProd, massProd (0,-c.band)]
  have u := h.good.band_size.price
  refine (h.slots_mass.mul ((massK le_rfl Price.zero (.ofNat 2)).mul
    (massK (by rarith [h.pos]) u.neg u))).mono ?_
  rarith [h.pos]

theorem badge [IntegrationTheory] :
    Nonempty (Badge (c.slots beats).set (-(r * (200*σG)))) :=
  let ⟨u,v⟩ := Address.slot_ends h.good h.beats_int
  Plate.badge (by rarith [h.pos]) u v (h.slots_mass.mono (by rarith [h.pos]))

theorem price (hs : s ∈ (c.slots beats).set) : Price (-(r * (3*σG))) s :=
  boxPrice h.lo h.hi hs

theorem center (hs : s ∈ (c.slots beats).set) : s.mark r ∈ Set.Icc (2/5) (3/5) := by
  have u := ((centered h.pos (h.price hs)).mul_price (.ofNat 10)).abs_lt_mon
  rw [add_zero, mon_zero, abs_lt] at u
  exact ⟨by linarith,by linarith⟩

theorem apart (hs : s ∈ (c.slots beats).set) (ht : t ∈ (c.slots beats).set)
    (ne : s ≠ t) : Low (r * (150*σG)) (s.mark r - t.mark r) :=
  Bounds.sep h.pos (h.price hs) (h.price ht)
    (mem_gridBoxZ_set.mp hs).1 (mem_gridBoxZ_set.mp ht).1 ne

theorem sep (hs : s ∈ (c.slots beats).set) (ht : t ∈ (c.slots beats).set)
    (ne : s ≠ t) : mon (r * (200*σG)) ≤ |s.mark r - t.mark r| :=
  (le_abs_self _).trans (((ExactPrice.mon _).price.high (by rarith [h.pos])).abs_lt (h.apart hs ht ne)).le

theorem lock (hs : s ∈ (c.slots beats).set) (ht : t ∈ (c.slots beats).set)
    {x j : K} (u : s.Near r x) (hj : IntK j)
    (v : High (r * (150*σG)) (x - t.mark r - j)) : s = t := by
  obtain ⟨i,hi,p⟩ := u
  have q : High (r * (150*σG)) ((s.mark r - t.mark r) + (i-j)) :=
    (show (s.mark r - t.mark r) + (i-j) = (x - t.mark r - j) - (x - s.mark r - i) from by ring) ▸
      v.sub (p.mono (by rarith [h.pos]))
  have w := (centered h.pos (h.price hs)).sub (centered h.pos (h.price ht))
  rw [sub_sub_sub_cancel_right] at w
  have e : i-j = 0 := by
    by_contra ne
    apply Variance.int_low (hi.sub hj) ne
    simpa using (q.mono (by rarith [h.pos])).sub w
  rw [e, add_zero] at q
  exact of_not_not (fun ne => h.apart hs ht ne q)

theorem unique (hs : s ∈ (c.slots beats).set) (ht : t ∈ (c.slots beats).set)
    {x} (u : s.Near r x) (v : t.Near r x) : s = t :=
  let ⟨_,hj,p⟩ := v
  h.lock hs ht u hj (p.mono (by rarith [h.pos]))

theorem protect_off (hs : s ∈ (c.slots beats).set) (ht : t ∈ (c.slots beats).set)
    (ne : s ≠ t) {x} (u : s.Near r x) : protector r (x - t.mark r) = 0 := by
  by_contra v
  obtain ⟨_,hj,p⟩ := Mask.support v
  exact ne (h.lock hs ht u hj ((Price.of_mon p).high (by rarith [h.pos])))

omit h in
theorem dot {x y : Fin 3 → K} {p q : ℝ} (u : Price p x) (v : Price q y) :
    Price (p+q) (x ⬝ᵥ y) :=
  Price.sum fun i _ => (u i).mul (v i)

theorem slot (hs : s ∈ (c.slots beats).set) : SlotFacts c beats r s := by
  have b := Address.slot.mp hs
  have z := Carrier.z_mem b.mirror
  have p := h.price hs
  have time := ExactPrice.mon (r * (pitchRate s.index - 3*σG))
  have w : Price (-(r * pitchRate s.index)) (s.wavenumber r) :=
    (p.2.1.1.div time.low).mono (by rarith)
  have a : ExactPrice (r/2) (c.alpha r s) := by
    simpa only [zero_add] using! (Carrier.factor h.good b.dilation).mul (ExactPrice.mon (r/2))
  have d := Carrier.rate_low h.good b.dilation z
  have rate : Price (-(r * (2*τG))) (c.rate s.z s.dil) :=
    (Carrier.rate (by rarith [h.pos]) h.good b.dilation z
      h.good.mirrors_price h.good.offset_price).mono (by rarith)
  have m (i) := Variance.triad.lambda_price i
  have tone (i) : Low 0 (c.tone s i) := (d.mul (m i).low).mono (by simp)
  have t := boxPrice taste_one.neg taste_one b.taste
  obtain ⟨i,hi,e⟩ := b.group
  obtain rfl : s.index = i := Address.index e
  refine
    { b with
      group_eq := e
      index_lt := hi
      z_mem := z
      price := p
      taste_price := t
      mark_mem := h.center hs
      nonneg := ?_
      wave := w
      launch := fun _ _ _ hu hy =>
        (((p.2.1.2.1.mul hu).add (dot p.2.1.2.2 hy)).div time.low).mono (by rarith)
      tilt_price := fun _ i _ hy =>
        (((Variance.triad.slope_price i).mul w.sqrt).mul (dot t.2.1 hy)).mono (by rarith)
      alpha := a
      rate := rate
      rate_low := d
      rate_sharp := fun g =>
        (Carrier.rate le_rfl h.good b.dilation z g.mirrors_price g.offset_price).mono (by simp)
      tone := fun i => (rate.mul (m i).price).mono (by simp)
      tone_low := tone
      hz_low := fun i => ((ExactPrice.mon _).low.mul (tone i)).mono (by simp)
      strength := fun k i =>
        (((ExactPrice.mon _).price.mul (a.price.pow 2)).mul (h.good.amp_price _ z i)).mono
          (by push_cast; rarith) }
  apply div_nonneg _ (mon_pos _).le
  exact (mem_gridBoxZ_set.mp b.bandlet).2.1 (Sum.inl ())

theorem label (m : MaskRules r) {l} (hl : l ∈ (c.labels beats).set) :
    LabelFacts c beats r l := by
  have b := Address.label.mp hl
  obtain ⟨i,e⟩ := b.leaf
  obtain rfl := Address.leaf e
  have s := h.slot b.slot
  refine ⟨b,s,e,⟨s.price.mono (by rarith [h.pos]), ?_, ?_⟩, ?_⟩
  · rw [e]; exact (Price.natCast _).mono (by rarith [h.pos])
  · exact boxPrice h.good.band_size.price.neg h.good.band_size.price b.clock
  · exact fun k => (((m.hat_price _).mul .I).mul (s.strength k _).ofK).mono (by simp)

end Play

/-! ## Renderings of the frequencies, phases and weights

Here we give real algorithms to compute representatives of the
semantic formulas. We do this simultaneously to implement the
`Codec` and to show lifting properties (even in the absence of
a real certificate). -/

namespace Playback
open Plate

def maskR (F x : ℝ) :=
  Real.smoothTransition (2-2*(Real.sin (Real.pi*x) / F ^ (-(500*σG))) ^ 2)

theorem mask_reads (r : ℝ) {x} {y : Hy ℝ} (h : Reads x y) :
    Reads (mask r x) (maskR (freqR r) y) :=
  ((Reads.ofNat 2).sub ((Reads.ofNat 2).mul
    (((Reads.pi_const.mul h).sin.div (reads_neg_pow _ _) (Mask.pos _).ne').pow 2))).smoothTransition

theorem lam (i : Fin 3) : Reads (lambda i) (Stock.lambdaR i) := by
  unfold lambda Stock.lambdaR
  dsimp
  split
  · exact .one
  · split
    · exact (Reads.ofNat 2).sqrt
    · exact (Reads.one.add (Reads.ofNat 2).sqrt).neg

def hatR (F j : ℝ) :=
  Render.intervalIntegral 0 1 (fun x =>
    Complex.exp (Complex.ofReal (2 * Real.pi * (-j*x)) * Complex.I) * maskR F x)

theorem hat_reads [RenderIntegrationTheory] (r : ℝ) {j} {y : Hy ℝ} (h : Reads j y) :
    Reads (maskHat r j) (hatR (freqR r) y) := by
  rw [maskHat, fourierCoeffZ_apply]
  simp only [waveZ, pairZ_k, smul_eq_mul]
  exact render_boxZ_k .zero .one (fun _ _ _ hx =>
    (h.neg.mul hx).wave.mul (mask_reads _ hx).ofK)

def slopeR (i : Fin 3) : ℝ :=
  let b := Real.sqrt (1 / (1 + 1 / Real.sqrt 2))
  if i = 0 then b else if i = 1 then -b else 0

theorem slope_reads (i) : Reads (slope i) (slopeR i) := by
  have p : 0 < K.sqrt 2 := K.sqrt_pos.mpr (by norm_num)
  have u := (Reads.one.div (Reads.one.add (Reads.one.div (Reads.ofNat 2).sqrt p.ne'))
    (by positivity)).sqrt
  simp only [slope, slopeR]
  split
  · exact u
  · split
    · exact u.neg
    · exact .zero

theorem dot {x y : Fin 3 → K} {u v : Hy (Fin 3 → ℝ)} (hx : Reads x u) (hy : Reads y v) :
    Reads (x ⬝ᵥ y) (u ⬝ᵥ v) :=
  Reads.sum fun i _ => (hx i).mul (hy i)

def hueR (x : WSlot ℝ) := Address.shade x.chord

def zR (x : WSlot ℝ) := mirrorID (hueR x) x.mirror

section
variable (raw : Catalyst ℝ) (F : ℝ)

def timeR (x : WSlot ℝ) :=
  F ^ (-(pitchRate x.index - 3*σG))

def alphaR (x : WSlot ℝ) :=
  raw.factor x.dil * F ^ (-(1/2 : ℝ))

def waveR (x : WSlot ℝ) :=
  x.bandlet.1 / timeR F x

def toneR (x : WSlot ℝ) (i) :=
  raw.rate (zR x) x.dil * Stock.lambdaR i

def hzR (x : WSlot ℝ) (i) :=
  F ^ (-(-1 : ℝ)) * toneR raw x i

def strengthR (k : ℕ) (x : WSlot ℝ) (i) :=
  F ^ (-stake k x.index) * alphaR raw F x ^ 2 * raw.amp (zR x) i

def musicR (x : WSlot ℝ) (j : ℝ) (i : Fin 3) (u : ℝ) (Y : Fin 3 → ℝ) :=
  let v := u + F ^ (-(2:ℝ)) * (x.ell ⬝ᵥ Y)
  let launch := (x.bandlet.2.1 * v + x.bandlet.2.2 ⬝ᵥ Y) / timeR F x
  let tilt := slopeR i * Real.sqrt (waveR F x) * (x.tilt ⬝ᵥ Y)
  let clock := F ^ (-(if hueR x then (-102/1000 : ℝ) else (-1/10)))
  hzR raw F x i * v + tilt / alphaR raw F x + (if i = 0 then launch else 0) +
    j * (clock * v)

def freq (x : Label ℝ) := hzR raw F x.slot x.leaf

def phase (x : Label ℝ) := musicR raw F x.slot x.clock x.leaf

def weight (k) (x : Label ℝ) :=
  hatR F x.clock * Complex.I * strengthR raw F k x.slot x.leaf
end

variable {raw : Hy (Catalyst ℝ)}

/-- Data needed to compute derived quantities. -/
structure Tape (c : Catalyst K) (r : ℝ) (raw : Hy (Catalyst ℝ)) : Prop where
  good : c.Good r
  offset : Reads c.offset raw.offset
  factor {i} {z : Hy ℝ} : i ∈ c.dilations.set → Tally i z → Reads (c.factor i) (raw.factor z)
  amp {i} {z : Hy ℝ} : i ∈ c.idSet → Tally i z → Reads (c.amp i) (raw.amp z)

theorem tape_exists (g : c.Good r) : ∃ raw : Hy (Catalyst ℝ), Tape c r raw :=
  let ⟨f,hf⟩ := g.factor_lifts
  let ⟨a,ha⟩ := g.amp_lifts
  ⟨⟨rep c.offset, 0, 0, 0, 0, f, 0, a⟩, g, .rep _, fun m t => hf m t.reads,
    fun m t => ha m t.reads⟩

theorem tape_stamp (h : Stamp r raw c) : Tape c r raw :=
  ⟨h.sound, h.fits.offset, h.factor, h.amp⟩

structure Clip (c : Catalyst K) (beats : K) (r : ℝ) (raw : Hy (Catalyst ℝ))
    (s : WSlot K) (x : Hy (WSlot ℝ)) : Prop extends Tape c r raw where
  mem : s ∈ (c.slots beats).set
  point : Exact s x

namespace Clip

variable {x : Hy (WSlot ℝ)} (h : Clip c beats r raw s x)
include h

theorem hue : Ev (hueR x = color s.chord) := Address.hue h.point.fst.snd.fst.tally

theorem idx : Ev (x.index = s.index) := Address.index_read h.mem h.point

theorem box : SlotBox c beats s := Address.slot.mp h.mem

theorem time : Reads (boxTime r s.index) (timeR (freqR r) x) :=
  (reads_neg_pow _ _).congr (h.idx.mono fun e => by rw [timeR,e])

theorem z : Tally s.z (zR x) := by
  have u := Tally.two.mul h.point.snd.snd.fst.tally
  have v : Tally (mirrorID (color s.chord) s.mirror) (mirrorID (color s.chord) x.mirror) := by
    unfold mirrorID
    split
    · exact u.add .one
    · exact u.add .zero
  exact v.congr (h.hue.mono fun e => by rw [zR,e])

theorem fac : Reads (c.factor s.dil) (raw.factor x.dil) :=
  h.factor h.box.dilation h.point.snd.snd.snd.fst.tally

theorem fac_ne : c.factor s.dil ≠ 0 := (Carrier.factor h.good h.box.dilation).low.ne_zero

theorem alpha : Reads (c.alpha r s) (alphaR raw (freqR r) x) := by
  rw [Catalyst.alpha, div_eq_mul_one_div]
  exact h.fac.mul (reads_neg_pow _ _)

theorem wave : Reads (s.wavenumber r) (waveR (freqR r) x) :=
  h.point.reads.2.1.1.div h.time (mon_pos _).ne'

theorem tone : Reads (c.tone s) (toneR raw x) :=
  fun i => ((Reads.one.div (h.fac.pow 2) (pow_ne_zero _ h.fac_ne)).add (h.offset.mul h.z.reads)).mul
    (lam i)

theorem hz (i) : Reads (c.hz r s i) (hzR raw (freqR r) x i) := by
  rw [Catalyst.hz, ← mul_neg_one r]
  exact (reads_neg_pow _ _).mul (h.tone i)

theorem strength (k) : Reads (c.strength r k s) (strengthR raw (freqR r) k x) := by
  have p : Reads (mon (r * stake k s.index)) (freqR r ^ (-stake k x.index)) :=
    (reads_neg_pow _ _).congr (h.idx.mono fun e => by rw [e])
  exact fun i => (p.mul (h.alpha.pow 2)).mul (h.amp (Carrier.z_mem h.box.mirror) h.z i)

theorem music (i : Fin 3) {j} {jr : Hy ℝ} (hj : Reads j jr) {u Y} {ur : Hy ℝ}
    {Yr : Hy (Fin 3 → ℝ)} (hu : Reads u ur) (hy : Reads Y Yr) :
    Reads (c.phase r s i u Y + j * s.slotClock r u Y)
      (musicR raw (freqR r) x jr i ur Yr) := by
  have t := h.point.reads.1.2.2
  have b := h.point.reads.2.1.2
  have v := hu.add ((reads_neg_pow r 2).mul (dot t.1 hy))
  have a := ((b.1.mul v).add (dot b.2 hy)).div h.time (mon_pos _).ne'
  have p := (((slope_reads i).mul h.wave.sqrt).mul (dot t.2.1 hy)).div h.alpha
    (mul_ne_zero h.fac_ne (mon_pos _).ne')
  have ch : Reads (clockHz r (color s.chord))
      (freqR r ^ (-(if hueR x then (-102/1000 : ℝ) else (-1/10)))) :=
    (reads_neg_pow _ _).congr (h.hue.mono fun e => by rw [e])
  simp only [Catalyst.phase, musicR]
  refine ((((h.hz i).mul v).add p).add ?_).add (hj.mul (ch.mul v))
  split
  · exact a
  · exact .zero

end Clip

namespace Tape

variable (tape : Tape c r raw)
variable {l : Label K} {x : Hy (Label ℝ)}
variable (hl : l ∈ (c.labels beats).set) (hx : Exact l x)

include tape hl hx

theorem clip : Clip c beats r raw l.slot x.slot :=
  ⟨tape,(Address.label.mp hl).slot,hx.fst⟩

theorem freq : Reads (c.labelHz r l) (Playback.freq raw (freqR r) x) :=
  ((tape.clip hl hx).hz l.leaf).congr ((Address.leaf_read hl hx).mono fun e =>
    by rw [Playback.freq,e])

theorem weight [RenderIntegrationTheory] (k) :
    Reads (c.labelWeight r k l) (Playback.weight raw (freqR r) k x) :=
  (((hat_reads r hx.reads.2.2).mul .I).mul ((tape.clip hl hx).strength k l.leaf).ofK).congr
    ((Address.leaf_read hl hx).mono fun e => by rw [Playback.weight,e])

theorem phase {u Y} {ur : Hy ℝ} {Yr : Hy (Fin 3 → ℝ)} (hu : Reads u ur) (hy : Reads Y Yr) :
    Reads (c.labelPhase r l u Y) (Playback.phase raw (freqR r) x ur Yr) :=
  ((tape.clip hl hx).music l.leaf hx.reads.2.2 hu hy).congr
    ((Address.leaf_read hl hx).mono fun e => by rw [Playback.phase,e])

end Tape

theorem Tape.slotLift {A B : Type} [Reps A B] (h : Tape c r raw)
    {f : WSlot K → A} (g : Hy (WSlot ℝ → B))
    (hg : ∀ ⦃s⦄ ⦃x : Hy (WSlot ℝ)⦄, Clip c beats r raw s x → Reads (f s) (g x)) :
    LiftsOn f (c.slots beats).set :=
  ⟨_,Panel.model (fun _ hs _ p => hg ⟨h,hs,p⟩)⟩

end Playback

open Playback Plate

theorem mark_lift (r : ℝ) : Lifts (fun s : WSlot K => s.mark r) := by
  let := Fintype.ofFinite (Cart.Index (WSlot K))
  unfold WSlot.mark
  exact (LiftsOn.const _).add (LiftsOn.sum fun i _ =>
    (LiftsOn.id.coord.apply _).mul (.const _))

theorem Play.kit [ElemTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    [RenderIntegrationTheory] (h : Play c beats r) : Kit c beats r :=
  let m := Mask.rules h.pos
  let ⟨raw,t⟩ := tape_exists h.good
  { h with
    mask := m
    mask_repr := Mask.repr h.pos h.good
    slot := h.slot
    label := h.label m
    sep := h.sep
    unique a b := h.unique a b
    protect_off a b d := h.protect_off a b d
    slots_mass := h.slots_mass
    labels_mass := h.labels_mass
    badge := h.badge
    mark := mark_lift _
    z := t.slotLift zR (fun _ _ v => v.z.reads)
    wave := t.slotLift (waveR (freqR r)) (fun _ _ v => v.wave)
    alpha := t.slotLift (alphaR raw (freqR r)) (fun _ _ v => v.alpha)
    tone := t.slotLift (toneR raw) (fun _ _ v => v.tone)
    strength k := t.slotLift (strengthR raw (freqR r) k) (fun _ _ v => v.strength k)
    hz := ⟨_,Panel.model (g := freq raw (freqR r)) (fun _ hl _ p => t.freq hl p)⟩
    phase := ⟨fun (x,u,y) => Playback.phase raw (freqR r) (snap (Label K) x) u y,
      fun _ hl _ p => t.phase hl.1 (snapped (mem_gridBoxZ_set.mp hl.1).1 p.1) p.2.1 p.2.2⟩
    weight k := ⟨_,Panel.model (g := Playback.weight raw (freqR r) k)
      (fun _ hl _ p => t.weight hl p k)⟩ }

/-! ### Codec -/

namespace Playback

/-- A priori with a zoom parameter. -/
def make : Renderer where
  labels c b := points (Label K) c.loLabel (c.hiLabel b)
  snap := snap (Label K)
  hz := freq
  phase := phase
  weight := weight

omit [Zoom] in
theorem independent (i j : Zoom) : @make i = @make j := by rfl

variable {raw : Hy (Catalyst ℝ)} {br : Hy ℝ}

theorem works [RenderIntegrationTheory] [IntegrationTheory]
    (h : Stamp r raw c) (b : Tally beats br) :
    make.Works c beats raw br r :=
  let tape := tape_stamp h
  let panel : Panel c.loLabel (c.hiLabel beats) raw.loLabel (raw.hiLabel br) :=
    h.toHeader.label_panel b
  have f {l} {x : Hy (Label ℝ)} (p : make.Prints c beats raw br l x) : Exact l x :=
    let ⟨_,_,v⟩ := panel.sound p.valid
    v.reads.uniq p.reads ▸ v
  have g {l} {x : Hy (Label ℝ)} (m : l ∈ (c.labels beats).set) (v : Exact l x) :
      make.Prints c beats raw br l x :=
    ⟨m,panel.point m v,v.reads⟩
  { sound e :=
      let ⟨_,m,v⟩ := panel.sound e
      ⟨_,g m v⟩
    snap m r := g m (snapped (mem_gridBoxZ_set.mp m).1 r)
    unique p q := (f p).unique (f q)
    leaf p := (Address.leaf_read p.mem (f p)).mono fun e => e.symm
    hz p := tape.freq p.mem (f p)
    phase p := tape.phase p.mem (f p)
    weight k _ _ p := tape.weight p.mem (f p) k
    sum u := panel.sum (fun _ m _ v => u (g m v)) }

end Playback

end

section

open ZoomCalc Ultra Playback

theorem codecProvider [RenderIntegrationTheory] [IntegrationTheory] : CodecTheory where
  renderer := by
    by_cases z : Nonempty Zoom
    · obtain ⟨i⟩ := z
      refine ⟨@make i, ?_⟩
      intro j _ _ _ _ _ _ h f r b
      rw [independent i j]
      exact works (Stamp.create h f)
        ⟨r,b.mono fun ⟨n,e⟩ => ⟨2*n, by push_cast; linarith⟩⟩
    · exact ⟨⟨fun _ _ => ∅, id, 0, 0, 0⟩, fun [i : Zoom] => (z ⟨i⟩).elim⟩
  decode _ h := ⟨_,(decode h).fits,(decode h).sound⟩
  sharp _ h f := (Stamp.create h f).sharp
  stock := Stock.stock
  fine_anti := Stock.fine_anti

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Catalyst.codecProvider

/-!
# Exact moments for the catalyst

* Extraction by Laurent interpolation on the dilation axis
* Moment matching at launch
* Assembly of `Catalyst.Theory`
-/

section

open ZoomCalc Ultra

variable [Zoom]

open scoped CachedSearch

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

namespace Moment
open Filter

variable [ArcTheory]

variable {g : K → A} {p q : ℝ}

theorem uniform (h : Hol g (disc p 0)) (pq : p < q) (v : ℝ) :
    ∀ᶠ n in atTop, ∀ z, Price q z →
      Price v ((∑ i ∈ Finset.range n, z^i • coeffZ g i) - g z) := by
  obtain ⟨s,ps,sq⟩ := exists_between pq
  obtain ⟨b,bd⟩ := h.exists_price ps
  obtain ⟨N,e⟩ := exists_nat_gt ((v-b)/(q-s))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hs : Hol g (disc s 0) := h.mono (fun _ t => High.mono t ps.le)
  have mem : Price q (z-0) := by rwa [sub_zero]
  have t := hs.price_taylor_disc (fun _ hy => bd _ (High.price hy)) (mem.high sq) mem n
  have eq (i) : z^i • coeffZ g i =
      (i.factorial : K)⁻¹ • iterZ i g 0 (fun _ => z-0) := by
    rw [coeffZ, smul_comm, ← (h.atZ (.disc ..)).iterZ_dir_const_smul]
    simp
  simp_rw [eq]
  rw [← neg_sub]
  refine t.neg.mono (sub_le_iff_le_add'.mp ?_)
  exact (div_le_iff₀ (sub_pos.mpr sq)).mp (e.le.trans (Nat.cast_le.mpr hn))

include R in
/-- Taylor expansion after integration: the response depends only on
the moments. Here the weights and nodes live on an arbitrary shape. -/
theorem trace [GenericTheory] {X Y : Type} [Reps X Y]
    {μ : MeasureZ X} [μ.Finite]
    (h : Hol g (disc p 0)) (pq : p < q)
    {z w : X → K} {b : ℝ} (zl : LiftsOn z μ.set) (wl : LiftsOn w μ.set)
    (zp : ∀ x ∈ μ.set, Price q (z x))
    (wp : ∀ x ∈ μ.set, Price b (w x)) :
    Convs (fun n => ∑ i ∈ Finset.range n,
      (∫ᶻ x, w x * z x ^ i ∂μ) • coeffZ g i)
      (∫ᶻ x, w x • g (z x) ∂μ) := by
  have v : LiftsOn (fun x => g (z x)) μ.set :=
    h.lifts_disc.comp zl (fun x hx => show High p (z x - 0) by
      rw [sub_zero]; exact (zp x hx).high pq)
  obtain ⟨a,m⟩ := exists_price μ.mass
  intro c
  filter_upwards [uniform h pq (c-a-b)] with n t
  simp_rw [← integralZ_smul_const]
  rw [← integralZ_sum, ← integralZ_sub]
  simp_rw [mul_smul, ← Finset.smul_sum, ← smul_sub]
  refine (price_integralZ_finite (q := b + (c-a-b)) m ?_ ?_).mono (by rarith)
  · exact wl.smul ((LiftsOn.sum (fun _ _ => (zl.pow _).smul (.const _))).sub v)
  · exact fun x hx => (wp x hx).smul (t _ (zp x hx))

variable [IntegrationTheory] [GenericTheory]

theorem extracts {r : ℝ} {c : Catalyst K} {slack} (gc : c.Good r) (h : c.Sharp slack) :
    c.Extracts := by
  intro A _ _ _ _ _ R _ _ _ _ p z g data n hol hz nz agree
  obtain ⟨q,pq,zp⟩ := hz
  let y := fun j => c.factor j * z
  let w := fun j => c.weight j * (c.factor j ^ (n+2))⁻¹
  have fac j := Carrier.factor gc (i := j)
  have L : LiftsOn w c.dilations.set :=
    gc.weight_lifts.mul ((gc.factor_lifts.pow _).inv (fun j hj =>
      pow_ne_zero _ (fac j hj).low.ne_zero))
  have yp j (hj : j ∈ c.dilations.set) : Price q (y j) :=
    ((fac j hj).price.mul zp).mono (by simp)
  have wp j (hj : j ∈ c.dilations.set) : Price 0 (w j) :=
    ((h.weight_price j hj).mul ((fac j hj).pow (n+2)).inv.price).mono (by simp)
  let : c.dilations.Finite := by unfold dilations; infer_instance
  have t := trace hol pq (gc.factor_lifts.mul (.const z)) L yp wp
  have e (i : ℕ) : (∫ᶻ j, w j * (y j)^i ∂c.dilations) =
      if i = n then z^i else 0 := by
    let k : ℤ := i - ((n+2:ℕ):ℤ)
    have a j (hj : j ∈ c.dilations.set) :
        w j * y j^i = (c.weight j * c.factor j ^ k) • z^i := by
      simp only [w,y,k,zpow_sub₀ (fac j hj).low.ne_zero,zpow_natCast,smul_eq_mul]
      ring
    rw [integralZ_congr' a, integralZ_smul_const, h.interp]
    simp only [show k = -2 ↔ i = n by omega]
    split <;> simp
  have b : (∫ᶻ j, w j • g (y j) ∂c.dilations) = z^n • coeffZ g n := by
    refine t.uniq (fun v => ?_)
    filter_upwards [eventually_gt_atTop n] with m hm
    change Price v ((∑ i ∈ Finset.range m, (∫ᶻ j, w j * (y j)^i ∂c.dilations) • coeffZ g i) - _)
    simp [e, ite_smul, hm]
  have a j (hj : j ∈ c.dilations.set) :
      c.weight j • data j = (z^(n+2))⁻¹ • (w j • g (y j)) := by
    rw [show g (y j) = _ from (agree j hj).symm, ← mul_smul, ← mul_smul]
    congr 1
    have := (fac j hj).low.ne_zero
    dsimp only [w]
    rw [mul_pow]
    field_simp
  rw [integralZ_congr' a, integralZ_smul, b, ← mul_smul]
  congr 1
  rw [pow_add]
  field_simp

end Moment

variable {c : Catalyst K} {r : ℝ} {beats : K}

namespace Tune

/-! ## Phase data

Write the total longitudinal frequency as

`mon (-r) * (base + node)`.

At fixed bandlet, taste, group, dilation and leaf, `base` is fixed;
the mirror row and harmonic determine the `node`. In the notation, this is the sideband shift including the mirror offset
(normalized here as an addition to the *normalized frequency*, rather
than as a relative shift).

This splitting gives a recipe `form` affine in one scalar (the node);
in particular it accounts interaction with the tilt of the **cut**:
the angular part receives a multiple of the change in frequency. -/

variable (c r)

def early (r : ℝ) (l : Label K) : K :=
  if l.leaf = 0 then l.slot.bandlet.2.1 / boxTime r l.slot.index else 0

def side (r : ℝ) (l : Label K) : K :=
  clockHz r (color l.slot.chord) * l.clock

def base (l : Label K) : K :=
  (1 / c.factor l.slot.dil ^ 2) * lambda l.leaf + mon r * early r l

def node (i : Fin 3) (p : Bool) (x : K × K) :=
  lambda i * c.offset * mirrorID p x.1 + mon r * (clockHz r p * x.2)

def shift (l : Label K) :=
  node c r l.leaf (color l.slot.chord) (l.slot.mirror, l.clock)

def front (l : Label K) (t : K) : K := mon (-r) * (base c r l + t)

def bar (l : Label K) : Fin 3 → K :=
  (slope l.leaf * K.sqrt (l.slot.wavenumber r) / c.alpha r l.slot) • l.slot.tilt

def kick (r : ℝ) (l : Label K) : Fin 3 → K :=
  if l.leaf = 0 then (boxTime r l.slot.index)⁻¹ • l.slot.bandlet.2.2 else 0

def angle (l : Label K) (t : K) : Fin 3 → K :=
  (front c r l t * mon (r*2)) • l.slot.ell + bar c r l + kick r l

def form (l : Label K) (t : K) : Recipe :=
  ((base c r l + t, mon (r * (51/100)) • angle c r l t), l.slot.pol l.leaf)

theorem front_shift (l : Label K) :
    front c r l (shift c r l) = c.labelHz r l + early r l + side r l := by
  unfold front base shift node labelHz hz tone rate WSlot.z side
  rw [mon_neg]
  have := (mon_pos r).ne'
  field_simp
  ring

theorem decomposition (l : Label K) (u Y) :
    c.labelPhase r l u Y =
      front c r l (shift c r l) * u + (angle c r l (shift c r l) ⬝ᵥ Y) := by
  rw [angle, front_shift]
  simp only [labelPhase, Catalyst.phase, WSlot.tiltPhase, WSlot.launchPhase,
    WSlot.slotClock, leanU, labelHz, early, side, bar, kick, add_dotProduct]
  split <;> simp only [smul_dotProduct, zero_dotProduct, smul_eq_mul] <;> ring

theorem shape (l : Label K) :
    c.recipeOf r l = form c r l (shift c r l) := by
  simp [form, recipeOf, decomposition, front, mon_neg, (mon_pos r).ne', Pi.smul_def]

theorem phase (l : Label K) (u Y) :
    (c.recipeOf r l).phase r u Y = c.labelPhase r l u Y := by
  rw [shape, decomposition]
  simp [Recipe.phase, Recipe.b, Recipe.d, form, smul_dotProduct, front, mon_neg, (mon_pos _).ne']

def wage (i : Fin 3) (p : Bool) (x : K × K) :=
  (maskHat r x.2).normSq * c.amp (mirrorID p x.1) i ^ 2

def overhead (k : ℕ) (l : Label K) :=
  (mon (r * stake k l.slot.index) * c.alpha r l.slot ^ 2) ^ 2

theorem factor (k) (l : Label K) :
    c.bill r k l = overhead c r k l *
      wage c r l.leaf (color l.slot.chord) (l.slot.mirror, l.clock) := by
  rw [bill, labelWeight, KC.normSq_mul, KC.normSq_mul, KC.normSq_I, KC.normSq_ofK,
    strength, mul_pow _ (c.amp ..), WSlot.z, overhead, wage]
  exact by dsimp; ring

def tray (c : Catalyst K) : MeasureZ (K × K) :=
  gridBoxZ (0,-c.band) (c.mirrors-1,c.band)

theorem tray_mem {x} :
    x ∈ (tray c).set ↔ x.1 ∈ c.rows.set ∧ x.2 ∈ c.harmonics.set :=
  Address.pair_box

def moment (i : Fin 3) (p : Bool) (n : ℕ) : K :=
  ∫ᶻ x, wage c r i p x * node c r i p x ^ n ∂tray c

end Tune

open Tune

structure Funded (c : Catalyst K) (beats slack : K) (r : ℝ) : Prop
    extends Kit c beats r where
  sharp : c.Sharp slack
  large : 10 ≤ r
  offset : Price (1/2) c.offset

variable {slack : K} {l : Label K}

namespace Funded

variable (h : Funded c beats slack r)
include h

theorem clocks {x} (hx : x ∈ c.harmonics.set) (p : Bool) :
    Price (-(r * (12/100))) (clockHz r p * x) := by
  have v := Bounds.boxPrice h.good.band_size.price.neg h.good.band_size.price hx
  unfold clockHz
  split <;> exact ((Price.mon _).mul v).mono (by rarith [h.pos])

theorem nodes (i p) {x} (hx : x ∈ (tray c).set) :
    Price (1/2) (node c r i p x) := by
  obtain ⟨a,b⟩ := (tray_mem c).mp hx
  have pm := Bounds.boxPrice Price.zero
    ((((Price.ofNat 2).mul h.sharp.mirrors_price).mono (by simp)).sub Price.one)
    (mid_mem a p)
  exact ((((Variance.triad.lambda_price i).price.mul h.offset).mul pm).mono (by simp)).add
    (((Price.mon r).mul (h.clocks b p)).mono (by rarith [h.large]))

theorem salaries (i p) {x} (hx : x ∈ (tray c).set) :
    Price 0 (wage c r i p x) :=
  ((h.mask.hat_price _).normSq.mul
    ((h.sharp.amp_price _ (mid_mem ((tray_mem c).mp hx).1 p) i).pow 2)).mono (by simp)

variable (hl : l ∈ (c.labels beats).set)
include hl

theorem shifts : High 0 (shift c r l) :=
  (h.nodes l.leaf (color l.slot.chord) (x := (l.slot.mirror,l.clock)) ((tray_mem c).mpr
    ⟨(h.label hl).slotFacts.mirror,(h.label hl).clock⟩)).high (by norm_num)

theorem pitch : r * pitchRate l.slot.index ≤ r * (2 * σG) :=
  mul_le_mul_of_nonneg_left (pitchRate_bounds (h.label hl).slotFacts.index_lt).2.le h.pos.le

theorem delivery : Price (-(r * (12/100))) (early r l) := by
  unfold early
  split
  · exact ((h.label hl).slotFacts.price.2.1.2.1.div (ExactPrice.mon _).low).mono
      (by rarith [h.pitch hl,h.pos])
  · exact .zero

theorem base_price : ExactPrice 0 (base c r l) := by
  have u := (Carrier.base h.good (h.label hl).slotFacts.dilation).mul
    (Variance.triad.lambda_price l.leaf)
  rw [add_zero] at u
  exact u.add (((Price.mon r).mul (h.delivery hl)).high (by rarith [h.pos]))

theorem angle_price : Price (-(r * (51/100))) (angle c r l 0) := by
  have s := (h.label hl).slotFacts
  unfold angle front bar
  rw [add_zero]
  apply Price.add
  · refine (((((Price.mon _).mul (h.base_price hl).price).mul (Price.mon _)).smul
      s.taste_price.1).mono (by rarith [h.pos])).add ?_
    exact ((((Variance.triad.slope_price _).mul s.wave.sqrt).div s.alpha.low).smul
      s.taste_price.2.1).mono (by rarith [h.pitch hl,h.pos])
  · unfold kick
    split
    · exact ((ExactPrice.mon _).inv.price.smul s.price.2.1.2.2).mono
        (by rarith [h.pitch hl,h.pos])
    · exact .zero

theorem boll : form c r l 0 ∈ Boll := by
  rw [form, add_zero]
  exact ⟨h.base_price hl, ((Price.mon _).smul (h.angle_price hl)).mono (by rarith),
    (h.label hl).slotFacts.taste_price.2.2 _⟩

theorem small {t} (ht : High 0 t) : form c r l t ∈ disc 0 (form c r l 0) := by
  have be : High 0 (base c r l + t - (base c r l + 0)) := by simpa
  have an : High 0 (angle c r l t - angle c r l 0) := by
    rw [angle, angle, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← sub_smul,
      ← sub_mul, front, front, ← mul_sub]
    exact ((((Price.mon _).mul_high be).mul_price (Price.mon _)).smul_price
      (h.label hl).slotFacts.taste_price.1).mono (by rarith [h.pos])
  have d := ((Price.mon (r * (51/100))).smul_high an).mono
    (show 0 ≤ _ from by rarith [h.pos])
  rw [smul_sub] at d
  exact (be.pair d).pair (by dsimp only [form]; rw [sub_self]; exact High.zero)

theorem mem : c.recipeOf r l ∈ Boll := by
  rw [shape]
  exact Recipe.disc_subset (h.boll hl) (h.small hl (h.shifts hl))

theorem drift :
    Price (-(r * (12/100))) (mon (-r) * (c.recipeOf r l).b - c.labelHz r l) := by
  rw [shape]
  change Price _ (front c r l (shift c r l) - _)
  rw [front_shift, add_assoc, add_sub_cancel_left]
  exact (h.delivery hl).add (h.clocks (h.label hl).clock _)

omit [AddCommGroup A] [Module K A] [Prices A] [Cart A] in
theorem study {H : Recipe → A} (hol : ∀ x ∈ Boll, Hol H (disc 0 x)) :
    Hol (H ∘ form c r l) (disc 0 0) := by
  intro t ht tm
  refine hol _ (h.boll hl) ?_ (fun x hd => h.small hl (by
    simpa using (show High 0 (t x - 0) from tm hd)
  ))
  have b := (Arc.const (base c r l)).add ht
  unfold form angle front
  exact (b.pair ((Arc.const _).smul ((((((Arc.const _).mul b).mul (.const _)).smul
    (.const _)).add (.const _)).add (.const _)))).pair (.const _)

end Funded

namespace Fare
open Classical

abbrev Code := K × K

def pass (c : Catalyst K) (r : ℝ) (k : ℕ) (H : Recipe → A) (d : Code)
    (l : Label K) :=
  (if l.slot.chord = d.1 ∧ l.slot.copyNum = d.2 then c.bill r k l else 0) •
    H (c.recipeOf r l)

theorem test {X Y : Type} [Reps X Y] {U : Set X} {f : X → K}
    (l : LiftsOn f U) (i : ∀ x ∈ U, IntK (f x)) (z : K) :
    LiftsOn (fun x => if f x = z then (1:K) else 0) U := by
  by_cases h : IntK z
  · refine ((Plate.eq_flags l (.const z) i (fun _ _ => h)).lift
      (fun b => if b then (1:K) else 0)).congr (fun _ _ => ?_)
    simp
  · refine (LiftsOn.const (0:K)).congr (fun x hx => (ite_eq_right ?_).symm)
    intro e; exact h (e ▸ i x hx)

end Fare

open Fare
namespace Funded

omit [Zoom] in
theorem fixed {X X' Y Y' Z Z' B B' : Type} [Reps X X'] [Reps Y Y'] [Reps Z Z'] [Reps B B']
    {U : Set X} (f : X → Y → Z → B)
    (h : LiftsOn (fun (x,y,z) => f x y z) (U ×ˢ Set.univ)) (u : Y) (v : Z) :
    LiftsOn (fun x => f x u v) U :=
  h.comp (LiftsOn.id.pair (.const (u,v))) (fun _ hx => ⟨hx,trivial⟩)
variable (h : Funded c beats slack r)
include h

theorem recipe : LiftsOn (c.recipeOf r) (c.labels beats).set := by
  have e : LiftsOn (fun l => l) (c.labels beats).set := .id
  have p u Y : LiftsOn (fun l => c.labelPhase r l u Y) (c.labels beats).set :=
    fixed (c.labelPhase r) h.phase u Y
  unfold recipeOf
  refine LiftsOn.pair (((LiftsOn.const _).mul (p 1 0)).pair
    (LiftsOn.pi fun i => (LiftsOn.const _).mul (p 0 (Pi.single i 1)))) ?_
  refine (Address.boxes c beats).via_leaf.split (fun i =>
    ((e.fst.fst.snd.snd.snd.snd.apply i).mono (fun _ hl => hl.1)).congr ?_)
  intro x hx
  exact congrArg x.slot.pol hx.2.symm

theorem bill_lifts (k) : LiftsOn (c.bill r k) (c.labels beats).set :=
  (h.weight k).normSq

theorem bill_price (k) (hl : l ∈ (c.labels beats).set) :
    Price (2 * (r * (stake k l.slot.index + 1 - τG))) (c.bill r k l) :=
  ((h.label hl).weight k).normSq.mono (by rarith)

theorem pass_lifts (k) {H : Recipe → A} (hl : LiftsOn H Boll) (d : Code) :
    LiftsOn (pass c r k H d) (c.labels beats).set := by
  classical
  have e : LiftsOn Label.slot (c.labels beats).set := LiftsOn.id.fst
  have x := test e.fst.snd.fst
    (fun _ ha => (mem_gridBoxZ_set_k.mp (h.label ha).slotFacts.chord).1) d.1
  have i : ∀ l ∈ (c.labels beats).set, IntK (l.slot.copyNum) := by
    intro l ha
    rcases (h.label ha).slotFacts.copy with z | z
    · rw [z]; exact .zero
    · rw [z]; exact .one
  have y := test e.snd.snd.snd.snd i d.2
  unfold pass
  refine LiftsOn.smul (((y.mul x).mul (h.bill_lifts k)).congr (fun _ _ => ?_))
    (hl.comp h.recipe (fun _ ha => h.mem ha))
  simp [WSlot.chord, WSlot.copyNum, ite_and, ite_mul]

end Funded

/-! ## Antipodal invariance -/

namespace Back

def flip (l : Label K) : Label K :=
  let s := l.slot
  (((s.group,s.chord,-s.ell,-s.tilt,s.pol),
    (s.bandlet.1,s.bandlet.2.1,-s.bandlet.2.2),s.2.2),l.2)

theorem twice (l : Label K) : flip (flip l) = l := by
  dsimp only [flip,Label.slot,WSlot.ell,WSlot.tilt,WSlot.taste,WSlot.bandlet]
  rw [neg_neg, neg_neg, neg_neg]

theorem lifts : Lifts flip :=
  have e : Lifts (fun x : Label K => x) := .id
  have s := e.fst
  have b := s.snd.fst
  have t := s.fst.snd.snd
  (((s.fst.fst.pair (s.fst.snd.fst.pair
    (t.fst.neg.pair (t.snd.fst.neg.pair t.snd.snd)))).pair
    ((b.fst.pair (b.snd.fst.pair b.snd.snd.neg)).pair s.snd.snd)).pair e.snd)

theorem reverse {v a : Fin 3 → K} (hv : v ∈ (gridBoxZ (-a) a).set) :
    -v ∈ (gridBoxZ (-a) a).set :=
  let ⟨i,u,w⟩ := mem_gridBoxZ_set.mp hv
  mem_gridBoxZ_set.mpr ⟨i.neg,fun j => neg_le_neg (w j),fun j => neg_le.mp (u j)⟩

theorem mem (hl : l ∈ (c.labels beats).set) : flip l ∈ (c.labels beats).set := by
  have u : (-1 : Taste K) = (-1,-1,-1) := rfl
  -- Local endpoint expansion for taste
  have t {x : Taste K} (hx : x ∈ (gridBoxZ (-1) 1).set) :
      (-x.1,-x.2.1,x.2.2) ∈ (gridBoxZ (-1) (1 : Taste K)).set := by
    rw [u, show (1 : Taste K) = (1,1,1) by rfl] at hx ⊢
    simp only [Address.pair_box] at hx ⊢
    exact ⟨reverse hx.1,reverse hx.2.1,hx.2.2⟩
  simp only [labels, loLabel, hiLabel, loSlot, hiSlot, hiBandlet, loBandlet,
    Address.pair_box] at hl ⊢
  obtain ⟨⟨⟨a,b,e⟩,⟨f,g,d⟩,k⟩,z⟩ := hl
  exact ⟨⟨⟨a,b,t e⟩, ⟨f,g,reverse d⟩,k⟩,z⟩

variable (c r)

theorem angle_neg (l : Label K) (t : K) :
    angle c r (flip l) t = -angle c r l t := by
  have k : kick r (flip l) = -kick r l := by
    unfold kick
    rw [show (flip l).leaf = l.leaf by rfl]
    split
    · exact smul_neg _ _
    · exact (neg_zero).symm
  have b : bar c r (flip l) = -bar c r l :=
    smul_neg _ _
  unfold angle
  rw [k,b,neg_add,neg_add]
  exact congrArg (fun x => x + _ + _) (smul_neg _ _)

theorem turn (l : Label K) :
    c.recipeOf r (flip l) = (c.recipeOf r l).turn := by
  rw [shape, shape, form, angle_neg, smul_neg]
  rfl

end Back

include R in
theorem Funded.turn [IntegrationTheory] (h : Funded c beats slack r)
    (k : ℕ) {H : Recipe → A} (hl : LiftsOn H Boll) (j u : K) :
    c.toll beats r k (H ∘ Recipe.turn) j u = c.toll beats r k H j u := by
  let μ := c.labels beats
  change integralZ μ (pass c r k _ (j,u)) = integralZ μ (pass c r k H (j,u))
  obtain ⟨a,b⟩ := Address.label_ends h.good h.beats_int
  refine Eq.trans ?_ (Plate.invol a b (h.pass_lifts k hl (j,u))
    (Back.lifts.mono (Set.subset_univ _)) (fun l m => ⟨Back.mem m,Back.twice l⟩))
  refine integralZ_congr' (fun l _ => ?_)
  rw [pass, pass, Back.turn]
  rfl

/-! ## Splitting out the two moment axes -/

namespace Split

abbrev Deck := (K × Taste K) × Bandlet K × K × K

abbrev Board := Code × Deck × (K × K)

def deal (b : Board) : Label K :=
  let z := b.2.1
  (((z.1.1,b.1.1,z.1.2),z.2.1,b.2.2.1,z.2.2.1,b.1.2),z.2.2.2,b.2.2.2)

def lo (c : Catalyst K) : Deck := ((0,-1),c.loBandlet,0,0)

def hi (c : Catalyst K) : Deck := (((nAct : K)-1,1),c.hiBandlet,c.count-1,2)

def codes (beats : K) : MeasureZ Code := gridBoxZ (0,0) (beats-1,1)

def decks (c : Catalyst K) : MeasureZ Deck := gridBoxZ (lo c) (hi c)

open Sum

def path : Cart.Index (Label K) → Cart.Index Board
  | inl (inl (inl i)) => inr (inl (inl (inl i)))
  | inl (inl (inr (inl i))) => inl (inl i)
  | inl (inl (inr (inr i))) => inr (inl (inl (inr i)))
  | inl (inr (inl i)) => inr (inl (inr (inl i)))
  | inl (inr (inr (inl i))) => inr (inr (inl i))
  | inl (inr (inr (inr (inl i)))) => inr (inl (inr (inr (inl i))))
  | inl (inr (inr (inr (inr i)))) => inl (inr i)
  | inr (inl i) => inr (inl (inr (inr (inr i))))
  | inr (inr i) => inr (inr (inr i))

def returnPath : Cart.Index Board → Cart.Index (Label K)
  | inr (inl (inl (inl i))) => inl (inl (inl i))
  | inl (inl i) => inl (inl (inr (inl i)))
  | inr (inl (inl (inr i))) => inl (inl (inr (inr i)))
  | inr (inl (inr (inl i))) => inl (inr (inl i))
  | inr (inr (inl i)) => inl (inr (inr (inl i)))
  | inr (inl (inr (inr (inl i)))) => inl (inr (inr (inr (inl i))))
  | inl (inr i) => inl (inr (inr (inr (inr i))))
  | inr (inl (inr (inr (inr i)))) => inr (inl i)
  | inr (inr (inr i)) => inr (inr i)

theorem reindex : Cart.Reindex deal := by
  refine ⟨⟨path,returnPath,?_,?_⟩,?_⟩
  · rintro (((i|(i|i))|(i|(i|(i|i))))|(i|i)) <;> rfl
  · rintro ((i|i)|(((i|i)|(i|(i|i)))|(i|i))) <;> rfl
  · rintro x (((i|(i|i))|(i|(i|(i|i))))|(i|i)) <;> rfl

section
variable {D D' : Type} [AddCommGroup D] [Module K D] [Prices D] [Arcs D] [Cart D]
  [Reps D D'] [AddCommGroup D'] [Module ℝ D'] [RepsCart D D']
variable {E E' : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E]
  [Reps E E'] [AddCommGroup E'] [Module ℝ E'] [RepsCart E E']
variable {F F' : Type} [AddCommGroup F] [Module K F] [Prices F] [Arcs F] [Cart F]
  [Reps F F'] [AddCommGroup F'] [Module ℝ F'] [RepsCart F F']
variable {J J' : Type} [AddCommGroup J] [Module K J] [Prices J] [Arcs J] [Cart J]
  [Reps J J'] [AddCommGroup J'] [Module ℝ J'] [RepsCart J J']

include D' E' F' in
theorem slice [IntegrationTheory] {d d' x : D} {e e' : E} {f f' : F}
    {m : D × E × F → J} (h : Cart.Reindex m)
    {g : J → A}
    (l : LiftsOn g (gridBoxZ (m (d,e,f)) (m (d',e',f'))).set)
    (hx : x ∈ (gridBoxZ d d').set)
    (vanish : ∀ i t u, i ≠ x → g (m (i,t,u)) = 0) :
    integralZ (gridBoxZ (m (d,e,f)) (m (d',e',f'))) g =
      ∫ᶻ t, ∫ᶻ u, g (m (x,t,u)) ∂(gridBoxZ f f') ∂(gridBoxZ e e') := by
  have l' : LiftsOn (fun i => g (m i)) (gridBoxZ (d,e,f) (d',e',f')).set :=
    l.comp (h.lifts.mono (Set.subset_univ _)) (fun _ hi => h.mem_gridBox_iff.mpr hi)
  rw [← gridBoxZ_reindex h l, gridBoxZ_prod l', gridBoxZ_eq_single hx]
  · exact gridBoxZ_prod (l'.comp ((LiftsOn.const x).pair .id)
      (fun _ ht => Address.pair_box.mpr ⟨hx,ht⟩))
  · exact fun _ _ ne =>
      (integralZ_congr' (fun _ _ => vanish _ _ _ ne)).trans (integralZ_zero _)

end

def first (c : Catalyst K) : Board :=
  ((0,0),lo c,0,-c.band)

def last (c : Catalyst K) (beats : K) : Board :=
  ((beats-1,1),hi c,c.mirrors-1,c.band)

theorem mem {d z x} (hd : d ∈ (codes beats).set)
    (hz : z ∈ (decks c).set) (hx : x ∈ (tray c).set) :
    deal (d,z,x) ∈ (c.labels beats).set :=
  (reindex.mem_gridBox_iff (a := first c) (b := last c beats)).mpr
    (Address.pair_box.mpr ⟨hd,Address.pair_box.mpr ⟨hz,hx⟩⟩)

omit [Prices A] [Arcs A] [Cart A] in
theorem vanish (c : Catalyst K) (r : ℝ) (k : ℕ) (H : Recipe → A) (d i z x) (ne : i ≠ d) :
    pass c r k H d (deal (i,z,x)) = 0 := by
  rw [pass, ite_eq_right (fun e => ne (Prod.ext e.1 e.2)), zero_smul]

theorem sliced [IntegrationTheory] (h : Funded c beats slack r)
    (k : ℕ) {H : Recipe → A} (hl : LiftsOn H Boll) {d} (hd : d ∈ (codes beats).set) :
    c.toll beats r k H d.1 d.2 =
      ∫ᶻ z, ∫ᶻ x, pass c r k H d (deal (d,z,x)) ∂tray c ∂decks c :=
  slice (g := pass c r k H d) (x := d) (d := (0,0)) (d' := (beats-1,1))
    (e := lo c) (e' := hi c) (f := (0,-c.band)) (f' := (c.mirrors-1,c.band))
    reindex (h.pass_lifts k hl d) hd (vanish c r k H d)

variable (c r)

def pan (i : Fin 3) (p : Bool) (g : K → A) (x : K × K) :=
  wage c r i p x • g (node c r i p x)

/-- Compare deliveries at the same deck index `z`; the form does
not depend on code or tray axes. -/
theorem same_form (d e z x y) :
    form c r (deal (d,z,x)) = form c r (deal (e,z,y)) := by rfl

theorem same_overhead (k d e z x y) :
    overhead c r k (deal (d,z,x)) = overhead c r k (deal (e,z,y)) := by rfl

omit [Prices A] [Arcs A] [Cart A] in
theorem served (k : ℕ) (H : Recipe → A) (d e z x y) :
    pass c r k H d (deal (d,z,x)) = overhead c r k (deal (e,z,y)) •
      pan c r (deal (e,z,y)).leaf (color d.1) (H ∘ form c r (deal (e,z,y))) x := by
  rw [pass, ite_eq_left ⟨rfl,rfl⟩, Tune.factor, mul_smul, shape,
    same_overhead c r k d e z x y, same_form c r d e z x y]
  rfl

theorem served_integral (k : ℕ) (H : Recipe → A) (d e z y) :
    (∫ᶻ x, pass c r k H d (deal (d,z,x)) ∂tray c) =
      overhead c r k (deal (e,z,y)) •
        integralZ (tray c)
          (pan c r (deal (e,z,y)).leaf (color d.1) (H ∘ form c r (deal (e,z,y)))) := by
  rw [← integralZ_smul]
  exact integralZ_congr' fun x _ => served c r k H d e z x y

end Split

namespace Funded

variable (h : Funded c beats slack r)

theorem mirrorLift (p) : Lifts (mirrorID (α := K) p) :=
  ((LiftsOn.const _).mul .id).add (.const _)

theorem nodeLift (c : Catalyst K) (r : ℝ) (i p) :
    Lifts (node c r i p) :=
  ((LiftsOn.const _).mul ((mirrorLift p).comp LiftsOn.id.fst (Set.mapsTo_univ ..))).add
    ((LiftsOn.const _).mul ((LiftsOn.const _).mul LiftsOn.id.snd))

include h

theorem center : (0,0) ∈ (tray c).set :=
  (tray_mem c).mpr
    ⟨mem_gridBoxZ_set_k.mpr ⟨.zero,le_rfl,sub_nonneg.mpr h.good.mirrors_ge⟩,
      mem_gridBoxZ_set_k.mpr ⟨.zero,neg_nonpos.mpr h.good.band_pos.le,h.good.band_pos.le⟩⟩

theorem wageLift (i p) :
    LiftsOn (wage c r i p) (tray c).set :=
  ((h.mask.hat_lifts.comp LiftsOn.id.snd (Set.mapsTo_univ ..)).normSq).mul
    (((h.good.amp_lifts.comp
      ((mirrorLift p).comp LiftsOn.id.fst (Set.mapsTo_univ ..))
      (fun _ hx => mid_mem ((tray_mem c).mp hx).1 p)).apply i).pow 2)

end Funded

open Split

def Matches (c : Catalyst K) (r : ℝ) :=
  ∀ i p q, moment c r i p = moment c r i q

namespace Funded

variable [ArcTheory] [IntegrationTheory] [GenericTheory]
    (h : Funded c beats slack r) (m : Matches c r)
include h m

include R in
theorem pans (i p q) {g : K → A} (hg : Hol g (disc 0 0)) :
    integralZ (tray c) (pan c r i p g) = integralZ (tray c) (pan c r i q g) := by
  let : (tray c).Finite := by unfold tray; infer_instance
  have e (b) : Convs
      (fun n => ∑ j ∈ Finset.range n, moment c r i b j • coeffZ g j)
      (integralZ (tray c) (pan c r i b g)) :=
    Moment.trace hg (by norm_num)
      ((nodeLift c r i b).mono (Set.subset_univ _)) (h.wageLift i b)
      (fun _ hx => h.nodes i b hx) (fun _ hx => h.salaries i b hx)
  have u := e q
  rw [m i q p] at u
  exact (e p).uniq u

theorem exchange (k : ℕ) {H : Recipe → A} (hl : LiftsOn H Boll)
    (hol : ∀ x ∈ Boll, Hol H (disc 0 x)) {d e}
    (hd : d ∈ (codes beats).set) (he : e ∈ (codes beats).set) :
    c.toll beats r k H d.1 d.2 = c.toll beats r k H e.1 e.2 := by
  rw [sliced h k hl hd, sliced h k hl he]
  refine integralZ_congr' (fun z hz => ?_)
  rw [served_integral _ _ _ _ d d z (0,0), served_integral _ _ _ _ e d z (0,0)]
  rw [h.pans m _ (color d.1) (color e.1) (h.study (Split.mem hd hz h.center) hol)]

theorem balance : Balance c beats r where
  recipe := h.recipe
  bill_lifts := h.bill_lifts
  mem _ hl := h.mem hl
  phase := Tune.phase c r
  hz _ hl := h.drift hl
  bill_price k _ hl := h.bill_price k hl
  switch k _ i j u v hl hol hi hj hu hv :=
    h.exchange m k hl hol (d := (i,u)) (e := (j,v))
      (Address.pair_box.mpr ⟨hi,Address.copy.mpr hu⟩)
      (Address.pair_box.mpr ⟨hj,Address.copy.mpr hv⟩)
  turn k := h.turn k

end Funded

/-! ## Sourcing the matching moments -/

namespace Supply
open Plate Playback

variable {raw : Hy (Catalyst ℝ)}

def power (F : ℝ) (j : ℤ) := Complex.normSq (hatR F j)

def nodeR (F : ℝ) (a : Catalyst ℝ) (i : Fin 3) :=
  Stock.Mirror.node (Stock.lambdaR i * a.offset) (Stock.noise F)

def entry (F : ℝ) (a : Catalyst ℝ) (i : Fin 3) (p : Bool) (n : ℕ) (k j : ℤ) :=
  power F j * nodeR F a i p k j ^ n * a.amp (mirrorID p (k:ℝ)) i ^ 2

omit [Zoom] in
theorem table (F : ℝ) (a : Catalyst ℝ) (i p n) :
    Stock.mass F (power F) a i p n = ∑ k ∈ a.rowsR, ∑ j ∈ Stock.side a, entry F a i p n k j := by
  simp only [Stock.mass, Stock.Mirror.moment, Stock.Mirror.col, Finset.sum_mul]
  rfl

theorem id_reads (p) {x : K} {k : Hy ℤ} (rx : Reads x (↑k)) :
    Tally (mirrorID p x) (mirrorID p (k:ℝ)) := by
  have v := Tally.two.mul (Tally.cast rx)
  unfold mirrorID
  split
  · exact v.add .one
  · exact v.add .zero

theorem node_reads (s : Stamp r raw c) (i p) {x y : K} {k j : Hy ℤ}
    (rx : Reads x (↑k)) (ry : Reads y (↑j)) :
    Reads (node c r i p (x,y)) (nodeR (freqR r) raw i p k j) := by
  have b : mon r * clockHz r p = mon (r * Stock.net p) := by
    rw [Stock.net, mul_add, mul_one, mon_add]
    rfl
  rw [node, ← mul_assoc (mon r), b]
  exact (((lam i).mul s.fits.offset).mul (id_reads p rx).reads).add
    ((reads_neg_pow _ _).mul ry)

theorem entry_reads [RenderIntegrationTheory] (s : Stamp r raw c)
    (i p n) {x y : K} (hx : x ∈ c.rows.set) {k j : Hy ℤ}
    (rx : Reads x (↑k)) (ry : Reads y (↑j)) :
    Reads (wage c r i p (x,y) * node c r i p (x,y)^n) (entry (freqR r) raw i p n k j) := by
  rw [wage, mul_right_comm]
  exact ((hat_reads r ry).normSq.mul ((node_reads s i p rx ry).pow n)).mul
    ((s.amp (mid_mem hx p) (id_reads p rx) i).pow 2)

theorem mass_reads [RenderIntegrationTheory] [IntegrationTheory]
    (h : Funded c beats slack r) (s : Stamp r raw c) (i p n) :
    Reads (moment c r i p n) (Stock.mass (freqR r) (power (freqR r)) raw i p n) := by
  have L := (h.wageLift i p).mul (((Funded.nodeLift c r i p).mono (Set.subset_univ _)).pow n)
  rw [moment, tray, gridBoxZ_prod L]
  simp only [table]
  exact s.toHeader.row.sum (g := fun k => ∑ j ∈ Stock.side raw, entry (freqR r) raw i p n k j)
    (fun _ hx _ rx => s.toHeader.side.sum (g := entry (freqR r) raw i p n _)
      (fun _ _ _ ry => entry_reads s i p n hx rx ry))

theorem matches_of_stock [RenderIntegrationTheory] [IntegrationTheory]
    (h : Funded c beats slack r) (s : Stamp r raw c) {sr : Hy ℝ}
    (g : ∀ n, Ev (Stock.Stocked (freqR r) sr (stepR (1/2)) (power (freqR r)) n raw)) :
    Matches c r := by
  intro i p q
  funext n
  have e : moment c r i true n = moment c r i false n :=
    (mass_reads h s i true n).eq (mass_reads h s i false n)
      ((g n).mono fun k => k.2.2.2 i n le_rfl)
  cases p <;> cases q <;> simp [e]

theorem launch [ArcTheory] [IntegrationTheory] [GenericTheory]
    [RenderIntegrationTheory] [ElemTheory] [FourierTheory]
    {sr : Hy ℝ} (hr : 10 ≤ r) (hs : Reads slack sr) (hv : High 1 slack) :
    ∃ raw : Hy (Catalyst ℝ), ∃ c : Catalyst K,
      Ev (raw.GoodR (freqR r)) ∧
      (∀ n, Ev (raw.FineR n (freqR r) sr)) ∧
      c.Fits raw ∧ c.Good r ∧ c.Sharp slack ∧
      ∀ beats : K, Price (-(r * σG)) beats → IntK beats → Balance c beats r := by
  obtain ⟨a,g⟩ := Stock.full (power (freqR r))
    (.of_forall (fun _ => Complex.normSq_nonneg _)) hr hs hv
  have gr := (g 0).mono fun k => k.1
  have f (n) := (g n).mono fun k => k.2.1
  have s := decode gr
  let c := semantic a
  have good : c.Good r := s.sound
  have sharp := s.sharp f hs
  refine ⟨a,c,gr,f,s.fits,good,sharp,fun beats bp bi => ?_⟩
  have kit := Play.kit ⟨good,by rarith [hr],bp,bi⟩
  have e : c.offset = mon (1/2) :=
    s.fits.offset.eq (.mon _) ((g 0).mono fun k => k.2.2.1)
  have h : Funded c beats slack r := ⟨kit,sharp,hr,e.symm ▸ Price.mon _⟩
  exact h.balance (matches_of_stock h s g)

end Supply
end

section
open ZoomCalc

theorem theoryProvider [ElemTheory] [FourierTheory] [ArcTheory]
    [IntegrationTheory] [GenericTheory] [RenderIntegrationTheory] :
    Theory where
  triad := Variance.triad
  mask := Mask.rules
  boxes := Address.boxes
  kit g hr bp bi := Play.kit ⟨g,hr,bp,bi⟩
  extract := Moment.extracts
  launch := Supply.launch

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Catalyst.theoryProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst
