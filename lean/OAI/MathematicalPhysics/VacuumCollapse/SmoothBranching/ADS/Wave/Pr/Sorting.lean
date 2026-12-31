module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.AngularFam
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KOrder

/-!
# Listening for species

Reflecting proof: spacing and local control by probes (ADS `iprice`).
Here we quantify reading a unit transverse state at a threshold
(the Lorentzian tap). For the right sequence of thresholds in
a chamber, this picks up all species up to a point in a given
ordering of the widths.
We use this spacing to obtain the local rank estimate; we
place the probes in cells and in families of endpoints, and
control corrections also in two-weight norms.

* `tails`: Lorentzian tap integral is near a step matrix.
* `Device.control`: a scaled score controls any input key (unless zero).
* `Aligned`: placement criterion.
* `makeKeys` and `makeKeysOK`: the choices on the actual lattice.
* `makeReachLaw`: rank criterion there.
* `makeTrackLaw`: at endpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Sorting

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc Pack Mem Ultra
open scoped KOrder

section

variable [Zoom] {a b : K}

def d (a x : K) := ((1 + |a| * |x|)^2)⁻¹

theorem d_nn (a x : K) : 0 ≤ d a x := by unfold d; positivity

theorem d_lifts {X R : Type} [Reps X R] {U : Set X} {f : X → K}
    (h : LiftsOn f U) : LiftsOn (fun x => d a (f x)) U :=
  (((LiftsOn.const _).add ((LiftsOn.const _).mul h.abs)).pow _).inv fun _ _ => by positivity

variable [IntegrationTheory]

private theorem half_box (a b c : K)
    (hc : ∀ x ∈ Set.uIcc 0 b, c * x = |a| * |x|) :
    integralZ (boxZ 0 b) (d a) = b / (1 + |a| * |b|) := by
  have hn (x) (h : x ∈ Set.uIcc 0 b) : 1 + c*x ≠ 0 := by rw [hc x h]; positivity
  have hL : LiftsOn (fun x => x / (1+c*x)) (Set.uIcc 0 b) :=
    .div .id (.add (.const _) (.mul (.const _) .id)) hn
  refine (integralZ_eq_sub hL (d_lifts (a := a) .id) ?_).trans ?_
  swap; · rw [hc b Set.right_mem_uIcc, zero_div, sub_zero]
  intro x hx
  have hx' := Set.uIoo_subset_uIcc_self hx
  have hf : HasDifZ (fun x => x) x 1 1 := .id
  have hg := HasDifZ.add (HasDifZ.const (1:K)) (HasDifZ.mul (HasDifZ.const c) hf)
  refine (hf.div hg (hn x hx')).congr_value ?_
  rw [d, ← hc x hx', div_eq_mul_inv]
  karith

theorem d_box (a : K) (hb : 0 ≤ b) :
    integralZ (boxZ (-b) b) (d a) = 2*b / (1 + |a| * b) := by
  have h1 := half_box a b |a| (fun x hx => by
    rw [Set.uIcc_of_le hb] at hx
    rw [abs_of_nonneg hx.1])
  have h2 := half_box a (-b) (-|a|) (fun x hx => by
    rw [Set.uIcc_of_ge (neg_nonpos.mpr hb)] at hx
    rw [abs_of_nonpos hx.2, mul_neg, neg_mul])
  rw [← boxZ_add_k (b := 0) (d_lifts .id), h1, boxZ_symm_k (d_lifts .id), h2,
    abs_neg, abs_of_nonneg hb]
  karith

def flatten (y : Mem.Y) : K × K := (y 0, y 1)

omit [IntegrationTheory] in
theorem reindex : Cart.Reindex flatten := by
  let e : Unit ⊕ Unit ≃ (Σ _ : Fin 2, Unit) := {
    toFun := Sum.elim (fun _ => ⟨0, ()⟩) (fun _ => ⟨1, ()⟩)
    invFun := fun i => ![Sum.inl (), Sum.inr ()] i.1
    left_inv := by rintro (_|_) <;> rfl
    right_inv := by rintro ⟨i, _⟩; fin_cases i <;> rfl }
  exact ⟨e, by rintro y (_|_) <;> rfl⟩

theorem d_pair_box {b} (a : K) (ha : 0 < |a|) (hb : 0 ≤ b) :
    (∫ᶻ y : Y in (fun _ => -b)..(fun _ => b), d a (y 0) * d 1 (y 1)) ≤ 4 / |a| := by
  let F (x : K × K) := d a x.1 * d 1 x.2
  have h {U} : LiftsOn F U := (d_lifts LiftsOn.id.fst).mul (d_lifts LiftsOn.id.snd)
  change (∫ᶻ y in _.._, F (flatten y)) ≤ _
  rw [boxZ_reindex reindex h, boxZ_prod h]
  change (∫ᶻ x in -b..b, ∫ᶻ y in -b..b, d a x * d 1 y) ≤ _
  simp only [integralZ_const_mul, integralZ_mul_const, d_box _ hb]
  have hu (s : K) (hs : 0 < s) : 2*b / (1+s*b) ≤ 2/s := by
    rw [div_le_div_iff₀ (by positivity) hs]; karith
  calc
    _ ≤ (2/|a|) * (2/|1|) := mul_le_mul (hu _ ha) (hu _ (by positivity)) (by positivity)
      (by positivity)
    _ = _ := by rw [abs_one]; karith

variable [GenericTheory]

theorem cost {f : Y → K} {p : ℝ} {C}
    (hl : Lifts f) (hs : ∀ y, f y ≠ 0 → Price p y)
    (hn : ∀ y, 0 ≤ f y)
    (hc : 0 ≤ C) (ha : 0 < |a|) (hd : ∀ y, f y ≤ C * (d a (y 0) * d 1 (y 1))) :
    |integralZ volumeZ f| ≤ C * (4 / |a|) := by
  obtain ⟨s,hs'⟩ := exists_lt p
  let b := mon s
  have hb : -b ≤ b := neg_le_self (mon_pos s).le
  let μ : MeasureZ Y := boxZ (fun _ => -b) (fun _ => b)
  have hle : Cart.LE (fun _ : Fin 2 => -b) (fun _ => b) := fun _ => hb
  have : μ.Pos := boxZ_pos_of_le hle
  have hsupp (y) (hy : f y ≠ 0) : y ∈ μ.set := by
    refine mem_boxZ_set_pi.mpr fun i => ?_
    rw [boxZ_set_k, Set.uIcc_of_le hb]
    exact abs_le.mp ((hs y hy i).high hs').abs_lt_mon.le
  rw [abs_of_nonneg (volumeZ_nonneg (integrableZ_volumeZ.mpr ⟨hl, p, hs⟩) hn),
    volumeZ_eq_boxZ hl hle hsupp]
  have hg : Lifts (fun y : Y => C * (d a (y 0) * d 1 (y 1))) :=
    (LiftsOn.const _).mul ((d_lifts (.apply .id 0)).mul (d_lifts (.apply .id 1)))
  refine (integralZ_mono (hl.integrableZ μ) (hg.integrableZ μ) (fun y _ => hd y)).trans ?_
  rw [integralZ_const_mul]
  exact mul_le_mul_of_nonneg_left (d_pair_box _ ha (mon_pos s).le) hc

def listen (a : K) (u : Y → KC) :=
  ∫ᶻ y, (1+(a*y 0)^2)⁻¹ * pairZ (u y) (u y)

variable {M : K} {u : Y → KC}

omit [IntegrationTheory] [GenericTheory] in
theorem pair_eq (z : KC) : pairZ z z = z.abs^2 := by
  rw [pairZ_kc, KC.sq_abs, KC.normSq_apply, sq, sq]

omit [IntegrationTheory] in
theorem pair_bound (hd : ∀ y, (1 + Cart.size y)^10 * (u y).abs ≤ M)
    (y : Y) : (1+|y 0|)^2 * pairZ (u y) (u y) ≤ M^2 * (d 1 (y 0) * d 1 (y 1)) := by
  rw [pair_eq, d, d, abs_one, one_mul, one_mul, ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← mul_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀
  · exact mul_nonneg (mul_nonneg (by positivity) (KC.abs_nonneg _)) (by positivity)
  · refine le_trans ?_ (hd y)
    rw [mul_right_comm _ (KC.abs _)]
    apply mul_le_mul_of_nonneg_right _ (KC.abs_nonneg _)
    let s := 1 + Cart.size y
    have hj (j) : 1 + |y j| ≤ s :=
      add_le_add le_rfl (Cart.abs_coord_le_size y (show Cart.Index Y from ⟨j, ()⟩))
    have : 0 ≤ s := add_nonneg zero_le_one (Cart.size_nonneg _)
    calc
      _ ≤ s * (s*s) := by gcongr <;> exact hj _
      _ = s ^ 3 := by karith
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (Cart.size_nonneg _)) (by decide)

omit [IntegrationTheory] [GenericTheory] in
theorem weight (a) : Lifts (fun y : Y => (1+(a*y 0)^2)⁻¹) :=
  .inv (.add (.const _) (.pow (.mul (.const _) (.apply .id 0)) _)) fun _ _ => by positivity

omit [IntegrationTheory] [GenericTheory] in
theorem under (a x : K) : 0 ≤ 1 - (1 + (a*x)^2)⁻¹ ∧
    1 - (1 + (a*x)^2)⁻¹ ≤ a^2 * (1 + |x|)^2 := by
  have h : (1 + (a*x)^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨sub_nonneg.mpr h, ?_⟩
  calc
    _ = (a*x)^2 * (1 + (a*x)^2)⁻¹ := by field_simp; karith
    _ ≤ (a*x)^2 := mul_le_of_le_one_right (sq_nonneg _) h
    _ = a^2 * |x|^2 := by rw [sq_abs, mul_pow]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

omit [IntegrationTheory] [GenericTheory] in
theorem over (a x : K) : (1 + (a*x)^2)⁻¹ ≤ 2 * d a x := by
  rw [d, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    ← abs_mul, ← sq_abs (a*x)]
  karith [sq_nonneg (1-|a*x|)]

theorem fast
    (hb : PhaseBand 0 0 u)
    (hd : ∀ y, (1 + Cart.size y)^10 * (u y).abs ≤ M)
    (ha : 0 < |a|) :
    |listen a u| ≤ (2*M^2)*(4 / |a|) := by
  apply cost ((weight a).mul (LiftsOn.pairZ hb.lifts hb.lifts)) (p := -0) _ _ (by positivity) ha
  · intro y
    have hp := pair_bound hd y
    have he : 0 ≤ pairZ (u y) (u y) := by rw [pair_eq]; positivity
    have hh : pairZ (u y) (u y) ≤ M^2 * d 1 (y 1) :=
      calc
        _ ≤ _ := (le_mul_of_one_le_left he (one_le_pow₀
          (le_add_of_nonneg_right (abs_nonneg _)))).trans hp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (d_nn ..)
          (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))) (sq_nonneg _)
    exact (mul_le_mul (over a _) hh he (mul_nonneg (by norm_num) (d_nn ..))).trans_eq (by karith)
  · exact fun y hy => hb.support y fun h => hy (by rw [h, pairZ_zero_left, mul_zero])
  · intro y; rw [pair_eq]; positivity

theorem slow
    (hb : PhaseBand 0 0 u) (hu : kip2 u u = 1)
    (hd : ∀ y, (1 + Cart.size y)^10 * (u y).abs ≤ M) (a) :
    |listen a u - 1| ≤ (a^2*M^2)*4 := by
  have h : (∫ᶻ y, pairZ (u y) (u y)) = 1 := by rw [← kip2_re, hu, KC.one_re]
  have he : 1 - listen a u = ∫ᶻ y, (1 - (1+(a*y 0)^2)⁻¹) * pairZ (u y) (u y) := by
    simp only [sub_mul, one_mul, integralZ_sub, h, listen]
  rw [abs_sub_comm, he]
  refine (cost (((LiftsOn.const 1).sub (weight a)).mul (LiftsOn.pairZ hb.lifts hb.lifts))
    (p := -0) ?_ ?_ (show 0 ≤ a^2*M^2 by positivity) (a := 1) (by positivity) ?_).trans_eq ?_
  · exact fun y hy => hb.support y fun h => hy (by rw [h, pairZ_zero_left, mul_zero])
  · intro y; rw [pair_eq]; exact mul_nonneg (under ..).1 (sq_nonneg _)
  · intro y
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (under a _).2 (by rw [pair_eq]; positivity)
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (pair_bound hd y) (sq_nonneg _)
  · rw [abs_one, div_one]

omit [IntegrationTheory] [GenericTheory] in
theorem cheap (hM : 10^50 ≤ M) :
    (2*M^2)*(4 / M^20) ≤ 1 / 10^5 ∧ (((M^20)⁻¹)^2*M^2)*4 ≤ 1 / 10^5 := by
  have hp : 1 ≤ M := le_trans (by norm_num) hM
  have he : (2*M^2)*(4 / M^20) ≤ 1 / 10^5 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = M^2 * (8*10^5) := by karith
      _ ≤ M^2 * M := mul_le_mul_of_nonneg_left ((le_of_lt (by norm_num)).trans hM) (sq_nonneg _)
      _ = M^3 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hp (by decide)
  refine ⟨he, le_trans ?_ he⟩
  calc
    _ = (M^20)⁻¹ * (M^2 * (4 / M^20)) := by rw [div_eq_mul_inv]; karith
    _ ≤ _ := by
      rw [mul_assoc 2]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_one_of_one_le₀ (one_le_pow₀ hp)).trans (by norm_num)) (by positivity)

omit [IntegrationTheory] [GenericTheory] in
theorem listen_cap (t D : K) (u : Y → KC) :
    (kip2 u (Piper.cap t D u)).re = listen (t/D) u := by
  rw [kip2_re, listen]
  apply integralZ_congr
  intro y _
  dsimp only
  unfold Piper.cap
  rw [pairZ_smul_right, div_mul_eq_mul_div, mul_div_assoc]
  rfl

end

section
open Mem.Piper
variable [Request] [Design] [Block] [Loom] [IntegrationTheory] [GenericTheory]
  {C : Canopy} {R : Reed} {table : Word}

/-- The local listening matrix reads species tails within chamber. -/
theorem tails (h : R.Spaced C table) {i j} (hi : C.Active i) (hj : C.Active j)
    (e : |C.flag i| = |C.flag j|) :
    |R.listen C i j (table j) - if i ≤ j then 1 else 0| ≤ 1 / 10^5 := by
  rw [Reed.listen, ite_eq_left e, listen_cap]
  have hm : 0 < R.M^20 := pow_pos (lt_of_lt_of_le (by norm_num) h.large) _
  split
  next hij =>
    refine (slow (h.band hi) (h.unit hi) (h.bound hi) _).trans (le_trans ?_ (cheap h.large).2)
    rw [← sq_abs (table j / R.D i)]
    gcongr
    exact h.slow hi hj e hij
  next hij =>
    rw [sub_zero]
    have hf := h.fast hi hj e (lt_of_not_ge hij)
    refine (fast (h.band hi) (h.bound hi) (hm.trans_le hf)).trans (le_trans ?_ (cheap h.large).1)
    gcongr

end

/-! ## Local matrix reads -/

open Console Mem.Piper
variable [Request] [Design] [Block] [Loom]

/-- Factors for row scaling. -/
def norm (R : Reed) (ell : K) : Key → K
  | (i, none) => ell^2 / R.freq i
  | (_, some _) => ell

def amplified (R : Reed) (ell : K) (a : Aux) (k : Key) : K :=
  norm R ell k * score a k

theorem amp_none (R : Reed) (ell : K) (a : Aux) (i) :
    amplified R ell a (i, none) = ell^2 * a.y.nu i / R.freq i :=
  div_mul_eq_mul_div ..

theorem amp_press (R : Reed) (ell : K) (x : Knobs) (f : Key → Aux) (k) :
    amplified R ell (press x f) k = ∑ j, amplified R ell (f j) k * x j := by
  rw [amplified, score_press]
  simp only [amplified, press, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by karith

variable [Through] [Tide] [Chime]

/-- Column criterion for the rank estimate. -/
structure Device (c : Console) (r : ℝ) (ell : K) (table : Word) (R : Reed) : Prop where
  voice : c.s.Voice c.primary r ell table R
  width : Price 0 ell
  play (k) : c.Live k → (tableTune table k).Play c.s.can r ell (c.probe k)

omit [Through] [Tide] [Chime] in
/-- Leading matrix in scaled measurements. -/
def ear (C : Canopy) (R : Reed) (table : Word) : Key → Key → K
  | (i, none), (j, none) => R.listen C i j (table j)
  | (i, some k), (j, some l) => if i = j ∧ k = l then R.factor i k else 0
  | (_, none), (_, some _) => 0
  | (_, some _), (_, none) => 0

omit [Loom] [Through] [Tide] [Chime] in
theorem high_small {a : K} (h : High 0 a) : a ≺ₖ 1 := by
  rw [high_iff_kstrict, mon_zero] at h
  exact h.down

namespace Device

variable {c : Console} {r ell table R} (d : Device c r ell table R)

include d

theorem norm_price (k) (hk : c.Live k) : Price 0 (norm R ell k) := by
  rcases k with ⟨i, _|k⟩
  · simpa only [norm, mul_zero, sub_zero, zero_mul] using
      (d.width.pow 2).div (d.voice.spaced.freq hk).2
  · exact d.width

theorem sound (j) (hj : c.Live j) :
    R.sound c.s.can ell (tableTune table j) (c.response j) := by
  rcases j with ⟨j, _|k⟩ <;>
    exact d.voice.sound trivial (d.play _ hj)

local notation "A" => amplified R ell
local notation "E" => ear c.s.can R table

theorem coefficient (i j) (hi : c.Live i) (hj : c.Live j) :
    A (c.response j) i - E i j ≺ₖ 1 := by
  have h := d.sound j hj
  rcases i with ⟨i, _|k⟩
  · have g := h.detuning hi
    rw [amp_none]
    rcases j with ⟨j, _|l⟩
    · exact g
    · rw [ear, sub_zero]
      exact high_small g
  · have g := h.displacement hi k
    rcases j with ⟨j, _|l⟩
    · rw [ear, sub_zero]
      exact high_small g
    · exact g

theorem cross (i j) (hi : c.Live i) (hj : c.Live j) (h : i.2.isSome ≠ j.2.isSome) :
    High 0 (A (c.response j) i) := by
  rcases i with ⟨i, _|k⟩ <;> rcases j with ⟨j, _|l⟩
  · exact (h rfl).elim
  · rw [amp_none]
    exact (d.sound _ hj).detuning hi
  · exact (d.sound _ hj).displacement hi k
  · exact (h rfl).elim

variable {x : Knobs} {b : K}

theorem deaf (hs : c.Supported x) (hx : ∀ j, x j ≲ₖ b)
    (i) (hi : c.Live i) (h : A (press x c.response) i ≺ₖ b) :
    (∑ j, E i j * x j) ≺ₖ b := by
  rw [amp_press] at h
  have he : (∑ j, (A (c.response j) i - E i j) * x j) ≺ₖ₀ b := by
    refine .sum fun j _ => ?_
    by_cases hj : c.Live j
    · simpa only [one_mul] using (d.coefficient i j hi hj).little.mul_bound (hx j)
    · rw [hs j hj, mul_zero]
      exact .zero
  simp only [sub_mul, Finset.sum_sub_distrib] at he
  simpa only [sub_sub_cancel] using h.sub (he.strict h.nz)

end Device

omit [Loom] [Through] [Tide] [Chime] in
/-- On a chamber of bounded cardinality, the reading is close to taking
a tail sum. Not all readings can therefore be small. -/
theorem jumps {I : Type} [LinearOrder I] (s : Finset I) (hs : s.card ≤ 7)
    (x : I → K) (m : I) (hm : m ∈ s) (hx : ∀ j ∈ s, |x j| ≤ |x m|)
    (f : I → I → K)
    (hf : ∀ i ∈ s, ∀ j ∈ s, |f i j - if i ≤ j then 1 else 0| ≤ 1 / 10^5)
    (h : ∀ i ∈ s, (∑ j ∈ s, f i j * x j) ≺ₖ x m) : False := by
  have tails (i) (hi : i ∈ s) : |∑ j ∈ s with i ≤ j, x j| < |x m| / 2 := by
    let g := ∑ j ∈ s, f i j * x j
    have hg : |g| < (1/4)*|x m| := by
      simpa only [map_div₀, map_one, map_ofNat] using (kstrict_iff.mp (h i hi)) (1/4) (by norm_num)
    have he : |g - (∑ j ∈ s with i ≤ j, x j)| ≤ |x m|/4 := by
      unfold g
      rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ (s.card : K) * (1 / 10^5 * |x m|) := by
          refine Finset.sum_le_card_nsmul _ _ _ ?_ |>.trans_eq (nsmul_eq_mul ..)
          intro j hj

          rw [show (if i ≤ j then x j else 0) = (if i ≤ j then 1 else 0)*x j from by
            split <;> simp, ← sub_mul, abs_mul]
          exact mul_le_mul (hf i hi j hj) (hx j hj) (abs_nonneg _) (by norm_num)
        _ ≤ 7 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
        _ ≤ _ := by karith [abs_nonneg (x m)]
    rw [abs_sub_comm] at he
    karith [hg, (abs_sub_abs_le_abs_sub _ _).trans he]
  let u := (s.filter (m ≤ ·)).erase m
  have hu : |∑ j ∈ u, x j| ≤ |x m| / 2 := by
    rcases u.eq_empty_or_nonempty with z|h
    · rw [z, Finset.sum_empty, abs_zero]; positivity
    let i := u.min' h
    have ⟨hne, hi⟩ := Finset.mem_erase.mp (u.min'_mem h)
    have ⟨hi, him⟩ := Finset.mem_filter.mp hi
    have hl : m < i := lt_of_le_of_ne him hne.symm
    have e : u = s.filter (i ≤ ·) := by
      ext j
      rw [Finset.mem_filter]
      exact ⟨fun hj => ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).1, u.min'_le j hj⟩,
        fun hj => Finset.mem_erase.mpr ⟨(hl.trans_le hj.2).ne', Finset.mem_filter.mpr
          ⟨hj.1, (hl.trans_le hj.2).le⟩⟩⟩
    rw [e]
    exact (tails i hi).le
  have e := abs_sub (∑ j ∈ s with m ≤ j, x j) (∑ j ∈ u, x j)
  have add := Finset.add_sum_erase _ x (Finset.mem_filter.mpr ⟨hm, le_refl m⟩)
  rw [sub_eq_iff_eq_add.mpr add.symm] at e
  karith [tails m hm, hu, e]

namespace Device

variable {c : Console} {r ell table R} (d : Device c r ell table R) {x : Knobs}
local notation "C" => c.s.can
local notation "A" => amplified R ell
local notation "E" => ear c.s.can R table

variable [IntegrationTheory] [GenericTheory]
include d

theorem control (hs : c.Supported x) (k) :
    x k = 0 ∨ ∃ i, c.Live i ∧ x k ≲ₖ A (press x c.response) i := by
  by_contra! hn
  obtain ⟨m, _, hx⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|)
    ⟨k, Finset.mem_univ _⟩
  have hb j : x j ≲ₖ x m := .of_abs_le (hx j (Finset.mem_univ _))
  have hl : c.Live m := by
    by_contra h
    exact (hb k).nz hn.1 (hs m h)
  have ht i hi : (∑ j, E i j * x j) ≺ₖ x m :=
    d.deaf hs hb i hi ((show _ ≺ₖ _ from hn.2 i hi).trans_bound (hb k))
  rcases m with ⟨m, _|l⟩
  · let s := Finset.univ.filter fun j => |(C).flag j| = |(C).flag m|

    have hm : (C).Active m := hl
    have he j (hj : j ∈ s) := (Finset.mem_filter.mp hj).2
    have live j (hj : j ∈ s) : (C).Active j :=
      abs_ne_zero.mp ((he j hj) ▸ abs_ne_zero.mpr hm)
    refine jumps s ?_ (fun j => x (j, none)) m (by simp [s]) (fun j _ => hx _ (Finset.mem_univ _))
      (fun i j => R.listen C i j (table j)) ?_ ?_
    · rw [← Set.ncard_coe_finset, show (s : Set Clr) = {j | |(C).flag m| = |(C).flag j|} from
        Set.ext fun j => by simp [s, eq_comm]]
      exact d.voice.spaced.few hm
    · exact fun i hi j hj =>
        tails d.voice.spaced (live i hi) (live j hj) ((he i hi).trans (he j hj).symm)
    · intro i hi
      rw [Finset.sum_subset (Finset.subset_univ s)]
      · simpa only [Fintype.sum_prod_type, Fintype.sum_option, ear, zero_mul,
          Finset.sum_const_zero, add_zero] using ht (i, none) (live i hi)
      · intro j hj hn
        rw [Reed.listen, ite_eq_right, zero_mul]
        exact fun e => hn (Finset.mem_filter.mpr ⟨hj, e.symm.trans (he i hi)⟩)
  · have hp := ht _ hl
    rw [Finset.sum_eq_single (m, some l)] at hp
    · rw [ear, ite_eq_left ⟨rfl,rfl⟩] at hp
      apply hp
      simpa only [one_mul] using
        ((d.voice.spaced.factor hl l).mul (KSame.refl (x (m, some l)))).2
    · rintro ⟨i, _|k⟩ _ hne
      · rw [ear, zero_mul]
      · rw [ear, ite_eq_right, zero_mul]
        rintro ⟨rfl,rfl⟩; exact hne rfl
    · exact fun h => (h (Finset.mem_univ _)).elim

theorem reach : c.Reach := by
  intro x hs q h
  suffices Price q x from this.mono (sub_le_self _ (by positivity))
  intro k
  rcases d.control hs k with e | ⟨i, hi, g⟩
  · rw [e]; exact .zero
  · rw [price_iff_kbound]
    refine g.up.trans (price_iff_kbound.mp ?_)
    simpa only [amplified, zero_add] using (d.norm_price i hi).mul (h i)

theorem tiny (hs : c.Supported x)
    (h : ∀ i, c.Live i → High 0 (A (press x c.response) i)) : High 0 x := by
  refine high_pi_iff.mpr fun k => ?_
  rcases d.control hs k with e | ⟨i, hi, g⟩
  · rw [e]; exact .zero
  · rw [high_iff_kstrict]
    exact g.up.trans_strict (high_iff_kstrict.mp (h i hi))

theorem odd_tiny (hs : c.Supported x) (hx : Price 0 x)
    (h : ∀ i, c.Live i → i.2.isSome → High 0 (A (press x c.response) i)) :
    ∀ i k, High 0 (x (i, some k)) := by
  let y : Knobs := fun j => if j.2.isSome then x j else 0
  suffices High 0 y from fun i k => high_pi_iff.mp this (i, some k)
  apply d.tiny (fun j hj => by simp only [y, hs j hj, ite_self])
  intro i hi
  let a : K := if i.2.isSome then 1 else 0
  have hu : High 0 (A (press x c.response) i * a) := by
    unfold a
    split
    · rw [mul_one]; exact h i hi ‹_›
    · rw [mul_zero]; exact .zero
  rw [← sub_add_cancel (A (press y c.response) i) (A (press x c.response) i * a)]
  refine High.add ?_ hu
  rw [amp_press, amp_press, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine High.sum fun j _ => ?_
  rw [mul_assoc, ← mul_sub]
  by_cases hj : c.Live j
  · unfold a y
    split <;> split <;> simp only [mul_one, sub_self, mul_zero, sub_zero, zero_sub, mul_neg]
    · exact .zero
    · simpa only [add_zero] using (d.cross i j hi hj (by grind)).mul_price (hx j)
    · simpa only [add_zero] using ((d.cross i j hi hj (by grind)).mul_price (hx j)).neg
    · exact .zero
  · simp only [y, hs j hj, zero_mul, ite_self, sub_self, mul_zero]
    exact .zero

variable {a : Aux}

omit d [IntegrationTheory] [GenericTheory] [Chime] in
theorem amp_eq (R : Reed) (ell : K) (e : score (press x c.response) = -score a) (i) :
    amplified R ell (press x c.response) i = -amplified R ell a i := by
  simp only [amplified, e, Pi.neg_apply, mul_neg]

theorem quiet (hs : c.Supported x) (e : score (press x c.response) = -score a)
    {t} (h : R.sound c.s.can ell t a) (ht : t = .hush ∨ ∃ δ, t = .shove δ) : High 0 x := by
  refine d.tiny hs fun i hi => ?_
  rw [amp_eq _ _ e i]
  apply High.neg
  rcases i with ⟨i, _|k⟩
  · rw [amp_none]
    rcases ht with rfl | ⟨_,rfl⟩ <;> exact h.detuning hi
  · rcases ht with rfl | ⟨_,rfl⟩ <;> exact h.displacement hi k

local notation "L" => K.sqrt K.logSize

theorem sky (hs : c.Supported x) (e : score (press x c.response) = -score a)
    (h : R.sound c.s.can ell .sky a) :
    (∀ j, x j * L ≲ₖ[haze] 1) ∧ (∀ i k, High 0 (x (i, some k))) := by
  have hl : ExactPrice 0 L := by simpa using ExactPrice.logSize.sqrt K.logSize_pos.le
  have ho i (hi : c.Live i) (oi : i.2.isSome) : High 0 (A (press x c.response) i) := by
    rw [amp_eq _ _ e i]
    rcases i with ⟨i, _|k⟩
    · contradiction
    · exact High.neg (h.displacement hi k)
  have hx j : x j * L ≲ₖ[haze] 1 := by
    rcases d.control hs j with z | ⟨i, hi, b⟩
    · rw [z, zero_mul]; exact .zero
    refine (b.up.mul .rfl).trans ?_
    rcases i with ⟨i, _|k⟩
    · rw [amp_eq _ _ e, amp_none, neg_mul]
      exact KBound.neg (h.detuning hi)
    · have hz : High 0 (A (press x c.response) (i, some k) * L) := by
        simpa only [zero_add] using (ho _ hi rfl).mul_price hl.1
      exact (high_small hz).bound.up
  refine ⟨hx, d.odd_tiny hs (fun j => ?_) ho⟩
  simpa only [mul_div_cancel_right₀ _ hl.2.ne_zero, sub_zero] using (haze_price (hx j)).div hl.2

end Device

end

section
open ZoomCalc Pack Mem Ultra Screen
open scoped KOrder Matrix

/-! ## Choosing probes -/

section
variable [Zoom]

theorem gentle_zero : (0 : Call).Gentle where
  tap := .const _
  growth _ _ _ _ := .zero
  mix := .zero
  slope := .zero

theorem gentle_odd (k : Fin 4) : (Piper.odd k).Gentle := by
  have hu : Price 0 (arr2 0 (1:K)) := by
    intro i; fin_cases i; exact .zero; exact .one
  have hv : Price 0 (arr2 (-1:K) 0) := by
    intro i; fin_cases i; exact Price.one.neg; exact .zero
  fin_cases k
  · exact ⟨.id', fun _ _ _ h => h, .zero, .zero⟩
  · exact { gentle_zero with slope := Price.one.neg }
  · exact { gentle_zero with mix := hu }
  · exact { gentle_zero with mix := hv }

theorem gentle_tap [ArcTheory] {t : K} (ht : Price 0 t) : (Piper.tap t).Gentle := by
  have h (x : K) : Low 0 (1 + (t*x)^2) := by
    refine ExactPrice.one.low.of_abs_le ?_
    rw [abs_one, abs_of_pos (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨?_, fun _ ha {x} _ => (h x).inv.mono (by simpa using ha), .zero, .zero⟩
  refine RegularZ.inv_of_ball (.add (.const _) (.pow (.mul (.const _) .id') _)) ?_
  intro x _
  have hd y (hy : y ∈ kBall 0 x) : Price 0 (t*y - t*x) := by
    rw [← mul_sub]
    have a : Price 0 (y-x) := (show High 0 (y-x) from hy).price
    simpa only [add_zero] using ht.mul a
  by_cases ha : Price 0 (t*x)
  · refine ⟨0, fun y hy => ⟨Price.one.add ?_, h y⟩⟩
    simpa only [sub_add_cancel, mul_zero] using ((hd y hy).add ha).pow 2
  · obtain ⟨p, hp⟩ := exists_exact (Low.of_not ha).ne_zero
    have hneg : p < 0 := not_le.mp (mt hp.price_iff.mpr ha)
    refine ⟨(2:ℕ)*p, fun y hy => ?_⟩
    rw [add_comm]
    have hx : ExactPrice p (t*y) := by
      rw [← sub_add_cancel (t*y) (t*x), add_comm]
      exact hp.add ((hd y hy).high hneg)
    exact (hx.pow 2).add (Price.one.high (mul_neg_of_pos_of_neg (by norm_num) hneg))

local notation "V" => Fin 3 → K

private def tensor (q : K) (z v : V) : Spectrum2 :=
  Matrix.of fun i j => q * z i * v j

private theorem tensor_mul (Q : Spectrum2) (q : K) (z v : V) :
    Q * tensor q z v * Qᵀ = tensor q (Q *ᵥ z) (Q *ᵥ v) := by
  ext i j
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  rw [Finset.mul_sum]
  -- Goal double sum
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by karith

private def voxel (a b : K) (z v : V) : Spectrum :=
  (tensor a z v, fun i j => tensor (b*z i*z j) z z)

private theorem voxel_observe (Q : Spectrum2) (a b : K) (z v : V) :
    Spectrum.observe Qᵀ (voxel a b z v) = voxel a b (Q *ᵥ z) (Q *ᵥ v) := by
  simp only [Spectrum.observe, voxel, Matrix.transpose_transpose, tensor_mul]
  congr 1
  ext i j k l
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensor, Matrix.of_apply,
    Matrix.transpose_apply]
  -- expand the first two rotated factors
  rw [show (Q *ᵥ z) i = ∑ p, Q i p * z p from rfl,
    show (Q *ᵥ z) j = ∑ p, Q j p * z p from rfl]

  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by karith

variable [Chime]

private theorem voxel_tuning (p : Call) (frm : KS3) (R ell x : K) :
    let z := frm.rotate *ᵥ arr3 0 0 1
    let m := frm.rotate *ᵥ arr3 (p.mix 0) (p.mix 1) 0
    let c := p.slope * R / (2*ell)
    p.tuning frm R ell x =
      voxel (R^2 / Chime.quad) (-c*R^4 / Chime.fourth) z
        ((p.tap x + c) • z + ell⁻¹ • m) := by
  unfold Call.tuning voxel tensor
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]

/-- Covariance in the frame. -/
theorem observe_probe (p : Call) (Q : Spectrum2) {frm frm' : KS3}
    (e : frm'.rotate = Q * frm.rotate) (τ R ell w t : K) :
    Spectrum.observe Qᵀ (p.probe frm τ R ell w t) = p.probe frm' τ R ell w t := by
  rw [Call.probe, Call.probe, Spectrum.observe_smul, voxel_tuning, voxel_tuning]
  rw [voxel_observe, e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]

theorem lifts_white {X T : Type} [Reps X T] {u : Set X}
    {frm : X → KS3} {ell t : X → K} {p : Call}
    (hg : p.Gentle)
    (hf : LiftsOn (fun x => (frm x).rotate) u)
    (he : LiftsOn ell u) (hn : ∀ x ∈ u, ell x ≠ 0)
    (ht : LiftsOn t u) :
    LiftsOn (fun x => p.probe (frm x) 0 1 (ell x) 1 (t x)) u := by
  have hz := hf.mulVec (.const (arr3 0 0 1))
  have hm := hf.mulVec (.const (arr3 (p.mix 0) (p.mix 1) 0))
  have hc := (LiftsOn.const (p.slope * 1)).div ((LiftsOn.const 2).mul he)
    (fun x hx => mul_ne_zero (by norm_num) (hn x hx))
  have hp := hg.tap.liftsOn.comp (((LiftsOn.const 0).sub ht).div he hn)
    (fun _ _ => Set.mem_univ _)
  dsimp only [Call.probe, Call.window, Call.tuning]
  simp only [div_one, one_mul]
  refine LiftsOn.smul (.smoothTransition
    (.sub (.const _) (.mul (.const _) (.pow (.sub (.const _) ht) _)))) ?_
  refine .pair (.matrix fun i j => ?_) (.pi fun i => .pi fun j => .matrix fun k l => ?_)
  · exact ((LiftsOn.const _).mul (hz.apply i)).mul
      (((hp.add hc).mul (hz.apply j)).add ((hm.apply j).div he hn))
  · let g := hc.neg.mul (.const ((1:K)^4))
    have gd : LiftsOn (fun x => -(p.slope * 1 / (2*ell x)) * 1^4 / Chime.fourth) u :=
      by simpa only [div_eq_mul_inv] using g.mul (.const Chime.fourth⁻¹)
    exact (((gd.mul (hz.apply i)).mul (hz.apply j)).mul (hz.apply k)).mul (hz.apply l)

end

variable [Request] [Design] [Block] [Loom]
open Classical

/-- Test windows per color. Same window shared on an ordinary cell. -/
structure Sights where
  τ : Word
  radius : Word
  span : Word

structure Sights.Ready (a : Sights) (C : Canopy) : Prop where
  time (i) : Price 0 (a.τ i)
  radius (i) : ExactPrice 0 (a.radius i)
  span (i) : ExactPrice 0 (a.span i)
  matchOn {i j} : C.Active i → C.Active j → |C.flag i| = |C.flag j| →
    a.τ j = C.τ i ∧ a.radius j = |C.impact i|
  off {i j} : C.Active i → C.Active j → |C.flag i| ≠ |C.flag j| →
    2 * |a.span j| ≤ |a.τ j - C.τ i|

def white : Sights := ⟨0, 1, 1⟩

theorem white_ready {C : Canopy} (ht : C.τ = 0) (hb : C.b = 1)
    (hf : ∀ i, C.Active i → |C.flag i| = 1) :
    white.Ready C where
  time _ := .zero
  radius _ := .one
  span _ := .one
  matchOn _ _ _ := by
    rw [ht, Canopy.impact, hb, Pi.one_apply, one_mul]
    split <;> simp [white]
  off hi hj ne := (ne ((hf _ hi).trans (hf _ hj).symm)).elim

/-- Separate the primary chambers in time. -/
theorem sights_exist {C : Canopy} (h : C.Basic true) : ∃ a : Sights, a.Ready C := by
  have span (j) : ∃ w, ExactPrice 0 w ∧
      ∀ i, C.Active i → C.Active j → |C.flag i| ≠ |C.flag j| → 2 * |w| ≤ |C.τ j - C.τ i| := by
    let s := Finset.univ.filter fun i =>
      C.Active i ∧ C.Active j ∧ |C.flag i| ≠ |C.flag j|
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hb⟩ := Finset.exists_min_image s (fun i => |C.τ j - C.τ i|) hs
      obtain ⟨_, hi, hj, ne⟩ := Finset.mem_filter.mp hi
      have two : ExactPrice 0 (2 : K) := by
        simpa only [map_ofNat] using ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num)
      have hu := h.τ_apart rfl j i hj hi (Ne.symm ne)
      refine ⟨(C.τ j - C.τ i)/2, by simpa only [sub_zero] using hu.div two, ?_⟩
      intro j' hj' _ hjn
      rw [abs_div, abs_of_pos (show (0:K) < 2 by norm_num)]
      exact (show 2 * (|C.τ j - C.τ i|/2) = |C.τ j - C.τ i| by karith).le.trans
        (hb _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hj, hjn⟩))
    · exact ⟨1, .one, fun i hi hj e => (hs ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hj, e⟩⟩).elim⟩
  choose w hw using span
  refine ⟨⟨fun i => if C.Active i then C.τ i else 0,
      fun i => if C.Active i then C.b i else 1, w⟩, ?_, ?_, fun i => (hw i).1, ?_, ?_⟩
  · intro i; dsimp only; split
    · exact h.τ_price ‹_›
    · exact .zero
  · intro i; dsimp only; split
    · exact h.b_price ‹_›
    · exact .one
  · intro i j hi hj e
    dsimp only
    obtain ⟨ht,hb⟩ := h.chamber hi e
    rw [ite_eq_left hj, ite_eq_left hj, Canopy.impact, abs_mul,
      abs_of_pos (h.b_pos hi), ht, hb]
    split <;> simp
  · intro i j hi hj e
    dsimp only
    rw [ite_eq_left hj]
    exact (hw j).2 i hi hj e

/-- Clip only the inactive tap rows; all live taps are gentle by spacing. -/
def call (table : Word) : Key → Call
  | (j, none) => if Price 0 (table j) then Piper.tap (table j) else 0
  | (_, some k) => Piper.odd k

theorem gentle [ArcTheory] (table : Word) (k) : (call table k).Gentle := by
  rcases k with ⟨j, _|k⟩
  · rw [call]
    split
    · exact gentle_tap ‹_›
    · exact gentle_zero
  · exact gentle_odd k

private theorem tableTap (table : Word) (C : Canopy) (j i) :
    (tableTune table (j, none)).call C i =
      if |C.flag i| = |C.flag j| then Piper.tap (table j) else 0 := rfl

theorem call_eq {C : Canopy} {table : Word} (k) (h : Price 0 (table k.1)) (i) :
    (tableTune table k).call C i = if |C.flag i| = |C.flag k.1| then call table k else 0 := by
  rcases k with ⟨_, _|_⟩
  · rw [tableTap, call, ite_eq_left h]
  · rfl

variable [Chime]

def probes (a : Sights) (table : Word) (ell : K) (frm : KS3) (k : Key) : Signal :=
  (call table k).probe frm (a.τ k.1) (a.radius k.1) ell (a.span k.1)

section
variable [Through] [Tide]
open Mem.Piper

/-- Console outfitted with the device. -/
structure Aligned (c : Console) (r : ℝ) (a : Sights) (table : Word) (ell : K)
    (R : Reed) : Prop where
  tier : 0 ≤ r ∧ r ≤ 2
  width : ExactPrice r ell
  voice : c.s.Voice c.primary r ell table R
  ready : a.Ready c.s.can
  probe : c.probe = probes a table ell c.s.can.frm

namespace Aligned

variable [ArcTheory] [Symbols]
variable {c : Console} {r a table ell R} (h : Aligned c r a table ell R)

include h

theorem broad (k) : BroadAt r (c.probe k) := by
  rw [h.probe]
  exact Symbols.probe_broad h.tier.1 h.tier.2 _ (gentle ..) (h.ready.time _)
    (h.ready.radius _) h.width (h.ready.span _)

theorem play (k) (hk : c.Live k) :
    (tableTune table k).Play c.s.can r ell (c.probe k) := by
  have live : c.s.can.Active k.1 := by
    rcases k with ⟨i, _|m⟩
    · exact hk
    · exact hk.1
  have soft := h.voice.spaced.soft live
  refine ⟨?_, fun _ => h.broad k, ?_, ?_⟩
  · rcases k with ⟨i, _|m⟩
    · exact ⟨live,soft⟩
    · exact hk
  · intro _ i hi
    rw [call_eq k (haze_price soft), h.probe, probes]
    let b : Line := ⟨c.s.can.frm, c.s.can.τ i, c.s.can.impact i⟩
    split
    · obtain ⟨ht,hb⟩ := h.ready.matchOn hi live ‹_›
      rw [ht, hb]
      exact Symbols.rings_probe b (call table k) ell (h.ready.span _)
    · exact Symbols.rings_off b _ (call table k) _ _ (h.ready.span k.1) (h.ready.off hi live ‹_›)
  · intro _ i hi
    rw [call_eq k (haze_price soft)]
    split
    · exact gentle ..
    · exact gentle_zero

theorem device : Device c r ell table R :=
  ⟨h.voice, h.width.1.mono h.tier.1, h.play⟩

/-- A static key also realizes the hush excitation in ordinary geometry. -/
theorem hush {j} (hl : c.s.can.Active j) (hj : table j = 0)
    (hf : ∀ i, c.s.can.Active i → |c.s.can.flag i| = 1) :
    Tune.hush.Play c.s.can r ell (c.probe (j, none)) := by
  refine ⟨trivial, fun _ => h.broad _, ?_, fun _ _ _ => gentle_tap .zero⟩
  intro _ i hi
  have g := (h.play (j,none) hl).rings rfl i hi
  rw [tableTap, ite_eq_left ((hf i hi).trans (hf j hl).symm), hj] at g
  exact g

end Aligned
end
end

/-! ## Keys -/

section
open ZoomCalc Ultra Screen Mem Mem.Piper WGeo
open scoped KOrder Matrix

variable [Request] [Design] [Book] [Block] [Loom]

omit [Book] [Loom] in
theorem width {p : Port} (h : p.Admits) :
    ∃ r, ExactPrice r p.ell ∧ 0 ≤ r ∧ r ≤ baseTier := by
  obtain ⟨r, hr⟩ := exists_exact h.ell_pos.ne'
  exact ⟨r, hr, zero_le_one.trans (hr.price_iff.mp h.ell_price),
    neg_le_neg_iff.mp (hr.inv.price_iff.mp h.ell_inv)⟩

variable [Through] [Tide] [Chime] [Prime]

local instance : Nonempty Sights := ⟨white⟩

def primarySights := Classical.epsilon (α := Sights) fun a => a.Ready Prime.stem.can

def primaryTable := Classical.epsilon fun t => ∃ R, Prime.stem.Voice true (1-a₀) plume t R

def primaryProbe : Key → Signal :=
  probes primarySights primaryTable plume Prime.stem.can.frm

variable [Palette] [PaletteAngle] [ProbeTone]

def pale (frm : KS3) (p : Port) := probes white ProbeTone.table p.ell frm

omit [Book] [Prime] in
theorem pale_observe (Q : Spectrum2) {frm frm' : KS3}
    (e : frm'.rotate = Q * frm.rotate) (p : Port) (k t) :
    Spectrum.observe Qᵀ (pale frm p k t) = pale frm' p k t :=
  observe_probe _ _ e ..

omit [Book] [Prime] in
theorem pale_lifts [ArcTheory] {X T : Type} [Reps X T] {u : Set X}
    {frm : X → KS3} {p : X → Port} {t : X → K} (k)
    (hf : LiftsOn frm u)
    (hp : LiftsOn p u) (ha : ∀ x ∈ u, (p x).Admits)
    (ht : LiftsOn t u) :
    LiftsOn (fun x => pale (frm x) (p x) k (t x)) u := by
  have rot : LiftsOn (fun x => (frm x).rotate) u := KS3.lifts_rotate.comp hf (Set.mapsTo_univ ..)
  have pt : LiftsOn (fun x => Port.tuple (p x)) u := hp
  exact lifts_white (gentle ..) rot pt.fst (fun x h => (ha x h).ell_pos.ne') ht

variable [Script] [Loft]

/-- The controls for actual stations. A fixed table works even in families. -/
@[instance_reducible]
def makeKeys : Keys where
  probe i := if i = 0 then primaryProbe else pale (Loft.tray i).frm (Script.port i)

variable [Vapor]
def venue (i : Site) : Console :=
  ⟨Loft.stem i, decide (i = 0), makeKeys.probe i⟩

variable [ProbePrimary] [Lock.Foundry] [LoftLinks]

theorem aligned_venue (i : Site) :
    ∃ r a table ell R, Aligned (venue i) r a table ell R ∧ r ≤ baseTier := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨R, hv⟩ : ∃ R, Prime.stem.Voice true (1-a₀) plume primaryTable R :=
      Classical.epsilon_spec ProbePrimary.get
    have hb : Prime.stem.can.Basic true := by
      rw [← LoftLinks.primary]
      simpa using (LoftLinks.perfect base_mem_acres 0).deck.valid.basic
    refine ⟨_, primarySights, primaryTable, plume, R, ⟨?_, plume_price, ?_, ?_, ?_⟩, ?_⟩
    · price []
    · simpa [venue, LoftLinks.primary] using hv
    · simpa only [venue, LoftLinks.primary] using
        (show primarySights.Ready Prime.stem.can from Classical.epsilon_spec (sights_exist hb))
    · simp only [venue, LoftLinks.primary]
      exact ite_eq_left rfl
    · price []
  · obtain ⟨hp, ht, hσ⟩ := LoftLinks.script hi
    obtain ⟨r, hr, h₁, h₂⟩ := width hp
    obtain ⟨_, R, hv, _⟩ := ProbeTone.get hp ht hσ hr i.spin
    refine ⟨_, white, ProbeTone.table, _, R, ⟨⟨h₁, h₂.trans (by price [])⟩, hr, ?_, ?_, ?_⟩, h₂⟩
    · simpa only [venue, hi, decide_false, LoftLinks.ordinary hi, Loft.dye] using hv
    · have g := LoftLinks.run hi
      simpa only [venue, LoftLinks.ordinary hi] using white_ready g.τ g.b (@g.flag)
    · exact ite_eq_right hi

variable [ArcTheory] [Symbols]

theorem broad_venue (i k) : Broad (makeKeys.probe i k) := by
  obtain ⟨_, _, _, _, _, h, hp⟩ := aligned_venue i
  exact (h.broad k).mono hp

theorem makeKeysOK [ScriptOK] : @Keys.OK _ _ _ _ makeKeys := by
  let := makeKeys
  refine ⟨broad_venue, fun k => ?_⟩
  have hb := broad_venue 0 k
  have e : makeKeys.probe 0 = primaryProbe := ite_eq_left rfl
  rw [e] at hb
  have h₁ : Lifts (fun p : Site × K => primaryProbe k p.2) :=
    hb.reg.liftsOn.comp (.snd .id) fun _ _ => Set.mem_univ _
  have hf := LoftLinks.joint.frm
  have h₂ : Lifts (fun p : Site × K => pale (Loft.tray p.1).frm (Script.port p.1) k p.2) :=
    pale_lifts k (hf.comp (.fst .id) (fun _ _ => Set.mem_univ _))
      (ScriptOK.lifts_port.comp (.fst .id) (fun _ _ => Set.mem_univ _))
      (fun _ _ => ScriptOK.port_admits _) (.snd .id)
  obtain ⟨f,hf⟩ := h₁
  obtain ⟨g,hg⟩ := h₂
  refine ⟨fun p => if round p.1 = round (rep (0:Site)) then f p else g p,
    fun p hp x h => ?_⟩
  change Reads ((if p.1 = 0 then primaryProbe else pale _ _) k p.2) _
  rw [ite_apply, ite_apply]
  exact reads_ite (Site.eq_ev h.fst (.rep 0)) (hf hp h) (hg hp h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Pr.Sorting.makeKeys
  SmoothBranching.ADS.Wave.Pr.Sorting.makeKeysOK

variable [IntegrationTheory] [GenericTheory]

theorem makeReachLaw : @ReachLaw _ _ _ _ _ _ makeKeys _ _ := by
  let := makeKeys
  refine ⟨fun i => ?_⟩
  obtain ⟨_, _, _, _, _, h, _⟩ := aligned_venue i
  exact h.device.reach

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Sorting.makeReachLaw

end

/-! ## Endpoints -/

open ZoomCalc Ultra Screen Mem Mem.Palette Mem.Piper WGeo Donors
open scoped KOrder Matrix

private theorem endRoad [Request] [Design] [Block] : 1 ∈ road := ⟨by norm_num, by norm_num⟩
private theorem centerPond [Request] [Design] [Block] : 1 ∈ pond := ⟨by norm_num, by norm_num⟩

variable [Request] [Design] [Block] [Loom] [Through] [Book] [Prime]
  [Palette] [PaletteOK] {p : Port} {σ : K}

/-- Body frame at the endpoint, independent of mass. -/
def frame (p : Port) := (stopDye p 1).stem.can.frm

private theorem rise (hp : p.Admits) (hs : σ ∈ pond) :
    (go p 1 σ 0).s = p.rise := by
  obtain ⟨a, ha, _, e⟩ := PaletteOK.taper hp endRoad hs 0
  have u := (PaletteOK.run hp endRoad hs 0).circle
  rw [PaletteOK.endpt hp hs] at u
  refine (K.sqrt_eq ?_ (eq_sub_of_add_eq u)).symm
  rw [e, mul_one]
  exact mul_nonneg ha.le (K.sqrt_nonneg _)

theorem frame_eq (hp : p.Admits) (hs : σ ∈ pond) :
    (go p 1 σ 0).stem.can.frm = frame p := by
  rw [frame, stopDye, (PaletteOK.run hp endRoad hs 0).frm,
    (PaletteOK.run hp endRoad centerPond 0).frm,
    PaletteOK.endpt hp hs, PaletteOK.endpt hp centerPond, rise hp hs, rise hp centerPond]

theorem frame_turn (hp : p.Admits) (hs : σ ∈ pond) (α) :
    (go p 1 σ α).stem.can.frm = KS3.az α * frame p := by
  conv => lhs; rw [← zero_add α, PaletteOK.turn hp endRoad hs]
  rw [← frame_eq hp hs]
  rfl

variable [Tide] [Chime] [PaletteAngle] [ProbeTone]

/-- A family of probes at ports. -/
def ports (p : Port) := pale (frame p) p

theorem ports_lifts [ArcTheory] (k) :
    LiftsOn (fun z => ports z.1 k z.2) (all ×ˢ Set.univ) := by
  have hj := PaletteOK.joint (U := all ×ˢ (Set.univ : Set K))
    (fun y hy => ⟨hy.1, endRoad, centerPond⟩)
    (.fst .id) (.const 1) (.const 1) (.const 0)
  exact pale_lifts k hj.stem.frm (.fst .id) (fun _ h => h.1) (.snd .id)

section
variable [ArcTheory] [Symbols] [IntegrationTheory] [GenericTheory]
local notation "table" => ProbeTone.table

theorem ports_control (hp : p.Admits) (hs : σ ∈ pond) :
    (∀ r, Low r p.ell → ∀ k, BroadAt r (ports p k)) ∧
    (pod (stopDye p σ) (ports p)).Reach ∧
    (p.ts = 0 → ∀ r, ExactPrice r p.ell → Tracking (stopDye p σ) (ports p) p r table) := by
  obtain ⟨r, hr, hr₁, hr₂⟩ := width hp
  obtain ⟨ha, R, hv, he⟩ := ProbeTone.get hp endRoad hs hr 0
  have g := PaletteOK.run hp endRoad hs 0
  have h : Aligned (pod (stopDye p σ) (ports p)) r white table p.ell R := by
    refine ⟨⟨hr₁, hr₂.trans (by price [])⟩, hr, hv, white_ready g.τ g.b (@g.flag), ?_⟩
    dsimp only [pod, stopDye]
    rw [frame_eq hp hs]
    rfl
  refine ⟨fun r' hl k => (h.broad k).mono (hr.low_iff.mp hl), h.device.reach, ?_⟩
  rintro hz r' hr'
  rw [le_antisymm (hr.price_iff.mp hr'.1) (hr.low_iff.mp hr'.2)]
  have ph := h.hush ha ProbeTone.static (@g.flag)
  have enc := he hz rfl rfl
  have silent {P : Prop} (h : false = true) : P := Bool.noConfusion h
  refine ⟨h.play _, ph, ?_, ?_, ?_⟩
  · intro y hy
    exact h.device.quiet hy.1 hy.2 (enc.sound (t := .hush) trivial ph) (.inl rfl)
  · intro y hy
    obtain ⟨u,v⟩ := h.device.sky hy.1 hy.2
      (enc.sound trivial ⟨trivial, silent, silent, silent⟩)
    exact fun i => ⟨u _,v i⟩
  · intro δ y hδ hy
    exact h.device.quiet hy.1 hy.2 (enc.sound hδ
      ⟨enc.active, silent, silent, silent⟩) (.inr ⟨δ,rfl⟩)

end

variable [Script] [Loft] [Vapor] [Lock.Foundry] [LoftLinks]

theorem makeTrackLaw [ArcTheory] [Symbols] [IntegrationTheory] [GenericTheory] :
    @TrackLaw _ _ _ _ _ _ _ _ _ _ _ makeKeys := by
  let := makeKeys
  refine ⟨⟨ports, ?_, ports_lifts, ?_, ?_, ?_⟩⟩
  · exact fun hp => (ports_control hp centerPond).1
  · intro i hi h1 k t
    obtain ⟨hp,_,hs⟩ := LoftLinks.script hi
    have f : (Loft.tray i).frm = KS3.az i.spin * frame (Script.port i) := by
      change (Loft.stem i).can.frm = _
      rw [LoftLinks.ordinary hi, Loft.dye, h1, frame_turn hp hs]
    have e : Keys.probe i = pale (Loft.tray i).frm (Script.port i) := ite_eq_right hi
    rw [e, ports, f]
    exact (pale_observe _ (KS3.rotate_mul ..) _ k t).symm
  · exact fun hp hs => (ports_control hp hs).2.1
  · exact fun hp hs => (ports_control hp.1 hs).2.2 hp.2 _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Sorting.makeTrackLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Sorting
