module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Foil stencil

We use binomial finite differences of unlimited order. The degree and
weights cost price zero. We may and do choose the order sufficiently
slowly in relation to a given unlimited parameter. The moments vanish
on polynomials of all (standard) degrees. Nevertheless we detect the
rational pole. In fact the zeroth tag node alone dominates there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom]

open Ultra

structure Stencil (h : K) where
  n : K
  m : K
  int : IntK n
  big (x : ℝ) : K.real x ≤ n
  cap : n + 1 ≤ m
  safe (l : ℕ) : m ^ l ≤ h
  cheap : Price 0 m
  wt : K → K
  lift : LiftsOn wt gridZ.set
  start : wt 0 = 1
  price {x} : IntK x → |wt x| ≤ m
  edge {x} : IntK x → x ∈ Set.Icc 0 n → 1 ≤ |wt x|
  mute {x} : IntK x → x ∉ Set.Icc 0 n → wt x = 0
  moment (k : ℕ) : (∫ᶻ x, wt x * x ^ k ∂gridZ) = 0

namespace Stencil

private def raw (n k : ℕ) : ℝ := (-1)^n * ((-1)^(n-k) * n.choose k)

private def row (n : ℕ) (k : ℤ) : ℝ := if 0 ≤ k then raw n k.toNat else 0

private def fee (n : ℕ) : ℝ := n+1 + ∑ k ∈ Finset.range (n+1), |raw n k|

section
omit [Zoom]

private lemma raw_moment (n j : ℕ) (h : j < n) :
    ∑ k ∈ Finset.range (n+1), row n k * (k:ℝ)^j = 0 := by
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) h) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  have k := congrArg ((-1:ℝ)^n * ·) e
  simpa [Finset.mul_sum, zsmul_eq_mul, row, raw, mul_assoc] using k

private lemma row_zero (n : ℕ) : row n 0 = 1 := by
  simp [row, raw, ← mul_pow]

private lemma row_edge (n : ℕ) (k : ℤ) (hk : 0 ≤ k) (hn : k ≤ n) : 1 ≤ |row n k| := by
  simp [row, hk, raw, abs_mul, abs_pow]
  exact_mod_cast Nat.choose_pos (show k.toNat ≤ n by omega)

private lemma row_mute (n : ℕ) (k : ℤ) (hk : ¬(0 ≤ k ∧ k ≤ n)) : row n k = 0 := by
  unfold row raw
  split
  · simp [Nat.choose_eq_zero_of_lt (show n < k.toNat by omega)]
  · rfl

private lemma fee_n (n : ℕ) : n+1 ≤ fee n := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma fee_one (n : ℕ) : 1 ≤ fee n :=
  le_trans (le_add_of_nonneg_left (by positivity)) (fee_n n)

private lemma row_le (n : ℕ) (k : ℤ) : |row n k| ≤ fee n := by
  by_cases h : 0 ≤ k ∧ k ≤ n
  · rw [row, ite_eq_left h.1]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact Finset.single_le_sum (f := fun i => |raw n i|)
      (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  · rw [row_mute n k h, abs_zero]; exact zero_le_one.trans (fee_one n)

end

variable {h : K}

private lemma select (hh : 0 < h) (hx : 1 ≺ₖ h) {a : Hy ℝ} (ha : Reads h a) :
    ∃ N : Hy ℕ, ∀ k : ℕ, Ev (k ≤ N ∧ fee N ^ k ≤ a) :=
  sat (fun k N => k ≤ N ∧ fee N ^ k ≤ a) fun n => by
    have b := ((KBound.real (fee n ^ n)).trans_strict hx).lt
    rw [abs_of_pos hh] at b
    filter_upwards [(Reads.real _).ev_lt ha ((le_abs_self _).trans_lt b)] with _ ha
    exact ⟨n, fun k hk => ⟨hk, (pow_le_pow_right₀ (fee_one n) hk).trans ha.le⟩⟩

private lemma shadow {a b : Hy ℝ} {x : K}
    (hx : Reads x a) (hb : Ev (|b| ≤ a)) : ∃ y : K, Reads y b :=
  (hx.moderate.of_bound (.of_abs_le (hb.mono fun h => h.trans (le_abs_self _)))).exists_value

private lemma weights (N : Hy ℕ) {m : K} (hm : Reads m (fee N)) :
    ∃ wt : K → K, ∀ {x : K} {k : Hy ℤ}, Reads x (↑k) → Reads (wt x) (row N k) := by
  classical
  have ht (x : K) : ∃ y : K, ∀ k : Hy ℤ, Reads x (↑k) → Reads y (row N k) := by
    by_cases hx : IntK x
    · obtain ⟨k,hk⟩ := hx
      obtain ⟨y,hy⟩ := shadow hm (b := row N k) (.of_forall (row_le _ _))
      exact ⟨y, fun i hi => hy.congr (((hk.eq_int_iff hi).mp rfl).mono fun e => congrArg _ e)⟩
    · exact ⟨0, fun i hi => (hx ⟨i,hi⟩).elim⟩
  choose wt h using ht
  exact ⟨wt, fun hk => h _ _ hk⟩

variable [ig : IntegrationTheory]

lemma exists_stencil (hh : 0 < h) (hx : 1 ≺ₖ h) (hc : Price 0 h) : Nonempty (Stencil h) := by
  obtain ⟨a,ha⟩ := exists_reads h
  obtain ⟨N,hN⟩ := select hh hx ha
  obtain ⟨m,hm⟩ := shadow ha (b := fee N) (by
    filter_upwards [hN 1] with _ h
    rw [abs_of_nonneg (zero_le_one.trans (fee_one _))]
    exact (pow_one _).symm.le.trans h.2)
  obtain ⟨n,hn⟩ := shadow hm (b := ↑N) (.of_forall (by
    intro
    rw [abs_of_nonneg (by positivity)]
    exact (le_add_of_nonneg_right zero_le_one).trans (fee_n _)))
  obtain ⟨wt,hw⟩ := weights N hm
  have lift : LiftsOn wt gridZ.set := by
    refine ⟨fun x => row N ⌊x+1/2⌋, ?_⟩
    intro x hx v hv
    exact hw (J.Zed.reads.mp (J.Zed.reads_round (x := ⟨x,cartInt_k.mp hx⟩) hv))
  have hz : Reads (0 : K) (↑(0:ℤ)) := Reads.zero.congr (.of_forall (by simp))
  have hi : Reads n (↑(N:ℤ)) := hn.congr (.of_forall (by simp))
  have mute {x : K} (ix : IntK x) (h : x ∉ Set.Icc 0 n) : wt x = 0 := by
    obtain ⟨k,hk⟩ := ix
    rw [Set.mem_Icc, hz.le_int_iff hk, hk.le_int_iff hi, ← ev_and, ← ev_not] at h
    exact (hw hk).eq Reads.zero (h.mono fun g => row_mute _ _ g)
  have safe (k : ℕ) : m^k ≤ h := (hm.pow k).le ha ((hN k).mono And.right)
  refine ⟨n,m,⟨_,hi⟩,?_,(hn.add .one).le hm (.of_forall (fee_n _)),
    safe,?_,wt,lift,(hw hz).eq .one (.of_forall (row_zero _)),?_,?_,mute,?_⟩
  · intro x
    obtain ⟨k,hk⟩ := exists_nat_gt x
    apply (Reads.real x).le hn
    exact (hN k).mono fun g => hk.le.trans (Nat.cast_le.mpr g.1)
  · have mn : 0 ≤ m := hm.nonneg (.of_forall (zero_le_one.trans (fee_one _)))
    exact hc.of_abs_le (by simpa [abs_of_nonneg mn, abs_of_pos hh] using safe 1)
  · rintro x ⟨k,hk⟩
    exact (hw hk).abs.le hm (.of_forall (row_le _ _))
  · rintro x ⟨k,hk⟩ ⟨h₁,h₂⟩
    apply Reads.one.le (hw hk).abs
    exact (((hz.le_int_iff hk).mp h₁).and ((hk.le_int_iff hi).mp h₂)).mono
      fun g => row_edge _ _ g.1 g.2
  · intro j
    rw [gridZ_eq_gridBoxZ (a := 0) (b := n) (lift.mul (LiftsOn.id.pow j))]
    · apply Reads.eq (IntegrationTheory.reads_gridBoxZ_nat (g := fun i => row N i * (i:ℝ)^j)
        hn (fun i _ _ hr =>
          (hw (k := ↑i) (hr.congr (.of_forall (by simp)))).mul (hr.pow j))) Reads.zero
      exact (hN (j+1)).mono fun g => raw_moment _ _ g.1
    · intro x ix ne
      have h : x ∈ Set.Icc 0 n := by
        by_contra e
        exact ne (by simp [mute (cartInt_k.mp ix) e])
      exact mem_gridBoxZ_set.mpr ⟨ix,fun _ => h.1,fun _ => h.2⟩

section

omit ig

variable (s : Stencil h)

lemma n_nonneg : 0 ≤ s.n := by simpa using s.big 0

lemma nm : s.n ≤ s.m := (le_add_of_nonneg_right zero_le_one).trans s.cap

lemma two : 2 ≤ s.m := by simpa [map_ofNat] using (s.big 2).trans s.nm

lemma pos : 0 < s.m := lt_of_lt_of_le (by norm_num) s.two

abbrev set := {x : K | IntK x ∧ x ∈ Set.Icc 0 s.n}

lemma zero_mem : (0 : K) ∈ s.set := ⟨.zero, le_rfl, s.n_nonneg⟩

lemma point {x} (hx : x ∈ s.set) : Price 0 x :=
  s.cheap.of_abs_le (by rw [abs_of_nonneg hx.2.1, abs_of_pos s.pos]; exact hx.2.2.trans s.nm)

lemma wt_price {x} (hx : IntK x) : Price 0 (s.wt x) :=
  s.cheap.of_abs_le (by rw [abs_of_pos s.pos]; exact s.price hx)

lemma wt_low {x} (hx : x ∈ s.set) : Low 0 (s.wt x) :=
  ExactPrice.one.low.of_abs_le (by rw [abs_one]; exact s.edge hx.1 hx.2)

lemma support {x} (hx : IntK x) (ne : s.wt x ≠ 0) : x ∈ s.set :=
  ⟨hx, by_contra fun e => ne (s.mute hx e)⟩

lemma dense : ∃ pts : ℝ → K, (∀ x, pts x ∈ s.set) ∧
    Pairwise (fun x y => Low 0 (pts x - pts y)) := by
  let r := fun x => (1+Real.exp x)⁻¹
  let p := fun x => K.real (r x) * s.n
  refine ⟨fun x => (p x).floor, fun x => ⟨.floor _,
    IntK.zero.le_floor_iff.mpr ?_, (K.floor_le _).trans ?_⟩, ?_⟩
  · refine mul_nonneg ?_ s.n_nonneg
    rw [← map_zero K.real]
    exact K.real_strictMono.monotone (by dsimp [r]; positivity)
  · refine mul_le_of_le_one_left s.n_nonneg ?_
    rw [← map_one K.real]
    exact K.real_strictMono.monotone (inv_le_one_of_one_le₀ (by simp [Real.exp_nonneg]))
  · intro x y h
    apply ExactPrice.one.low.of_abs_le
    rw [abs_one]
    wlog h' : x < y generalizing x y
    · rw [abs_sub_comm]
      exact this h.symm (lt_of_le_of_ne (not_lt.mp h') h.symm)
    have hr : 0 < r x - r y := sub_pos.mpr (by dsimp [r]; gcongr)
    have hp : 2 ≤ p x - p y := by
      rw [show p x - p y = K.real (r x - r y) * s.n by rw [map_sub, sub_mul]]
      refine (div_le_iff₀' ?_).mp ?_
      · simpa using K.real_strictMono hr
      · simpa [map_ofNat] using s.big (2/(r x - r y))
    exact (le_trans (by linarith only [hp, K.lt_floor_add_one (p x), K.floor_le (p y)])
      (le_abs_self _))

section Rail

variable {d : K} (hd : d = 1 ∨ d = -1)

def rail : Rail where
  set := {x | d*x ∈ s.set}
  wage := 0
  bound {x} hx := by
    rw [neg_zero]
    have h := s.point hx
    rcases hd with rfl | rfl
    · simpa using h
    · simpa using h.neg
  dense := by
    rw [neg_zero]
    obtain ⟨p,hp,hl⟩ := s.dense
    refine ⟨fun x => d*p x, fun x => ?_, fun {x y} h => ?_⟩
    · rcases hd with rfl | rfl <;> simpa using hp x
    · rcases hd with rfl | rfl
      · simpa using hl h
      · simpa [sub_eq_add_neg, add_comm] using hl (Ne.symm h)

end Rail
end

section Moment

variable (s : Stencil h)
variable {d : K} (hd : d = 1 ∨ d = -1)

include hd in
lemma signed (j : ℕ) : (∫ᶻ x, s.wt (d*x) * x^j ∂gridZ) = 0 := by
  rcases hd with rfl | rfl
  · simpa using s.moment j
  · have hg : IntegrableZ (fun x => s.wt x * (-x)^j) gridZ :=
      (s.lift.mul (LiftsOn.id.neg.pow _)).integrable_gridZ
        ⟨0,fun _ hx h => s.point (s.support (cartInt_k.mp hx) (left_ne_zero_of_mul h))⟩
    have e := gridZ_neg hg
    simp only [neg_neg] at e
    simp only [neg_one_mul, e]
    have h := integralZ_mul_const gridZ (fun x => s.wt x * x^j) ((-1)^j)
    rw [s.moment, zero_mul] at h
    simpa only [mul_assoc, ← mul_pow, mul_neg_one] using h

/-- Relative coefficients for the cancellation certificate. -/
lemma refund {x} (hx : x ∈ (s.rail hd).set) :
    ∃ a : K → KC,
      LiftsOn a {y | IntK y} ∧ Price 0 a ∧
      (∀ j : ℕ, (∫ᶻ y, a y * (y : KC)^j ∂gridZ) = 0) ∧
      (∀ y, a y ≠ 0 ↔ y ∈ (s.rail hd).set) ∧
      (∀ y, IntK y → a y = (↑(s.wt (d*y) / s.wt (d*x)) : KC)) := by
  classical
  let z := s.wt (d*x)
  have hz : Low 0 z := s.wt_low hx
  have hi {y} : IntK (d*y) ↔ IntK y := by
    rcases hd with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul]
      exact ⟨fun h => by simpa using h.neg, fun h => h.neg⟩
  let a := fun y => if IntK y then (↑(s.wt (d*y) / z) : KC) else 0
  refine ⟨a, ?_, ?_, ?_, ?_, fun y hy => ite_eq_left hy⟩
  · have h : LiftsOn (fun y => s.wt (d*y)) {y | IntK y} :=
      s.lift.comp ((LiftsOn.const d).mul .id) (fun _ hy => cartInt_k.mpr (hi.mpr hy))
    exact ((h.div (.const z) (fun _ _ => hz.ne_zero)).ofK).congr (fun _ hy => (ite_eq_left hy).symm)
  · intro y
    unfold a
    split
    · exact price_ofK_iff.mpr (by simpa using (s.wt_price (hi.mpr ‹_›)).div hz)
    · exact .zero
  · intro j
    have h := integralZ_smul_const gridZ (fun y => s.wt (d*y) * y^j) (↑(z⁻¹) : KC)
    rw [s.signed hd, zero_smul] at h
    refine (integralZ_congr ?_).trans h
    intro y hy
    simp only [a, ite_eq_left (cartInt_k.mp hy), div_eq_mul_inv, KC.smul_def, KC.ofK_mul, KC.ofK_pow]
    exact mul_right_comm ..
  · intro y
    constructor
    · unfold a
      split
      · intro h
        exact s.support (hi.mpr ‹_›) fun e => h (by simp [e])
      · simp
    · intro hy
      have hy : d*y ∈ s.set := hy
      simpa [a, hi.mp hy.1, hz.ne_zero] using (s.wt_low hy).ne_zero

end Moment

section Response

variable (s : Stencil h) {I : Type} [Fintype I]

/-- Stencil tensor product. -/
def tensor (t : I → K) := ∏ i, s.wt (t i)

/-- Integration in the tag box. -/
abbrev tray (I : Type) [Fintype I] := gridBoxZ 0 (fun _ : I => s.n)

/-- The incidence charge. -/
def charge (a t : I → K) := 1 + ∑ i, t i * a i

def probed (a : I → K) (k : ℕ) (t) := s.tensor t / charge a t ^ (k+2)

/-- Coefficient moment in the optical response. -/
def pulse (a : I → K) (k : ℕ) := integralZ (s.tray I) (s.probed a k)

omit ig

lemma small : s.m ≤ h := by simpa using s.safe 1
include s in
lemma heavy : 0 < h := s.pos.trans_le s.small

lemma tray_set {t : I → K} :
    t ∈ (s.tray I).set ↔ ∀ i, t i ∈ s.set := by
  rw [mem_gridBoxZ_set_pi]
  refine forall_congr' fun i => ?_
  rw [mem_gridBoxZ_set, cartInt_k]
  exact ⟨fun g => ⟨g.1, g.2.1 (), g.2.2 ()⟩, fun g => ⟨g.1, fun _ => g.2.1, fun _ => g.2.2⟩⟩

lemma tray_zero : 0 ∈ (s.tray I).set := s.tray_set.mpr fun _ => s.zero_mem

lemma tensor_bound {t} (ht : t ∈ (s.tray I).set) :
    |s.tensor t| ≤ s.m ^ Fintype.card I := by
  rw [tensor, Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => s.price (s.tray_set.mp ht i).1

lemma tensor_lift : LiftsOn s.tensor (s.tray I).set := by
  classical
  unfold tensor
  generalize Finset.univ (α := I) = S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    refine LiftsOn.mul ?_ ih
    exact s.lift.comp (LiftsOn.id.apply i) (fun _ ht => cartInt_k.mpr (s.tray_set.mp ht i).1)

variable {a : I → K} (ha : ∀ i, h ≤ a i)
include ha

lemma charge_ge {t} (ht : t ∈ (s.tray I).set) : 1 ≤ charge a t :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (s.tray_set.mp ht i).2.1 (s.heavy.le.trans (ha i)))

lemma charge_far {t} (ht : t ∈ (s.tray I).set) (ne : t ≠ 0) : h ≤ charge a t := by
  obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
    by_contra! hh
    exact ne (funext hh)
  have u := s.tray_set.mp ht
  have hone : 1 ≤ t i := by
    simpa using IntK.zero.add_one_le (u i).1 (lt_of_le_of_ne (u i).2.1 (Ne.symm hi))
  calc
    _ ≤ t i * a i := (ha i).trans (le_mul_of_one_le_left (s.heavy.le.trans (ha i)) hone)
    _ ≤ ∑ j, t j * a j := Finset.single_le_sum
      (f := fun j => t j * a j)
      (fun j _ => mul_nonneg (u j).2.1 (s.heavy.le.trans (ha j))) (Finset.mem_univ i)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

lemma probe_lift (k : ℕ) : LiftsOn (s.probed a k) (s.tray I).set := by
  apply s.tensor_lift.div _ (fun _ ht =>
    pow_ne_zero _ (zero_lt_one.trans_le (s.charge_ge ha ht)).ne')
  apply LiftsOn.pow
  exact (LiftsOn.const _).add (.sum fun i _ => (LiftsOn.id.apply i).mul (.const _))

lemma probe_floor (k : ℕ) {t} (ht : t ∈ (s.tray I).set) :
    0 ≤ s.probed a k t + s.m ^ Fintype.card I / h := by
  by_cases e : t = 0
  · refine add_nonneg ?_ (div_nonneg (pow_nonneg s.pos.le _) s.heavy.le)
    simp [probed, e, tensor, charge, s.start]
  rw [add_comm]
  refine neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans ?_)
  rw [probed, abs_div]
  apply div_le_div₀ (pow_nonneg s.pos.le _) (s.tensor_bound ht) s.heavy
  exact (s.charge_far ha ht e).trans
    ((le_self_pow₀ (s.charge_ge ha ht) (by omega)).trans (le_abs_self _))

include ig

omit ha in
lemma mass_bound [Fintype (Cart.Index (I → K))] :
    (s.tray I).mass ≤ s.m ^ Fintype.card (Cart.Index (I → K)) := by
  rw [gridBoxZ_mass, ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => le_max_left ..)
  intro i _
  refine max_le s.pos.le (le_trans ?_ s.cap)
  change s.n.floor + (-0:K).floor + 1 ≤ _
  gcongr
  exact (add_le_add (K.floor_le _) (K.floor_le _)).trans (by simp)

lemma pulse_bound (k : ℕ) : (1:K)/2 ≤ s.pulse a k := by
  let c := s.m ^ Fintype.card I / h
  have cp : 0 ≤ c := div_nonneg (pow_nonneg s.pos.le _) s.heavy.le
  have ip : 1 ≤ s.pulse a k + (s.tray I).mass * c := by
    have hp := le_gridBoxZ ((s.probe_lift ha k).add (LiftsOn.const c))
      (fun _ ht => s.probe_floor ha k ht) s.tray_zero
    rw [integralZ_add, integralZ_const] at hp
    refine (le_add_of_nonneg_right cp).trans ((add_le_add ?_ le_rfl).trans hp)
    simp [probed, tensor, s.start, charge]
  let := Fintype.ofFinite (Cart.Index (I → K))
  have small : (s.tray I).mass * c ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right s.mass_bound cp).trans ?_
    rw [le_div_iff₀' (by norm_num)]
    refine (mul_le_mul_of_nonneg_right s.two (mul_nonneg (pow_nonneg s.pos.le _) cp)).trans ?_
    unfold c
    rw [← mul_div_assoc, ← mul_div_assoc, ← pow_add, ← pow_succ', div_le_one s.heavy]
    exact s.safe _
  linarith only [small,ip]

lemma pulse_low (k : ℕ) : Low 0 (s.pulse a k) :=
  (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low.of_abs_le (by
    rw [map_div₀, map_ofNat, map_one, abs_of_nonneg (by norm_num : (0:K) ≤ 1/2)]
    exact (s.pulse_bound ha k).trans (le_abs_self _))

end Response
end Stencil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
