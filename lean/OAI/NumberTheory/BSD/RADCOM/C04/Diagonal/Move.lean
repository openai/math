module

public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Kite
public import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ThreeMath
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Principal

/-!
# Motion and contacts in the diagonal proof

This specializes the general height results to our moving/fixed labels.
In particular we can select triples for a step in the three-point estimate
and small clouds of equally spaced movers for the interpolation argument.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Diagonal

open Filter Topology

variable {E : Curve} {Ps : GoodSet}

/-- Bill for contact of two labels, on an arbitrary cofinite set
of primes. -/
def fee (Ps : GoodSet) (P Q : E.Point KB) : Bill :=
  E.contactBill (P-Q) (some '' Ps)

theorem fee_nonneg (P Q : E.Point KB) : 0 ≤ fee Ps P Q :=
  E.contactBill_nonneg ..

theorem fee_none (P Q : E.Point KB) (v : Abs none) :
    fee Ps P Q v = 0 := by
  classical
  simp [fee, Curve.contactBill_apply]

open Classical in
theorem fee_prime (P Q : E.Point KB) {p : Nat.Primes} (v : Abs (some p)) :
    fee Ps P Q v = if p ∈ Ps then E.contact v (P-Q) else 0 := by
  simp [fee, Curve.contactBill_apply]

theorem eventually_rational (P : E.Point KB) :
    ∀ᶠ F in atTop, P ∈ E.rational F :=
  eventually_atTop.mpr ⟨E.pointField P, fun _ => E.pointField_le.mp⟩

private theorem fee_cofinite (Ps : GoodSet) : (some '' (Ps : Set Nat.Primes)) ∈ cofinite := by
  apply RP.cofinite_iff.mpr
  exact Ps.eventually_mem.mono fun _ => Set.mem_image_of_mem _

namespace Move
variable (m : Move E)

theorem mem (n : ℕ) : m.point n ∈ E.labels :=
  E.labels.add_mem m.label (E.labels.zsmul_mem E.seed_labels _)

theorem packetField :
    ∃ k, ∀ n, m.point n ∈ E.rational (E.packetField k) := by
  obtain ⟨k,h,k'⟩ := ((E.eventually_label m.label).and
    (E.eventually_label E.seed_labels)).exists
  exact ⟨k, fun _ => (E.rational _).add_mem h (E.shift_rational k' _ _)⟩

theorem point_sub (P : E.Point KB) (n : ℕ) :
    m.point n - P = (m.origin - P) + E.shift E.seed m.q n := by
  rw [point, add_sub_right_comm]

theorem point_ne (P : E.Point KB) : ∀ᶠ n in highFilter, m.point n ≠ P := by
  filter_upwards [E.high_ne E.seed_pos (m.origin - P) m.ne] with n h
  rwa [← sub_ne_zero, m.point_sub P]

theorem sep {m m' : Move E} (hne : m.q ≠ m'.q) :
    ∀ᶠ n in highFilter, m.point n ≠ m'.point n := by
  filter_upwards [E.high_shift_sub E.seed m.q m'.q,
    E.high_ne E.seed_pos (m.origin - m'.origin) (sub_ne_zero.mpr hne)] with n h ne
  rwa [← sub_ne_zero, point, point, add_sub_add_comm, h]

private theorem coeff_pos : 0 < (m.q:ℝ)^2 * E.height E.seed := by
  have := m.ne
  have := E.seed_pos
  positivity

theorem high : Tendsto m.height highFilter atTop := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) highFilter atTop :=
    tendsto_natCast_atTop_atTop.mono_left highFilter.le_atTop
  exact ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hN).atTop_mul_const
    m.coeff_pos

private theorem renorm {f : ℕ → ℝ} {u : ℝ}
    (h : Tendsto (fun n => f n / (n:ℝ)^2) highFilter
      (𝓝 (u * ((m.q:ℝ)^2 * E.height E.seed)))) :
    Tendsto (fun n => f n / m.height n) highFilter (𝓝 u) := by
  have t := h.div_const ((m.q:ℝ)^2 * E.height E.seed)
  rw [mul_div_cancel_right₀ _ m.coeff_pos.ne'] at t
  exact t.congr (fun n => by unfold height; ring)

theorem height_limit :
    Tendsto (fun n => E.height (m.point n) / m.height n)
      highFilter (𝓝 1) := by
  apply m.renorm
  rw [one_mul]
  exact E.high_height ..

theorem fee_limit (Ps : GoodSet) (P : E.Point KB) :
    Tendsto (fun n => (fee Ps (m.point n) P).deg / m.height n)
      highFilter (𝓝 1) := by
  apply m.renorm
  simp_rw [one_mul, fee, point_sub]
  exact E.high_contact (fee_cofinite Ps) ..

variable (t : Step)

/-- Second mover for the three-point argument. We can use `m.origin`
itself for the third point since the second mover has a fixed offset
of a seed. -/
def mate : Move E where
  origin := m.origin + E.seed
  label := E.labels.add_mem m.label E.seed_labels
  q := -t.k * m.q
  ne := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast t.kpos.ne')) m.ne

theorem mate_ne : ∀ᶠ n in highFilter, m.point n ≠ (m.mate t).point n := by
  refine sep fun h => ?_
  change _ = -_ * _ at h
  have he : 1 = -t.k := mul_right_cancel₀ m.ne (by rw [one_mul]; exact h)
  have hpos : 0 < t.k := by exact_mod_cast t.kpos
  linarith

private theorem mate_coeff :
    (t.k:ℝ)^2 * ((m.q:ℝ)^2 * E.height E.seed) =
      ((m.mate t).q:ℝ)^2 * E.height E.seed := by
  simp [mate]; ring

theorem mate_height_limit :
    Tendsto (fun n => E.height ((m.mate t).point n) / m.height n)
      highFilter (𝓝 ((t.k:ℝ)^2)) := by
  apply m.renorm
  rw [m.mate_coeff]
  exact E.high_height ..

theorem mate_fee_limit (Ps : GoodSet) (P : E.Point KB) :
    Tendsto (fun n => (fee Ps ((m.mate t).point n) P).deg / m.height n)
      highFilter (𝓝 ((t.k:ℝ)^2)) := by
  apply m.renorm
  simp_rw [fee, point_sub]
  rw [m.mate_coeff]
  exact E.high_contact (fee_cofinite Ps) ..

theorem joint_fee_limit (Ps : GoodSet) :
    Tendsto (fun n => (fee Ps (m.point n) ((m.mate t).point n)).deg / m.height n)
      highFilter (𝓝 ((1 + (t.k:ℝ))^2)) := by
  apply m.renorm
  rw [← mul_assoc, ← mul_pow,
    show (1 + (t.k:ℝ)) * m.q = ((m.q - (m.mate t).q : ℚ) : ℝ) by simp [mate, add_mul]]
  refine (E.high_contact (fee_cofinite Ps) E.seed
    (m.origin - (m.mate t).origin) _).congr' ?_
  filter_upwards [E.high_shift_sub E.seed m.q (m.mate t).q] with n h
  rw [fee, point, point, add_sub_add_comm, h]

private theorem mate_relation :
    ∀ᶠ n in highFilter,
      t.k.num • (m.point n - m.origin)
      + (t.k.den:ℤ) • ((m.mate t).point n - m.origin) =
      (t.k.den:ℤ) • E.seed := by
  filter_upwards [E.high_shift_zsmul E.seed m.q (-t.k.num),
    E.high_shift_zsmul E.seed (m.mate t).q (t.k.den:ℤ)]
    with n h g
  rw [point_sub, point_sub, sub_self, zero_add,
    show (m.mate t).origin - m.origin = E.seed by simp [mate],
    smul_add, g,
    show ((t.k.den:ℤ):ℚ) * (m.mate t).q = ((-t.k.num:ℤ):ℚ) * m.q by
      rw [Int.cast_neg, ← Rat.mul_den_eq_num, mate, Int.cast_natCast]; ring,
    ← h, neg_smul]
  exact add_add_neg_cancel'_right ..

end Move

theorem shrink (Ps : GoodSet) {P : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∃ Q : GoodSet, Q ≤ Ps ∧ ∀ p ∈ Q, P p :=
  ⟨⟨{p | p ∈ Ps ∧ P p}, Ps.eventually_mem.and h⟩, fun _ hp => hp.1, fun _ hp => hp.2⟩

/-- Disjoint contacts with the third label. Also includes distinctness. -/
structure Triple (Ps : GoodSet) (P Q R : E.Point KB) : Prop where
  pmem : P ∈ E.labels
  qmem : Q ∈ E.labels
  rmem : R ∈ E.labels
  pq : P ≠ Q
  pr : P ≠ R
  qr : Q ≠ R
  apart {p} : p ∈ Ps → ∀ v : Abs (some p),
    E.contact v (P-R) = 0 ∨ E.contact v (Q-R) = 0

theorem Move.mate_triple (Ps : GoodSet) (m : Move E) (t : Step) :
    ∃ S : GoodSet, S ≤ Ps ∧ ∀ᶠ n in highFilter,
      Triple S (m.point n) ((m.mate t).point n) m.origin := by
  have ne : (t.k.den:ℤ) • E.seed ≠ 0 := by
    have h : 0 < E.height ((t.k.den:ℤ) • E.seed) := by
      rw [E.height_zsmul]
      have := t.k.den_pos
      have := E.seed_pos
      positivity
    exact fun e => by simp [e] at h
  obtain ⟨S, hs, hout⟩ := shrink Ps (E.closeGroup_cofinite ne)
  refine ⟨S, hs, ?_⟩
  filter_upwards [m.mate_ne t, m.point_ne m.origin, (m.mate t).point_ne m.origin,
    m.mate_relation t] with n hpq hpr hqr h
  refine ⟨m.mem n, (m.mate t).mem n, m.label, hpq, hpr, hqr, ?_⟩
  intro p hp v
  by_contra! he
  apply hout p hp v
  rw [← h]
  apply add_mem <;> apply zsmul_mem
  · exact (E.mem_closeGroup v).mpr (.inr ((E.contact_nonneg ..).lt_of_ne he.1.symm))
  · exact (E.mem_closeGroup v).mpr (.inr ((E.contact_nonneg ..).lt_of_ne he.2.symm))

/-- Distinct anchors stay distinct at all but finitely many primes. -/
theorem anchors (Ps : GoodSet) {ι : Type*} [Finite ι] {R : ι → E.Point KB}
    (hR : Function.Injective R) :
    ∃ S : GoodSet, S ≤ Ps ∧ ∀ p ∈ S, ∀ (v : Abs (some p)) (P : E.Point KB),
      ∀ i, 0 < E.contact v (P - R i) →
        ∀ j, j ≠ i → E.contact v (P - R j) = 0 := by
  have hc : ∀ᶠ p in cofinite, ∀ i j (v : Abs (some p)),
      E.contact v (R j - R i) = 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      RP.cofinite_iff.mp (E.contact_cofinite _)
  apply shrink
  filter_upwards [hc] with p hp v P i hi j hj
  have h := E.contact_sub v (show P - R i ≠ P - R j by
    simpa using (hR.ne hj.symm))
  rw [sub_sub_sub_cancel_left, hp, min_le_iff] at h
  exact (h.resolve_left hi.not_ge).antisymm (E.contact_nonneg ..)

/-- Equal-contact cloud of points. -/
structure Cloud {k : ℕ} (R : E.Point KB) (P : Fin k → E.Point KB)
    {p : Nat.Primes} (v : Abs (some p)) (l : ℝ) : Prop where
  one (i) : E.contact v (R - P i) = l
  others (i j) : i ≠ j → E.contact v (P i - P j) = l

/-- Cloud at places of rising total mass; we can use `fee` as our bill. -/
theorem cloud (Ps : GoodSet) (k : ℕ) {R : E.Point KB} (hR : R ∈ E.labels) :
    ∃ (m : Fin k → Move E) (S : GoodSet) (x : ℕ → E.Point KB), S ≤ Ps ∧
      Tendsto (fun n => (fee S (x n) 0).deg) highFilter atTop ∧
      ∀ n, ∀ p ∈ S, ∀ v : Abs (some p), ∀ l, 0 < l → E.contact v (x n) = l →
        Cloud R (fun i => (m i).point n) v l := by
  have ht : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop :=
    Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite
  obtain ⟨S, hs, hp⟩ := shrink Ps (ht.eventually (eventually_gt_atTop k))
  let m (i : Fin k) : Move E := ⟨R,hR,i.val.succ,by positivity⟩
  let u : Move E := ⟨0,E.labels.zero_mem,1,one_ne_zero⟩
  refine ⟨m, S, u.point, hs, ?_, ?_⟩
  · have hm := (u.fee_limit S 0).pos_mul_atTop zero_lt_one u.high
    refine hm.congr' ?_
    filter_upwards [u.high.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  · intro n p hp' v l hl he
    have eq (i : Fin k) : (m i).point n = R + i.val.succ • u.point n := by
      dsimp only [m, u, Move.point]
      rw [Curve.shift_one, zero_add, Curve.shift, ← Nat.cast_mul, Int.floor_natCast,
        natCast_zsmul, mul_smul]
    have hp0 := hp p hp'
    have charge (a : ℕ) (ha : 0 < a) (hak : a ≤ k) :
        E.contact v (a • u.point n) = l :=
      (E.contact_nsmul v (he.symm ▸ hl) (Nat.not_dvd_of_pos_of_lt ha
        (hak.trans_lt hp0))).trans he
    have pair {i j : Fin k} (h : j < i) :
        E.contact v ((m i).point n - (m j).point n) = l := by
      rw [eq, eq, add_sub_add_left_eq_sub, sub_eq_add_neg, ← sub_nsmul _ (by omega)]
      exact charge _ (by omega) (by omega)
    constructor
    · intro i
      rw [eq, E.contact_sub_swap, add_sub_cancel_left]
      exact charge _ (by omega) (by omega)
    · intro i j h
      rcases h.lt_or_gt with hij | hji
      · rw [E.contact_sub_swap]
        exact pair hij
      · exact pair hji

end OAI.NumberTheory.BSD.RADCOM.C04.Diagonal
