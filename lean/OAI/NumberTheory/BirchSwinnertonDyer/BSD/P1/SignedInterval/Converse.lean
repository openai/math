module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Bands.Calendar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Difference

/-!
# Converse bound on signed intervals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval

open Common Real MeasureTheory Filter
open Set hiding center
open Bands

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (p : Pulse Gal(K/ℚ))

namespace Pulse

def L := p.coeff * p.w
def M := p.coeff * (exp (-p.t) - exp (-(p.t+p.w)))

lemma mass_plus : mass p.test (1/2) = p.L / dg K := by
  rw [test, mass_smul, Cheb.mass_box (le_add_of_nonneg_right p.pos.le),
    IsGalois.card_aut_eq_finrank, L, dg]
  norm_num; ring

lemma mass_minus : mass p.test (-1/2) = p.M / dg K := by
  rw [test, mass_smul, Cheb.mass_box (le_add_of_nonneg_right p.pos.le),
    IsGalois.card_aut_eq_finrank, M, dg]
  simp only [show (-1/2:ℝ) + (-1/2) = -1 by norm_num, neg_one_mul]
  rw [intervalIntegral.integral_comp_neg, integral_exp]
  ring

omit [IsGalois ℚ K] in
lemma diagonal : p.L * p.M / dg K ≤ p.fee := by
  have he : exp (p.t/2)^2 * exp (-p.t) = 1 := by
    rw [sq, ← exp_add, ← exp_add]
    ring_nf
    exact exp_zero
  have hm : p.L * p.M = p.b^2 * p.w * (1 - exp (-p.w)) := by
    rw [L, M, coeff, neg_add, exp_add]
    linear_combination p.b^2 * p.w * (1 - exp (-p.w)) * he
  have hw := p.pos
  rw [hm, mul_div_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    ((div_le_one dg_pos).mpr ((sub_le_self _ (exp_pos _).le).trans one_le_dg))).trans p.base_le_fee

end Pulse

def P (q : Pulse Gal(K/ℚ)) := p.L * q.M + q.L * p.M

variable [Places K]

def C (q : Pulse Gal(K/ℚ)) := dg K * pSum K (cut K) p.test q.test

variable {ι : Type*}

private def gross (s : Finset ι) (p : ι → Pulse Gal(K/ℚ)) :=
  (∑ i ∈ s, (p i).L) * ((∑ i ∈ s, (p i).M) / dg K) -
    ∑ i ∈ s, (p i).L * (p i).M / dg K

private lemma bound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [Places K] :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type*} (s : Finset ι) (p : ι → Pulse Gal(K/ℚ)),
      Separate s p →
      dg K * pSum K (cut K) (total s p) (total s p) ≤ gross s p + A * bill s p := by
  obtain ⟨A,hA,h⟩ := yTerm_bound K
  let B := ∑' j : ↥((cut K)ᶜ), primeWeight j
  have hB : 0 ≤ B := tsum_nonneg (fun _ ↦ (primeWeight_pos _).le)
  have hd : 0 < dg K := dg_pos
  refine ⟨dg K * (A+B) + 1, by positivity, fun s p hs ↦ ?_⟩
  let f := total s p
  have hf : BVTest f := regular ..
  have hw : 0 ≤ weil K f := by
    rw [← spectralEnergy_eq_weil]
    exact spectralEnergy_nonneg ..
  rw [hf.weil_eq, pTerm, ← hf.pSum_add_compl hf (cut K)] at hw
  have hr : -pSum K (cut K)ᶜ f f ≤ B * bill s p := by
    apply ((neg_le_abs _).trans (hf.abs_pSum_le hf (tail K))).trans
    simpa [B,f] using mul_le_mul_of_nonneg_left hs.size hB
  calc
    _ ≤ dg K * (mass f (1/2) * mass f (-1/2) + (A+B) * bill s p) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      linarith only [hw, hr, h f _ hs.permit]
    _ ≤ _ := by
      simp only [f, total, BVTest.mass_sum (s := s) (fun i _ ↦ (p i).bv),
        Pulse.mass_plus, Pulse.mass_minus, ← Finset.sum_div]
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne', gross]
      have : (∑ i ∈ s, (p i).L * (p i).M / dg K) ≤ bill s p :=
        Finset.sum_le_sum fun _ _ ↦ Pulse.diagonal _
      linarith only [this]

private lemma split_sum [LinearOrder ι] (s : Finset ι) (F : ι → ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, F j i) =
      (∑ i ∈ s, F i i) + ∑ i ∈ s, ∑ j ∈ s with j < i, (F j i + F i j) := by
  simp only [Finset.sum_add_distrib, Finset.sum_filter]
  rw [Finset.sum_comm (f := fun i j ↦ if j < i then F i j else 0)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show F i i = ∑ j ∈ s, if j = i then F j i else 0 by simp [hi],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with h|h|h
  · simp [h.ne, h, h.not_gt]
  · simp [h]
  · simp [h.ne', h, h.not_gt]

private lemma no_overlap (q : Pulse Gal(K/ℚ)) (h : q.t ≤ p.t) : C p q = 0 := by
  rw [C, pSum_zero, mul_zero]
  intro j _ g g' x hn
  apply q.miss
  intro hm
  linarith [(p.loc hn).2.1, hm.2.2, q.short, log_two_le_primeTime j]

section Sorted

variable [LinearOrder ι] (s : Finset ι) (p : ι → Pulse Gal(K/ℚ))

omit [IsGalois ℚ K] [Places K] in
private lemma poles :
    gross s p = ∑ i ∈ s, ∑ j ∈ s with j < i, P (p j) (p i) / dg K := by
  rw [gross, ← mul_div_assoc, Finset.mul_sum]
  simp only [Finset.sum_mul, Finset.sum_div]
  rw [split_sum, add_sub_cancel_left]
  simp only [P, add_div]

private lemma overlaps (sort : MonotoneOn (fun i ↦ (p i).t) s) :
    dg K * pSum K (cut K) (total s p) (total s p) =
      ∑ i ∈ s, ∑ j ∈ s with j < i, C (p j) (p i) := by
  have hr (i) (_ : i ∈ s) := (p i).bv
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, C (p j) (p i) := by
      rw [total, BVTest.pSum_sum_right (.sum hr) hr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [BVTest.pSum_sum_left hr (hr i hi), Finset.mul_sum]
      rfl
    _ = _ := by
      rw [split_sum, Finset.sum_eq_zero (fun i _ ↦ no_overlap (p i) (p i) le_rfl), zero_add]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
      rw [no_overlap (p i) (p j) (sort hj hi h.le), add_zero]

end Sorted

universe u

variable (K)

theorem converse :
    ∃ A : ℝ, 0 < A ∧ ∀ {ι : Type u} [LinearOrder ι]
      (s : Finset ι) (p : ι → Pulse Gal(K/ℚ)),
      Separate s p → MonotoneOn (fun i ↦ (p i).t) s →
      -A * bill s p ≤ ∑ i ∈ s, ∑ j ∈ s with j < i,
        (P (p j) (p i) / dg K - C (p j) (p i)) := by
  obtain ⟨A,hA,h⟩ := bound.{u} K
  refine ⟨A,hA,fun s p hs sort ↦ ?_⟩
  simp only [Finset.sum_sub_distrib, ← poles, ← overlaps s p sort]
  linarith [h s p hs]


section

variable {K' : Type} [Field K'] [NumberField K'] (u : Slot K')

private def fromSlot : Pulse Gal(K'/ℚ) where
  t := log u.band.a
  w := log u.band.b - log u.band.a
  pos := sub_pos.mpr (log_lt_log u.band.pos u.band.lt)
  short := by
    rw [sub_le_iff_le_add, ← log_mul (by norm_num) u.band.pos.ne']
    exact log_le_log u.band.pos_b u.width
  tag := u.color
  b := u.m * exp (-log u.band.a / 2)

private lemma mem {x : ℝ} :
    x ∈ (fromSlot u).interval ↔ exp x ∈ u.band.range := by
  show x ∈ Ioo _ (log u.band.a + (_ - _)) ↔ _
  rw [add_sub_cancel]
  exact and_congr (log_lt_iff_lt_exp u.band.pos) (lt_log_iff_exp_lt u.band.pos_b)

private lemma test_slot : (fromSlot u).test = u.test := by
  funext g x
  rw [Slot.test, Slot.part]
  split
  next h =>
    rw [Pulse.value _ ⟨h.1, (mem u).mpr h.2⟩]
    simp only [fromSlot, mul_assoc, ← exp_add]
    ring_nf
  next h =>
    rw [Pulse.miss _ (fun k ↦ h ⟨k.1, (mem u).mp k.2⟩), Nat.cast_zero, zero_mul]

private lemma fee_slot (w : Window) (g : Gal(K'/ℚ)) :
    (fromSlot (w.slot g)).fee ≤ 2 * w.amp^2 := by
  apply Pulse.fee_le_sq _ |>.trans
  change ((w.m : ℝ) * exp (-log w.band.a/2))^2 ≤ _
  rw [w.m_eq, mul_assoc, mul_pow, ← exp_add, ← exp_nat_mul, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [show (2:ℕ) * (w.t/2 + -log w.band.a/2) = w.t - log w.band.a by push_cast; ring,
    exp_sub, exp_log w.band.pos, div_le_iff₀ w.band.pos]
  linarith [w.a]

variable [IsGalois ℚ K']

private lemma gross_slot (L : Plan K') (s : Finset ℝ) :
    gross s (fun t ↦ fromSlot (L t)) = ∑ t ∈ s, (L t).pole (L.rate s) := by
  have h (t : ℝ) : (fromSlot (L t)).L = (L t).ell := by
    apply (div_left_inj' (dg_pos (K := K')).ne').mp
    rw [← Pulse.mass_plus, test_slot, Slot.mass_plus]
  have k (t : ℝ) : (fromSlot (L t)).M = (L t).μ := by
    apply (div_left_inj' (dg_pos (K := K')).ne').mp
    rw [← Pulse.mass_minus, test_slot, Slot.mass_minus]
  simp only [gross, h, k]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Slot.pole, Plan.rate]
  ring

end

/-- Improvement to the error in Calendar.bound now that spectral positivity is known. -/
theorem improved :
    ∃ D : ℝ, 0 < D ∧ ∀ (c : Calendar K) (s : Finset ℝ) (m : ℝ → ℕ),
      (∀ t ∈ s, Allowed c.T t (m t)) → Calendar.Separate s →
      ∀ (g : ℝ → Gal(K/ℚ)),
      let L := c.plan m g
      let S := insert 0 s
      dg K * pSum K (cut K) (L.test S) (L.test S) ≤
        (∑ t ∈ S, (L t).pole (L.rate S)) +
          D * (1 + ∑ t ∈ s, amplitude t (m t)^2) := by
  obtain ⟨A,hA,h⟩ := bound.{0} K
  refine ⟨A*2, by positivity, ?_⟩
  intro c s m later sep g L S
  have sp := (c.plan_ready later sep g).spaced
  specialize h S (fun t ↦ fromSlot (L t)) (by
    intro i hi j hj ne _
    exact disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp (sp hi hj ne)
      ((mem (L i)).mp hx) ((mem (L j)).mp hy))
  rw [gross_slot] at h
  simp only [total, test_slot] at h
  apply h.trans
  rw [mul_assoc A]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hA.le)
  unfold L S
  rw [bill, Finset.sum_insert (c.notin later), mul_add, Finset.mul_sum]
  apply add_le_add
  · rw [c.plan_zero]
    apply (fee_slot ..).trans
    rw [Window.anchor_amp, one_pow]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  rw [c.plan_later g (later t ht), ← c.amp (later t ht)]
  exact fee_slot ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedInterval
