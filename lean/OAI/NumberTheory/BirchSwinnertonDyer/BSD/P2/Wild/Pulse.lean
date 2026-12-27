module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Wild

open Real Filter Finset
open scoped Topology

/-- Mesh and deletion fraction. -/
structure Pulse where
  δ : ℝ
  pos : 0 < δ
  lt : δ < 1/2
  θ : ℝ
  posθ : 0 < θ
  ltθ : θ < 1

namespace Pulse
variable (r : Pulse)

def span := (1-r.θ) * r.δ

lemma span_pos : 0 < r.span :=
  mul_pos (sub_pos.mpr r.ltθ) r.pos

lemma span_lt : r.span < r.δ :=
  mul_lt_of_lt_one_left r.pos (by linarith [r.posθ])

def count (A : ℝ) : ℕ := ⌊A / r.δ⌋₊

def time (k : ℕ) : ℝ := k * r.δ

lemma time_nonneg (k) : 0 ≤ r.time k := mul_nonneg (by positivity) r.pos.le
@[simp] lemma time_zero : r.time 0 = 0 := by simp [time]

lemma time_mono : Monotone r.time :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) r.pos.le

lemma time_succ (k) : r.time (k+1) = r.time k + r.δ := by
  simp [time,add_mul]

lemma time_gap {i j} (h : i < j) : r.time i + r.δ ≤ r.time j := by
  rw [← time_succ]; exact r.time_mono h

variable {A b : ℝ}

lemma time_le (hA : 1 < A) : r.time (r.count A) ≤ A :=
  (le_div_iff₀ r.pos).mp (Nat.floor_le (div_nonneg (by linarith) r.pos.le))

lemma time_gt (A) : A < r.time (r.count A) + r.δ := by
  simpa [count,time,add_mul] using (div_lt_iff₀ r.pos).mp (Nat.lt_floor_add_one (A/r.δ))

def rest (A : ℝ) (k : ℕ) : ℝ := 1+A-r.time k

lemma rest_lb (hA : 1 < A) {k} (h : k ≤ r.count A) : 1 ≤ r.rest A k := by
  unfold rest; linarith [r.time_mono h,r.time_le hA]

lemma rest_succ (A k) : r.rest A (k+1) = r.rest A k - r.δ := by
  unfold rest; rw [time_succ]; ring

def peak (b A : ℝ) : ℝ := b / log A

lemma peak_pos (hb : 0 < b) (hA : 1 < A) : 0 < peak b A := div_pos hb (log_pos hA)

lemma tendsto_peak (b) : Tendsto (peak b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_atTop

def height (b A : ℝ) (k : ℕ) : ℝ := peak b A / r.rest A k

lemma height_pos (hb : 0 < b) (hA : 1 < A) {k} (h : k ≤ r.count A) :
    0 < r.height b A k :=
  div_pos (peak_pos hb hA) (one_pos.trans_le (r.rest_lb hA h))

lemma height_mono (hb : 0 < b) (hA : 1 < A) {i j} (h : i ≤ j) (hj : j ≤ r.count A) :
    r.height b A i ≤ r.height b A j :=
  div_le_div_of_nonneg_left (peak_pos hb hA).le
    (one_pos.trans_le (r.rest_lb hA hj)) (sub_le_sub_left (r.time_mono h) _)

lemma height_peak (hb : 0 < b) (hA : 1 < A) {k} (h : k ≤ r.count A) :
    r.height b A k ≤ peak b A :=
  div_le_self (peak_pos hb hA).le (r.rest_lb hA h)

def beat (b A : ℝ) : ℝ := ∑ k ∈ range (r.count A), r.height b A k * r.δ

private lemma log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  rw [← log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

private lemma compare (hA : 1 < A) :
    let S := ∑ k ∈ range (r.count A), r.δ / r.rest A k
    log A - 1 ≤ S ∧ S ≤ log A + 1 := by
  have h0 : 0 < A := by linarith
  have hf := r.rest_lb hA le_rfl
  constructor
  · refine le_trans (b := ∑ k ∈ range (r.count A),
        (log (r.rest A k + r.δ) - log (r.rest A (k+1) + r.δ))) ?_ ?_
    · rw [sum_range_sub' (fun k => log (r.rest A k + r.δ))]
      refine sub_le_sub (log_le_log h0 ?_) ?_
      · unfold rest; rw [time_zero]; linarith [r.pos]
      · refine (log_le_sub_one_of_pos (by linarith [r.pos])).trans ?_
        unfold rest; linarith [r.time_gt A,r.lt]
    · refine sum_le_sum fun k hk => ?_
      rw [rest_succ,sub_add_cancel]
      have g := one_pos.trans_le (r.rest_lb hA (mem_range.mp hk).le)
      simpa using log_sub_le (add_pos g r.pos) g
  · refine le_trans (b := ∑ k ∈ range (r.count A),
        (log (r.rest A k) - log (r.rest A (k+1)))) ?_ ?_
    · refine sum_le_sum fun k hk => ?_
      have h := mem_range.mp hk
      have u := log_sub_le (one_pos.trans_le (r.rest_lb hA h))
        (one_pos.trans_le (r.rest_lb hA h.le))
      rw [show r.rest A (k+1)-r.rest A k = -r.δ by rw [rest_succ]; ring, neg_div] at u
      linarith
    · rw [sum_range_sub' (fun k => log (r.rest A k))]
      have := log_nonneg hf
      have h : log (r.rest A 0) - log A ≤ 1 := by
        unfold rest; rw [time_zero]
        refine (log_sub_le (by linarith) h0).trans ((div_le_one h0).mpr ?_)
        linarith
      linarith

lemma beat_error (hb : 0 < b) (hA : 1 < A) :
    |r.beat b A - b| ≤ peak b A := by
  let S := ∑ k ∈ range (r.count A), r.δ / r.rest A k
  have h : |S-log A| ≤ 1 := by
    obtain ⟨_,_⟩ := r.compare hA
    rw [abs_le]
    unfold S; constructor <;> linarith
  have he : r.beat b A - b = peak b A * (S-log A) := by
    have e : peak b A * log A = b := div_mul_cancel₀ _ (log_pos hA).ne'
    unfold S beat height
    rw [mul_sub,e,mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [he,abs_mul,abs_of_pos (peak_pos hb hA)]
  exact mul_le_of_le_one_right (peak_pos hb hA).le h

lemma tendsto_beat (hb : 0 < b) : Tendsto (r.beat b) atTop (𝓝 b) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall (fun _ => dist_nonneg)) ?_ (tendsto_peak b)
  filter_upwards [eventually_gt_atTop 1] with A hA
  rw [Real.dist_eq]; exact r.beat_error hb hA

/-! ## Discrete superlevels

A starting-index bound leads to a summation-by-parts bound for both
displacement integrals and orbit sums.
-/

def jump (b A : ℝ) : ℕ → ℝ
  | 0 => r.height b A 0
  | k+1 => r.height b A (k+1) - r.height b A k

lemma jump_nonneg (hb : 0 < b) (hA : 1 < A) {k} (h : k ≤ r.count A) :
    0 ≤ r.jump b A k := by
  cases k
  · exact (r.height_pos hb hA h).le
  · exact sub_nonneg.mpr (r.height_mono hb hA (Nat.le_succ _) h)

lemma jump_sum (b A) (k) :
    ∑ j ∈ range (k+1), r.jump b A j = r.height b A k := by
  induction k with
  | zero => simp [jump]
  | succ k ih => rw [sum_range_succ,ih,jump]; ring

lemma jump_sum_le (hb : 0 < b) (hA : 1 < A) :
    ∑ k ∈ range (r.count A), r.jump b A k ≤ peak b A := by
  refine le_trans ?_ (r.height_peak hb hA le_rfl)
  rw [← jump_sum,sum_range_succ]
  exact le_add_of_nonneg_right (r.jump_nonneg hb hA le_rfl)

def tail (A : ℝ) (k : ℕ) : ℝ := r.time (r.count A) - r.time k

lemma tail_nonneg (A) {k} (h : k ≤ r.count A) : 0 ≤ r.tail A k :=
  sub_nonneg.mpr (r.time_mono h)

lemma height_mul_tail (hb : 0 < b) (hA : 1 < A) {k} (h : k ≤ r.count A) :
    r.height b A k * r.tail A k ≤ peak b A := by
  have he : r.height b A k * r.rest A k = peak b A :=
    div_mul_cancel₀ _ (one_pos.trans_le (r.rest_lb hA h)).ne'
  rw [← he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by linarith [r.time_le hA]) _)
    (r.height_pos hb hA h).le

lemma jump_sum_tail (b A) :
    ∑ k ∈ range (r.count A), r.jump b A k * r.tail A k = r.beat b A := by
  unfold tail beat
  generalize r.count A = n
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [time_succ,
      show ∀ k, r.time n + r.δ - r.time k = (r.time n - r.time k) + r.δ from fun k => by ring,
      mul_add]
    rw [sum_add_distrib, ← sum_mul,jump_sum,sum_range_succ,ih,
      sum_range_succ (fun k => r.height b A k * r.δ)]
    simp

lemma jump_bound (hb : 0 < b) (hA : 1 < A) (ρ C : ℝ) (hC : 0 ≤ C) {m : ℕ → ℝ}
    (h : ∀ k < r.count A, m k ≤ ρ * r.tail A k + C) :
    ∑ k ∈ range (r.count A), r.jump b A k * m k ≤
      ρ * r.beat b A + peak b A * C := by
  rw [← jump_sum_tail]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (r.jump_sum_le hb hA) hC))
  rw [mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  have hl := mem_range.mp hk
  exact (mul_le_mul_of_nonneg_left (h k hl) (r.jump_nonneg hb hA hl.le)).trans (by ring_nf; exact le_rfl)

/-- Layer cake pointwise inequality: covers supplied as point charges `f`. -/
lemma layer_bound {i} (hi : i < r.count A)
    (f : ℕ → ℝ) (hf : ∀ k < r.count A, 0 ≤ f k) (hk : ∀ k ≤ i, r.jump b A k ≤ f k) :
    r.height b A i ≤ ∑ k ∈ range (r.count A), f k := by
  rw [← jump_sum]
  refine le_trans (sum_le_sum (g := f) fun _ g => hk _ (Nat.lt_succ_iff.mp (mem_range.mp g))) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun k hk _ => hf k (mem_range.mp hk)

end Pulse
end BSD.P2.Wild

/-!
# Boxes for a harmonic pulse
-/

namespace BSD.P2.Wild.Pulse

open Real Finset
open scoped Classical

variable {F : Level}

def box (c : TimeCell) (h : ℝ) (hh : 0 ≤ h) : Slot c.F where
  p := h • c.openProfile
  h := h
  reg := .smul ⟨⟨⟨c.openProfile_nonneg,c.compact_openProfile⟩,
    c.lowerSemicontinuous_openProfile⟩, c.bv_openProfile,c.atLevel_openProfile⟩ hh
  X := ⟨c.a,c.b,c.g,c.lt.le⟩
  bound y := by
    rw [Profile.down_smul, Profile.down]
    by_cases hy : c.F.liftTime y ∈ interior c.set
    · rw [c.openProfile_apply_of_mem hy,mul_one]
    · rwa [c.openProfile_apply_of_notMem hy,mul_zero]
  support := by
    intro y hy
    rw [Profile.down_smul, Profile.down] at hy
    have hm : c.F.liftTime y ∈ closure c.set := by
      apply subset_closure
      apply interior_subset
      by_contra hn
      rw [c.openProfile_apply_of_notMem hn,mul_zero] at hy
      exact hy rfl
    rw [c.closure_set,c.mem_band] at hm
    rw [← c.F.resTime_liftTime y]
    exact hm

lemma box_mu (c : TimeCell) (h hh) :
    (box c h hh).p.mu = h * ((c.b - c.a) / c.F.degree) := by
  change (h • c.openProfile).mu = _
  rw [Profile.mu_smul,c.mu_openProfile]
  rfl

variable (r : Pulse) (B : Set F.G)

def size (A : ℝ) := Fintype.card (B × Fin (r.count A))

def key (A : ℝ) : Fin (r.size B A) ≃ B × Fin (r.count A) :=
  (Fintype.equivFin _).symm

variable {b A : ℝ}

def k (i : Fin (r.size B A)) : ℕ := (r.key B A i).2

lemma k_lt (i : Fin (r.size B A)) : r.k B i < r.count A := (r.key B A i).2.isLt

def color (i : Fin (r.size B A)) : F.G := (r.key B A i).1

lemma color_mem (i : Fin (r.size B A)) : r.color B i ∈ B := (r.key B A i).1.2

lemma eq {i j : Fin (r.size B A)} (hc : r.color B i = r.color B j) (he : r.k B i = r.k B j) :
    i = j :=
  (r.key B A).injective (Prod.ext (Subtype.ext hc) (Fin.ext he))

def cell (t : ℝ) (i : Fin (r.size B A)) : TimeCell :=
  ⟨F,r.color B i,t+r.time (r.k B i), t+r.time (r.k B i)+r.span, lt_add_of_pos_right _ r.span_pos⟩

variable (hb : 0 ≤ b) (hA : 1 < A) (t : ℝ)

/-- Boxes of height b/((1+A−iδ) log A) (open-cell convention). -/
def pack : Pack F where
  n := r.size B A
  slot i := box (r.cell B t i) (r.height b A (r.k B i)) (by
    exact div_nonneg (div_nonneg hb (log_pos hA).le)
      (zero_le_one.trans (r.rest_lb hA (r.k_lt B i).le)))
  disjoint {i j} h := by
    rw [Strip.disjoint_set]
    by_cases hc : r.color B i = r.color B j
    · right
      have he : r.k B i ≠ r.k B j := fun he => h (r.eq B hc he)
      have gap {k l} (hkl : k < l) : t+r.time k+r.span < t+r.time l := by
        linarith [r.time_gap hkl,r.span_lt]
      exact (lt_or_gt_of_ne he).imp (fun hl => gap hl) (fun hl => gap hl)
    · exact Or.inl hc

variable (i : Fin (r.size B A))

lemma a : ((r.pack B hb hA t).slot i).X.a = t + r.time (r.k B i) := rfl

lemma end_time :
    ((r.pack B hb hA t).slot i).X.b = t + r.time (r.k B i) + r.span := rfl

lemma len : ((r.pack B hb hA t).slot i).X.len = r.span :=
  add_sub_cancel_left _ _

lemma slot_mu : ((r.pack B hb hA t).slot i).p.mu =
    r.height b A (r.k B i) * (r.span / F.degree) := by
  simp [pack,box_mu,cell]

lemma sum_k (f : ℕ → ℝ) :
    ∑ i : Fin (r.size B A), f (r.k B i) =
      B.ncard * ∑ k ∈ range (r.count A), f k := by
  refine ((r.key B A).sum_comp (fun j => f j.2)).trans ?_
  rw [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  simp [Set.ncard_eq_toFinset_card']

lemma pack_mu :
    (r.pack B hb hA t).p.mu = r.beat b A * ((1-r.θ) * B.ncard / F.degree) := by
  rw [Pack.mu_p]
  refine (sum_congr (by rfl) (fun i _ => r.slot_mu B hb hA t i)).trans ?_
  refine (r.sum_k B (A := A) (fun k => r.height b A k * (r.span / F.degree))).trans ?_
  unfold span beat
  rw [← sum_mul,← sum_mul]; ring

lemma pack_p :
    (r.pack B hb hA t).p = b • (r.pack B (show (0:ℝ) ≤ 1 by norm_num) hA t).p := by
  rw [Pack.p,Pack.p,smul_sum]
  refine sum_congr (by rfl) (fun j _ => ?_)
  change _ = b • (r.height 1 A (r.k B j) • (r.cell B t j).openProfile)
  have e : b * r.height 1 A (r.k B j) = r.height b A (r.k B j) := by
    unfold height peak
    ring
  rw [smul_smul,e]; rfl

end BSD.P2.Wild.Pulse

end OAI.NumberTheory.BirchSwinnertonDyer
