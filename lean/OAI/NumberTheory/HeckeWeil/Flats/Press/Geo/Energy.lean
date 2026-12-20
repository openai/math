module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Bill

/-! # Energy: bounding new V via occupancy and box squared mass -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- Deviation scale, going to zero. -/
def delta (k : ℕ) : ℝ := √(8 * (9 * ((k : ℝ) + 1)) / 2 ^ k)

lemma delta0 k : 0 ≤ delta k := Real.sqrt_nonneg _

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype D'] [Fintype B] [Fintype Y] [AddCommGroup Y]
  {f : Fabric D B (Y × Vec k)} {p : Pattern g k D D' B Y}
  {r G : ℝ} (bill : Bill f p r G) (good : f.Good) (mix : f.Mixed)
  {fee : Box g B Y → Fee g} {A tax : ℕ}
  (fair : ∀ z, Fair A tax (p.layout z.1) (p.ask f z) (fee z))
  {f' : Fabric D' (CellBase g B) Y} (outcome : p.Outcome f fee f')

lemma sq_sum {α : Type} (s : Finset α) (x : α → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) x

section
omit [Fintype D']

include bill good in
lemma total_scale : N f p * xscale f ≤ 8 * (2 * f.W + f.n) := by
  rw [xscale, ← mul_assoc]
  calc
    _ ≤ (8 * (f.n : ℝ)) * f.level := by gcongr 1; exact bill.count
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact level_sum f good

include bill mix in
/-- Thus linear errors charging drift over occupied boxes are negligible. -/
lemma deviation : N f p * (∑ z, drift f p z ^ 2) ≤ (delta k * f.V) ^ 2 := by
  calc
    _ ≤ (8 * f.n / 2 ^ k) * (9 * (k + 1) * f.energy) := by
      gcongr
      · exact (le_div_iff₀ (by positivity)).mpr bill.count
      · exact drift_sum f p bill.valid mix
    _ = _ := by
      rw [mul_pow, V_sq, delta, Real.sq_sqrt (by positivity)]
      ring

include bill in
lemma raw_sq :
    ∑ z, wt f p z ^ 2 ≤ 2 ^ k * f.energy := by
  unfold Fabric.energy
  rw [← sum_slots f p bill.valid, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [wt_eq]
  refine (sq_sum ..).trans ?_
  gcongr
  exact_mod_cast (card_le_univ _).trans_eq card_vec

include bill good mix in
/-- Depth cost (`√N` times L² mass norm). -/
lemma depth :
    √(N f p * ∑ z, wt f p z ^ 2) ≤
      r * (16 * (2 * f.W + f.n) + 2 * delta k * f.V) + (1 - r) * (3 * f.V) := by
  have := V0 f
  have := delta0 k
  rcases bill.casesR with hr | hr
  · simp only [hr, zero_mul, sub_zero, one_mul, zero_add]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left (raw_sq bill) (N0 ..)).trans ?_
    rw [← mul_assoc, mul_pow, V_sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (bill.count.trans ?_) (energy0 f)
    gcongr; norm_num
  · simp only [hr, one_mul, sub_self, zero_mul, add_zero]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    -- On refresh, improve the raw bound via the per-box mass cap.
    have h : ∑ z, wt f p z ^ 2 ≤
        N f p * (xscale f ^ 2 * 2) + (∑ z, drift f p z ^ 2) * 2 := by
      rw [N, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      unfold occ
      split
      · rename_i hb
        refine (pow_le_pow_left₀ (wt0 ..) (bill.cap hr z hb) 2).trans ?_
        linarith only [sq_nonneg (xscale f - drift f p z)]
      · rename_i hb
        rw [wt_dead _ _ _ hb, zero_mul, zero_add]
        norm_num
        positivity
    refine (mul_le_mul_of_nonneg_left h (N0 ..)).trans ?_
    have s2 := pow_le_pow_left₀ (mul_nonneg (N0 ..) (xscale0 ..)) (total_scale bill good) 2
    have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        2 * x ^ 2 + 2 * y ^ 2 ≤ (2 * x + 2 * y) ^ 2 := by nlinarith only [mul_nonneg hx hy]
    linarith only [s2, deviation bill mix,
      aux (8 * (2 * f.W + f.n)) (delta k * f.V) (by positivity) (by positivity)]

omit [Fintype B] [Fintype Y] [AddCommGroup Y] in
include fair in
lemma pile_le z : (p.pile f fee z : ℝ) ≤ (1 + 2 * A) * wt f p z := by
  rw [Pattern.pile, wt]
  norm_cast
  rw [add_mul, one_mul, mul_assoc]
  gcongr
  exact (fair z).width

include bill in
lemma sum_pull (m) (cost : Box g B Y → ℝ) :
    (∑ z, ∑ c, cost ((p.plan m).pullNode (z, c)).1) =
    Fintype.card g.S.ty * ∑ b, cost b := by
  rw [← Fintype.sum_prod_type']
  have h := Equiv.sum_comp (Equiv.ofBijective _ (bill.valid.bij m)) (fun z => cost z.1)
  refine h.trans ?_
  simp [Fintype.sum_prod_type, mul_sum]

end

include fair outcome in
/-- A cell at a live new base pulls from an occupied box. -/
lemma live_pay (z : Cell g B Y) (h : f'.live z.1) :
    1 ≤ ∑ c, occ f p ((p.plan (p.best f fee)).pullNode (z, c)).1 := by
  obtain ⟨y, hy⟩ := (live_iff ..).mp h
  obtain ⟨c, _, hc⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (hy.trans_le (outcome.load _))
  refine le_trans ?_ (single_le_sum (fun _ _ => occ0 f p _) (mem_univ c))
  -- Lane change `z.2` to `y` doesn't matter for occupancy.
  change 1 ≤ occ f p ((p.plan (p.best f fee)).pullNode ((z.1, y), c)).1
  unfold occ
  split
  · exact le_rfl
  · rename_i hb
    have h' := lt_of_lt_of_le (Nat.cast_pos.mpr hc) (pile_le fair _)
    rw [wt_dead _ _ _ hb, mul_zero] at h'
    exact (lt_irrefl _ h').elim

lemma n_eq {X : Type} [Fintype X] (f : Fabric D B X) :
    (f.n : ℝ) = ∑ z : B × X, if f.live z.1 then (1 : ℝ) else 0 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp [Fabric.n, mul_comm]

include bill fair outcome

lemma count' : (f'.n : ℝ) ≤ Fintype.card g.S.ty * N f p := by
  rw [N, ← sum_pull bill (p.best f fee), n_eq]
  refine sum_le_sum fun z _ => ?_
  split
  · exact live_pay fair outcome z ‹_›
  · exact sum_nonneg fun _ _ => occ0 ..

lemma energy' : f'.energy ≤ Fintype.card g.C.ty *
    (Fintype.card g.S.ty * ((1 + 2 * A) ^ 2 * ∑ z, wt f p z ^ 2)) := by
  rw [mul_sum, ← sum_pull bill (p.best f fee), mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α := ℝ) |>.mpr (outcome.load z)) 2
  push_cast at h
  refine h.trans ((sq_sum ..).trans ?_)
  rw [card_univ]
  gcongr with c
  rw [← mul_pow]
  gcongr
  exact pile_le fair _

omit bill fair outcome

/-- Amplification factor. Need bounded independently of `k`. -/
def amp (g : Shape) (A : ℕ) : ℝ :=
  √(Fintype.card g.C.ty * Fintype.card g.S.ty ^ 2 * (1 + 2 * (A : ℝ)) ^ 2)

lemma amp0 : 0 ≤ amp g A := Real.sqrt_nonneg _

include bill good mix fair outcome in
/-- Thus V control with gain on refresh. -/
lemma V' :
    f'.V ≤ amp g A *
      (r * (16 * (2 * f.W + f.n) + 2 * delta k * f.V) + (1 - r) * (3 * f.V)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth bill good mix) amp0)
  rw [Fabric.V, amp, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul (count' bill fair outcome) (energy' bill fair outcome) (energy0 _)
    (mul_nonneg (by positivity) (N0 ..))).trans ?_
  exact le_of_eq (by ring)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo
