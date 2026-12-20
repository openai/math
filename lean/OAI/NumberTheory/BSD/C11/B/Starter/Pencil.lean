module

public import OAI.NumberTheory.BSD.C11.B.Starter.Initial
public import OAI.NumberTheory.BSD.C11.B.Starter.Selection
public import OAI.NumberTheory.BSD.MRP.Parity.Flags

import OAI.NumberTheory.BSD.C09.Chart.PiSheet
import OAI.NumberTheory.BSD.Cat.Mat.Matrix
import OAI.NumberTheory.BSD.C05.Flags.Push
import OAI.NumberTheory.BSD.C05.Initial.Pooled
import OAI.NumberTheory.BSD.C05.Sep.FlagPi

/-!
# Pencil grading and simultaneous selection

Combine the section grading inequality on cuts and the parity
estimates with our numeric selection lemma. On the h-side:
at each scalar probe we have a column chart. Repeat the cut at bit-indexed
copies, apply an integral matrix and grade by columns, then grade by the
second partition (coarsening of the sectors). This only increases
degree in average. Apply to every step in
a simple flag and integrate.
-/

noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

variable {C : Stage} [C.Full] {V : C.Obj}

lemma ColumnChart.splitsBlocks_copies (D : ColumnChart V) (J : Type) [Fintype J] :
    (D.copies J).SplitsBlocks (sectors fun _ => V) := by
  classical
  have reg (i j : J) : D.base.reg (if j = i then ⊤ else ⊥) := by split <;> simp
  constructor
  · intro i
    rw [sectors_block_pi, D.reg_copies_pi]
    exact reg i
  rw [D.d_copies_top]
  simp_rw [sectors_block_pi, D.d_copies_pi (reg _), apply_ite D.base.d, Degree.d_bot]
  simp

namespace C11.Starter

section spread
open MeasureTheory

/-- To compare sums of flag degrees it's enough to compare cut degrees
at each step, provided the endpoint corrections agree in total. -/
lemma sum_spread_le {I J : Type*} [Fintype I] [Fintype J]
    {L : Type*} [RankLat L]
    {f : I → L → ℝ} {g : J → L → ℝ} {x : I → F L} {y : J → F L}
    (hx : ∀ i, Simple (x i)) (hy : ∀ j, Simple (y j))
    (hf : ∀ i, f i ⊥ = 0) (hg : ∀ j, g j ⊥ = 0)
    (top : ∑ i, f i ⊤ = ∑ j, g j ⊤)
    (le : ∀ t, ∑ i, f i (cut (x i) t) ≤ ∑ j, g j (cut (y j) t)) :
    ∑ i, spread (f i) (x i) ≤ ∑ j, spread (g j) (y j) := by
  have hf' (i) (_ : i ∈ Finset.univ) := (hx i).integrable_layer (hf i)
  have hg' (j) (_ : j ∈ Finset.univ) := (hy j).integrable_layer (hg j)
  unfold spread
  rw [← integral_finsetSum _ hf', ← integral_finsetSum _ hg']
  refine integral_mono (integrable_finsetSum _ hf') (integrable_finsetSum _ hg') ?_
  intro t
  by_cases h : t ≤ 0
  · simp only [layer, h, ite_true, Finset.sum_sub_distrib, top]
    exact sub_le_sub_right (le t) _
  · simpa only [layer, h, ite_false, sub_zero] using le t

end spread

open MRP.Parity
open scoped BigOperators

section
attribute [local instance] keyOrder

variable {U k S ι : Type} [CommRing k] [Fintype ι]
  (D : ColumnChart V) (ρ : (U → k) →+* V.End)
  (q : U → S) (π : S → Equiv.Perm ι) (T : U → ι → GLbit k)
  (hint : ∀ a, D.Integral (ρ a))
include hint

/-- Changing to the pencil basis on copies. -/
private lemma integral_basis :
    D.chart.Integral (.copies V (Bits ι)) (.copies V (Bits ι)) (basisEnd ρ T) := by
  rw [D.integral_copies, basisEnd, rack]
  intro j i
  rw [entry_matrix]
  exact hint _

variable [Fintype (Bits ι)]

private lemma start_good {A : V.Cut} (ha : D.base.reg A) :
    (D.copies (Bits ι)).reg (start ρ T A) ∧
    (∑ _ : Bits ι, D.base.d A) ≤ (D.copies (Bits ι)).d (start ρ T A) := by
  have h := integral_basis D ρ T⁻¹ hint
  have hp := (D.reg_copies_pi (fun _ : Bits ι => A)).mpr (fun _ => ha)
  refine ⟨h.reg_map hp, ?_⟩
  have hle : (D.copies (Bits ι)).extd (Cut.pi fun _ => A) ≤
      (D.copies (Bits ι)).extd (start ρ T A) :=
    h.le_map (basisEnd_bijective ..).1 _
  rw [Degree.extd_eq _ hp,
      (D.copies _).extd_eq (show (D.copies _).reg (start ρ T A) from h.reg_map hp),
      WithBot.coe_le_coe, D.d_copies_pi (fun _ => ha)] at hle
  exact hle

/-- First grading (by copies). -/
private lemma first_good {A : V.Cut} (ha : D.base.reg A) :
    (∀ d, D.base.reg (firstCut ρ T d A)) ∧
    (∑ _ : Bits ι, D.base.d A) ≤ ∑ d, D.base.d (firstCut ρ T d A) := by
  obtain ⟨hr, hle⟩ := start_good D ρ T hint ha
  have hs := D.splitsBlocks_copies (Bits ι)
  have hr' := hs.reg_grade hr
  have hle' := hle.trans (hs.le_grade hr)
  rw [← pi_coordinate] at hr' hle'
  rw [D.reg_copies_pi] at hr'
  rw [D.d_copies_pi hr'] at hle'
  exact ⟨hr', hle'⟩

variable [Fintype S] (hs : D.base.SplitsBlocks (blocks ρ q))
include hs

/-- Second grading (by sectors). -/
private lemma both_good {A : V.Cut} (ha : D.base.reg A) :
    (∀ d, D.base.reg (pencilCut ρ q π T d A)) ∧
    (∑ _ : Bits ι, D.base.d A) ≤ ∑ d, D.base.d (pencilCut ρ q π T d A) := by
  obtain ⟨hr, hle⟩ := first_good D ρ T hint ha
  simp only [pencilCut, sideCut_eq_grade, ← blocks_coarsen]
  exact ⟨fun d => (hs.coarsen _).reg_grade (hr d),
    hle.trans <| Finset.sum_le_sum fun d _ => (hs.coarsen _).le_grade (hr d)⟩

/-- Apply at each score of the seed flag. -/
lemma h_grade {F : V.Flt} (hf : Simple F) (hr : ∀ t, D.base.reg (cut F t)) :
    (∀ d t, D.base.reg (cut (pencilF ρ q π T d F) t)) ∧
    spread D.base.d F ≤ 𝔼 d, spread D.base.d (pencilF ρ q π T d F) := by
  have h (t) := both_good D ρ q π T hint hs (hr t)
  simp_rw [← cut_pencilF] at h
  refine ⟨fun d t => (h t).1 d, ?_⟩
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),
    mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact sum_spread_le (fun _ => hf) (fun d => simple_pencilF _ _ _ _ d hf)
    (fun _ => Degree.d_bot _) (fun _ => Degree.d_bot _) rfl (fun t => (h t).2)

end

/-! ## Correction in the other trace -/

namespace DTrace

open Finset D.Pencil

private def σ (x : ZMod 2) : ℝ := sign x

lemma σ_sq (x) : σ x ^ 2 = 1 := by
  unfold σ
  rcases sign_eq x with h|h <;> simp [h]

lemma σ_expect : 𝔼 x, σ x = 0 := by
  have h : (univ : Finset (ZMod 2)) = {0,1} := by decide
  rw [expect_eq_sum_div_card, h]
  simp [σ]

variable (T : Table)

def coeff (d : Bits T.P) : ℝ := -4 * ∑ i, σ (d i)

lemma coeff_sum : ∑ d, coeff T d = 0 := by
  unfold coeff
  rw [← mul_sum]
  have h : (𝔼 d : Bits T.P, ∑ i, σ (d i)) = 0 := signs_expect σ σ_expect
  rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at h
  rw [h.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_zero]

lemma coeff_scale (d) : T.dscale ^ 2 * coeff T d = weight σ d := by
  rw [T.dscale_sq]
  unfold Table.count coeff weight
  ring

/-- Lower bound for any family of scalar degrees using a corrected
cut inequality. The coefficient is the length multiplier (before
scaling); the scaled coefficient is `weight σ`. -/
lemma lower {L : Type*} [RankLat L] (Y : Bits T.P → F L) (simple : ∀ d, Simple (Y d))
    {K H μ : ℝ} (hh : 0 ≤ H) (hk : 0 ≤ K)
    (hlen : 𝔼 d, (len (Y d) - μ)^2 ≤ H^2 * K)
    (D : Bits T.P → T.Both → Degree L)
    (top : ∀ d i, (D d i).d ⊤ = 0)
    (h : ∀ t, ∑ d, coeff T d * len (cut (Y d) t) ≤
        ∑ d, ∑ i, (D d i).d (cut (Y d) t)) :
    -(H * √K) ≤ 𝔼 d, T.dscale ^ 2 * ∑ i, spread (D d i).d (Y d) := by
  refine (correction hh hk σ σ_expect σ_sq _ μ hlen).trans ?_
  simp_rw [← coeff_scale T, mul_assoc, ← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hh' := sum_spread_le (J := Bits T.P × T.Both)
    (f := fun d u => coeff T d * len u) (g := fun j => (D j.1 j.2).d)
    simple (fun j => simple j.1) (by simp) (fun _ => Degree.d_bot _)
    (by simp [top, ← sum_mul, coeff_sum])
    (fun t => by rw [Fintype.sum_prod_type]; exact h t)
  rw [Fintype.sum_prod_type] at hh'
  refine le_trans (le_of_eq ?_) hh'
  exact sum_congr rfl fun i _ => ((spread_mul _ len _).trans (by rw [spread_len])).symm

end DTrace

/-! ## Candidates indexed by bits -/

namespace Candidate
open D
open D.Pencil (lines lines_good lines_q_single)

variable [C.Tensor]
variable (k : Kit C)
  (T : Site k.tab.Both k.tab.Row → k.tab.P → GLbit Kalg)
  (F : k.X.Flt)

/-- Candidate after grading. -/
def y (d : Bits k.tab.P) := pencilF k.g.ρ Prod.fst k.tab.π T d F

abbrev deg (d : Bits k.tab.P) := k.g.degree (lines k.tab.π d)

def dtrace (d : Bits k.tab.P) :=
  k.tab.dscale ^ 2 * ∑ i, spread (deg k d (Pi.single i 1)).d (y k T F d)

lemma cap (d) {a b} (h : InCap a b F) : InCap a b (y k T F d) :=
  let p := push_pencilCut k.g.ρ Prod.fst k.tab.π T d
  ⟨(p.pushF_anchor a).ge.trans (p.pushF_mono h.1),
    (p.pushF_mono h.2).trans_eq (p.pushF_anchor b)⟩

lemma simple (h : Simple F) (d) : Simple (y k T F d) :=
  simple_pencilF _ _ _ _ d h

variable {σ : C.KLin Kalg} {a K H ε δ : ℝ} {β : Set.Ioc (0 : ℝ) 1}

open Finset in
lemma horizontal [C.TensorFlat] [C.TensorVol] (hk : k.Good σ a β δ)
    (hf : k.tab.Seed k.q k.h k.split F k.n K δ) :
    (∀ d t, k.h.reg (cut (y k T F d) t)) ∧
    -δ * √k.n ≤ 𝔼 d, k.tab.htrace k.q k.h (y k T F d) := by
  have run (x : QCol k.tab.Ax) :
      (∀ d t, k.h.reg (cut (y k T F d) t)) ∧
      spread (k.h.probe x).d F ≤ 𝔼 d, spread (k.h.probe x).d (y k T F d) :=
    h_grade (k.slate.base.probe x) k.g.ρ Prod.fst k.tab.π T
      (fun f => hk.integral.one.rho f x) (hk.splits_probe x)
      hf.simple hf.reg
  rw [neg_mul]
  refine ⟨(run 0).1, hf.lower.trans ?_⟩
  unfold Table.htrace
  rw [← mul_expect, expect_sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (run _).2) (sq_nonneg _)

section
variable [AtlasGap]

lemma top (d) (i : k.tab.Both) :
    (deg k d (Pi.single i 1)).d ⊤ = 0 := by
  rw [deg, k.g.degree_d_top (lines_good _ _)]
  simp [lines_q_single]

lemma upper (d)
    (hr : ∀ x t, (deg k d x).reg (cut (y k T F d) t)) :
    dtrace k T F d ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (Finset.sum_nonpos fun i _ => ?_)
  rw [spread_eq_integral (top ..)]
  refine MeasureTheory.integral_nonpos fun t => ?_
  exact (k.g.degree_d_le (hi := 0) (lines_good _ _) (by simp [lines_q_single]) (hr _ t)).trans
    (zero_mul _).le

lemma lower (hf : k.tab.Seed k.q k.h k.split F k.n K δ)
    (hh : 0 ≤ H) (hk : 0 ≤ K)
    (est : Estimates k.tab.π k.split F (y k T F) H)
    (tr : ∀ t, Pencil.Traced k.tab.π T k.g (cut F t)) :
    (∀ d x t, (deg k d x).reg (cut (y k T F d) t)) ∧
    -(H * √K) ≤ 𝔼 d, dtrace k T F d := by
  constructor
  · intro d x t
    rw [y, cut_pencilF]
    exact (tr t).reg d x
  have len_sq := est.len_sq.trans (mul_le_mul_of_nonneg_left hf.cost (sq_nonneg _))
  exact DTrace.lower k.tab _ (simple k T F hf.simple) hh hk len_sq
    (fun d i => deg k d (Pi.single i 1)) (top k)
    (fun t => by simp_rw [y, cut_pencilF]; exact (tr t).lower)
end

def width (d) :=
  (sectors k.lanes).pooled k.n k.tab.π (k.split.mapF (y k T F d))

lemma total_lane (h : k.X.vol = 1) : total (C.pi k.lanes).Cut = 1 :=
  k.split.vol_eq.symm.trans h

lemma bound (h : k.X.vol = 1) (hK : 0 ≤ K)
    (hf : k.tab.Seed k.q k.h k.split F k.n K δ) (d) :
    size (y k T F d) ≤ K * √k.n ∧ width k T F d ≤ 2 * K * k.n := by
  have cap' := cap k T F d hf.cap
  constructor
  · simpa only [show total k.X.Cut = 1 from h, Real.sqrt_one, one_mul]
      using cap'.size_le_sqrt_total_mul (mul_nonneg hK (Real.sqrt_nonneg _))
  · have hw := (sectors k.lanes).pooled_le_of_inCap k.n k.tab.π _ hK (k.split.inCap_mapF cap')
    rw [total_lane k h, mul_one] at hw
    exact hw

open Finset in
lemma lowerW (h : k.X.vol = 1) (hh : 0 ≤ H)
    (hf : k.tab.Seed k.q k.h k.split F k.n K δ)
    (est : Estimates k.tab.π k.split F (y k T F) H) :
    k.n / K ≤ (𝔼 d, width k T F d) + H * √K * √k.n := by
  have hsize := (sectors k.lanes).expect_size_flag_sum_charge_le k.n k.tab.π
  rw [total_lane k h, mul_one] at hsize
  refine hf.pooled.trans ?_
  simp only [width, Blocks.pooled_eq]
  rw [expect_comm]
  refine (expect_le_expect fun z _ => est.width _).trans ?_
  rw [expect_add_distrib, ← mul_expect]
  exact add_le_add le_rfl (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf.cost) hh) hsize
    (expect_nonneg fun _ _ => size_nonneg _) (mul_nonneg hh (Real.sqrt_nonneg _)))

lemma choose [C.TensorFlat] [C.TensorVol] [AtlasGap]
    (hk : k.Good σ a β δ)
    (hf : k.tab.Seed k.q k.h k.split F k.n K δ)
    (est : Estimates k.tab.π k.split F (y k T F) H)
    (tr : ∀ t, Pencil.Traced k.tab.π T k.g (cut F t))
    (reg : Regime K H ε δ (√k.n)) :
    ∃ d Y, (Initial.mk k d Y).Good σ a β (post K) ε := by
  have K0 := zero_le_one.trans reg.k
  obtain ⟨hd, hd'⟩ := lower k T F hf reg.h.le K0 est tr
  obtain ⟨hh, hh'⟩ := horizontal k T F hk hf
  have bd := bound k T F hk.vol_X K0 hf
  have ub d := (hk.htrace_upper (simple k T F hf.simple d) (hh d)).trans
    (mul_le_mul_of_nonneg_left (bd d).1 hk.eps)
  obtain ⟨d, w, bits, x, ylo⟩ := reg.select _ _ _ _
    (fun d => (bd d).2) (lowerW k T F hk.vol_X reg.h.le hf est)
    (fun _ => permCost_nonneg ..) (est.perm.trans hf.cost)
    ub hh' (fun d => upper k T F d (hd d)) hd'
  rw [neg_mul] at x ylo
  have le := mul_le_mul_of_nonneg_right (le_post reg.k) reg.r_pos.le
  exact ⟨d, y k T F d, {
    toGood := hk.mono reg.le
    lines := lines_good _ _
    seed := {
      simple := simple k T F hf.simple d
      reg := hh d
      cap := (cap k T F d hf.cap).mono (neg_le_neg le) le
      pooled := w
      cost := bits
      lower := x
    }
    dreg := hd d
    dtrace_lower := ylo
  }⟩

end Candidate

/-! ## Output -/

open D

/-- Simultaneous selection guarantee in a threshold/accuracy regime. -/
public structure Permit (K ε δ : ℝ) (n₀ : ℕ) : Prop where
  run {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [C.Rational]
    {k : Kit C} {σ : C.KLin Kalg} {a : ℝ} {β : Set.Ioc (0 : ℝ) 1}
    (hk : k.Good σ a β δ) (hn : n₀ ≤ k.n)
    {F : k.X.Flt} (hf : k.tab.Seed k.q k.h k.split F k.n K δ)
    (hs : ∀ t b, (k.g.shift b).Stable (cut F t))
    (hc : ∀ t f, Common f → (k.g.ρ f).Stable (cut F t)) :
    ∃ d Y, (Initial.mk k d Y).Good σ a β (post K) ε

/-- The threshold and required accuracy exist before we know
any of the categories. -/
public lemma permit [AtlasGap] [PencilGap] [Estimate]
    {K ε : ℝ} (hk : 1 ≤ K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀, Permit K ε δ n₀ := by
  obtain ⟨m, hm⟩ := PencilGap.witnesses
  obtain ⟨H, hh, est⟩ := Estimate.apply m
  obtain ⟨δ, hδ, _, n₀, hn⟩ := plan hk hh he
  refine ⟨δ, hδ, n₀, ⟨?_⟩⟩
  intro C _ _ _ _ _ k σ a β hkit large F hf hs hc
  obtain ⟨T, w⟩ := hm k.tab.π
  have est' := est k.g.ρ Prod.fst k.tab.π T k.split F Common
    hkit.vol_X hkit.mask (fun _ h t => hc t _ h) w.separated w.localized
  exact Candidate.choose k T F hkit hf est'
    (fun t => w.traced k.g _ (hs t) (hc t)) (hn k.n large)

end C11.Starter
end OAI.NumberTheory.BSD
