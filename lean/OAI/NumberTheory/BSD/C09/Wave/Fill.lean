module
public import OAI.NumberTheory.BSD.C09.Wave.BandGap
import OAI.NumberTheory.BSD.C09.Wave.Angular
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section

namespace OAI.NumberTheory.BSD.WaveBudget
open Profile WaveSum Set
open scoped Quaternion

variable {G : PhaseGroup} {C : Cost G}

/-! ### Recentering -/

private def base (i : ℤ) : Z G := Z.e (i/64)

private def center (i : ℤ) (P : Profile G) : Profile G :=
  (base i : Z G).rho • P.tr (base i)⁻¹

private def piece (G : PhaseGroup) (i : ℤ) (P : WaveSum) : Profile G :=
  center i ((P.profile G).cell i)

private theorem center_cost (g : C.Good) {i : ℤ} {P : Profile G}
    (h : Valid C (center i P * center i P)) :
    C.Regular P ∧ C.price P + (P*P).comass ≤ A C (center i P * center i P) := by
  let x : Z G := base i
  let Q := center i P
  have hq : C.Regular Q := by simpa only [rootOf_sq] using h.reg
  have hp : C.Regular P := by
    have e : x.rho⁻¹ • Q.tr x = P := by
      change x.rho⁻¹ • (x.rho • P.tr x⁻¹).tr x = P
      rw [Profile.tr_smul,Profile.tr_tr,inv_mul_cancel,Profile.tr_one]
      ext z
      rw [smul_apply_of_nonneg _ _ (inv_nonneg.mpr x.rho_nonneg),
        smul_apply_of_nonneg _ _ x.rho_nonneg, inv_mul_cancel_left₀ x.rho_ne]
    exact e ▸ g.regular_smul (g.regular_tr hq x) _
  have pe : C.price Q = C.price P := by
    change C.price (x.rho • _) = _
    rw [g.price_smul (g.regular_tr hp _) x.rho_nonneg, g.price_tr hp,
      x.rho_sq]
    change x.freq * (x⁻¹.freq * _) = _
    rw [Z.freq_inv, mul_inv_cancel_left₀ x.freq_ne]
  have ce : (Q*Q).comass = (P*P).comass := by
    have e : Q*Q = x.freq • (P*P).tr x⁻¹ := by
      change (x.rho • P.tr x⁻¹) * (x.rho • P.tr x⁻¹) = _
      ext z
      rw [mul_apply,smul_apply_of_nonneg _ _ x.rho_nonneg,
        smul_apply_of_nonneg _ _ x.freq_nonneg, Profile.tr_mul,mul_apply,← x.rho_sq]
      ring
    rw [e,Profile.comass_smul,max_eq_left x.freq_nonneg,Profile.comass_tr,
      Z.freq_inv,mul_inv_cancel_left₀ x.freq_ne]
  refine ⟨hp, ?_⟩
  change _ ≤ A C (Q*Q)
  rw [A,rootOf_sq,pe,ce]
  cash only [(P*P).comass_nonneg]

variable (G)

private theorem piece_zero (i : ℤ) : piece G i 0 = 0 := by
  ext z; simp [piece,center,cell_apply]

private theorem piece_add (i : ℤ) (P Q : WaveSum) :
    piece G i (P+Q) = piece G i P + piece G i Q := by
  ext z
  simp only [piece,center,smul_apply,tr_apply,add_apply,cell_apply,profile_add]
  split <;> simp [mul_add]

private theorem piece_single (q : ℍ) {a b : ℝ} (h : 1 < b-a) (i : ℤ) :
    piece G i (single q a b) = strip G ((b-a)⁻¹ • q)
      (max 0 (a - i/64)) (min (1/64) (b - i/64)) := by
  ext z
  let x : Z G := base i
  have xt : x.t = i/64 := rfl
  have xg : x.g = 1 := rfl
  rw [piece,profile_single _ _ h]
  change (x.rho • (Profile.cell _ i).tr x⁻¹) z = _
  rw [smul_apply_of_nonneg _ _ x.rho_nonneg,tr_apply,inv_inv,cell_apply,strip_apply,strip_apply,
    Z.t_mul, Z.g_mul, xt, xg, mul_one,Z.rho_mul]
  have e : z.t ∈ Ioo (max 0 (a - i/64)) (min (1/64) (b - i/64)) ↔
      z.t + i/64 ∈ cellI i ∧ z.t + i/64 ∈ Ioo a b := by
    simp only [cellI,mem_Ioo,max_lt_iff,lt_min_iff]
    grind
  simp only [e, ← ite_and]
  split
  · field_simp [x.rho_ne]
  · rw [mul_zero]

private def cells (a b : ℝ) : Finset ℤ :=
  Finset.Icc ⌊64*a-1⌋ ⌈64*b⌉

private theorem piece_out (q : ℍ) {a b : ℝ} (h : 1 < b-a) {i : ℤ} (hi : i ∉ cells a b) :
    piece G i (single q a b) = 0 := by
  rw [piece_single G q h]
  apply strip_short
  by_contra! hc
  apply hi
  have hlo : (⌊64*a-1⌋ : ℝ) ≤ i := by cash only [hc]
  have hhi : (i:ℝ) ≤ ⌈64*b⌉ := by cash only [hc]
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩

private theorem cells_card {a b : ℝ} (h : 1 < b-a) :
    ((cells a b).card : ℝ) ≤ 100 * (b-a) := by
  rw [cells,Int.card_Icc,← Int.cast_natCast, Int.toNat_of_nonneg]
  · cash
  · have : (0:ℝ) ≤ (↑(⌈64*b⌉ + 1 - ⌊64*a-1⌋ : ℤ)) := by cash
    exact_mod_cast this

private theorem strip_inter (q r : ℍ) (a b c d : ℝ) :
    strip G q a b * strip G r c d =
      strip G q (max a c) (min b d) * strip G r (max a c) (min b d) := by
  ext z
  simp only [mul_apply,strip_apply,← Ioo_inter_Ioo, mem_inter_iff]
  rw [ite_and,ite_and]; split_ifs <;> simp

variable {G}

/-! ### Covariance estimate -/

private structure Pair (C : Cost G) (K : ℝ) (P Q : WaveSum) : Prop where
  valid (i : ℤ) : Valid C (piece G i P * piece G i Q)
  bound (s : Finset ℤ) :
    (∑ i ∈ s, A C (piece G i P * piece G i Q)) ≤ K * (P.err * Q.err)

variable {K : ℝ} {P Q R : WaveSum}

private theorem zero_mul_piece (V : Profile G) : 0 * V = 0 := by ext; simp

private theorem charge_zero (g : C.Good) : A C 0 = 0 := by
  simp [A,rootOf_zero,g.price_zero]

private theorem Pair.flip (h : Pair C K P Q) : Pair C K Q P := by
  have e (i) : piece G i Q * piece G i P = piece G i P * piece G i Q := ext fun _ => mul_comm _ _
  refine ⟨fun i => ?_,fun s => ?_⟩
  · rw [e]; exact h.valid i
  · simp only [e,mul_comm Q.err P.err]; exact h.bound s

private theorem pair_zero (g : C.Good) : Pair C K 0 Q := by
  refine ⟨fun i => ?_,fun s => ?_⟩
  · rw [piece_zero,zero_mul_piece]; exact (cheap_zero g).valid
  · simp [piece_zero,zero_mul_piece,charge_zero g]

private theorem Pair.add_pair (g : C.Good) (h : Pair C K P R) (k : Pair C K Q R) :
    Pair C K (P+Q) R := by
  have e (i) : piece G i (P+Q) * piece G i R =
      piece G i P * piece G i R + piece G i Q * piece G i R := by
    rw [piece_add]; exact ext fun _ => add_mul _ _ _
  refine ⟨fun i => ?_,fun s => ?_⟩
  · rw [e]; exact (h.valid i).add g (k.valid i)
  · rw [err_add,add_mul,mul_add]
    apply le_trans _ (add_le_add (h.bound s) (k.bound s))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [e]
    exact ((h.valid i).cheap_add g (k.valid i)).le

private theorem size_bound {x y L M : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 < L) (hLM : L ≤ M) :
    100 * L * (K * (L⁻¹ * x * (M⁻¹ * y))) ≤
      2*K * ((8*x / √L) * (8*y / √M)) := by
  have e : 100 * L * (K * (L⁻¹ * x * (M⁻¹ * y))) = (100/M) * (K*x*y) := by
    field_simp
  rw [e]
  calc
    _ ≤ (128/(√L * √M)) * (K*x*y) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      cash only [hL,hLM,Real.sqrt_monotone hLM]
    _ = _ := by ring

section
variable (g : C.Good) (hK : 0 ≤ K)
  (bound : ∀ (q r : ℍ) (a b : ℝ), 0 ≤ a → b ≤ 1/64 →
    Cheap C (strip G q a b * strip G r a b) (K * (‖q‖ * ‖r‖)))

include g hK bound

private theorem pair_short (q r : ℍ) {a b c d : ℝ}
    (ha : 1 < b-a) (hc : 1 < d-c) (hlen : b-a ≤ d-c) :
    Pair C (2*K) (single q a b) (single r c d) := by
  let fee := K * ((b-a)⁻¹ * ‖q‖ * ((d-c)⁻¹ * ‖r‖))
  have hp : 0 < b-a := by cash
  have hp' : 0 < d-c := by cash
  have hn : 0 ≤ fee := by unfold fee; positivity
  have hf (i) : Cheap C (piece G i (single q a b) * piece G i (single r c d)) fee := by
    rw [piece_single _ _ ha,piece_single _ _ hc,strip_inter]
    apply Cheap.mono (bound _ _ _ _ (by cash) (by cash))
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hp'.le)]
  refine ⟨fun i => (hf i).valid,fun s => ?_⟩
  rw [err_single _ ha,err_single _ hc]
  apply le_trans _ (size_bound hK (norm_nonneg _) (norm_nonneg _) hp hlen)
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := cells a b))]
  · apply le_trans (Finset.sum_le_sum (fun i _ => (hf i).le))
    rw [Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    apply le_trans _ (cells_card ha)
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  · intro i hi hni
    rw [piece_out _ _ ha (fun h => hni (Finset.mem_inter.mpr ⟨hi,h⟩)), zero_mul_piece, charge_zero g]

private theorem pairs (P Q : WaveSum) : Pair C (2*K) P Q := by
  induction P with
  | zero => exact pair_zero g
  | add _ _ h k => exact h.add_pair g k
  | single q a b ha _ =>
    induction Q with
    | zero => exact (pair_zero g).flip
    | add _ _ h k => exact (h.flip.add_pair g k.flip).flip
    | single r c d hc _ =>
      rcases le_total (b-a) (d-c) with h|h
      · exact pair_short g hK bound q r ha hc h
      · exact (pair_short g hK bound r q hc ha h).flip

end

public theorem rule : WaveBudgetRule where
  regular_cell_profile g hb P i := by
    obtain ⟨K,hK,b⟩ := cheap_strip g hb
    exact (center_cost g ((pairs g hK b P P).valid i)).1
  budget g hb := by
    obtain ⟨K,hK,b⟩ := cheap_strip g hb
    refine ⟨2*K+1,by cash only [hK], fun P s => ?_⟩
    have h := pairs g hK b P P
    apply le_trans (Finset.sum_le_sum (fun i _ => (center_cost g (h.valid i)).2))
    apply (h.bound s).trans
    cash

end OAI.NumberTheory.BSD.WaveBudget
