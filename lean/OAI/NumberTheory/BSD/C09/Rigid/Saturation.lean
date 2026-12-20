module

public import OAI.NumberTheory.BSD.C09.Rigid.API
public import OAI.NumberTheory.BSD.C09.Derivative.API
import OAI.NumberTheory.BSD.C09.Quaternion.Schur
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion
open Filter Topology Sum

namespace OAI.NumberTheory.BSD.C09.Rigid

open QHerm

variable {ι κ : Type}

def step (s : ℝ) : QHerm (ι ⊕ Unit) := aug 0 0 s

theorem aug_add_step (D : QHerm ι) (x : QCol ι) (k s : ℝ) :
    D.aug x k + step s = D.aug x (k + s) := by
  rw [step, ← aug_add, add_zero, add_zero]

theorem step_diagonal [DecidableEq ι] (s : ℝ) :
    (step s : QHerm (ι ⊕ Unit)) = diagonal (Pi.single (inr ()) s) := by
  ext (i|i) (j|j) : 2 <;> simp [step, Matrix.diagonal_apply]

theorem exists_aug (A : QHerm (ι ⊕ Unit)) :
    ∃ D x k, A = aug D x k := by
  refine ⟨A.submatrix inl, A.off inl inr, (A.submatrix inr).diag (), ?_⟩
  rw [aug, ← eq_scalar]
  exact A.asBlock

/-- Extend a column by one entry. -/
def append (x : QCol ι) (v : ℍ) : QCol (ι ⊕ Unit) :=
  Matrix.fromRows x (Matrix.of fun _ _ => v)

theorem rankOne_append (x : QCol ι) (v : ℍ) :
    rankOne (append x v) =
      (rankOne x).aug (QCol.ofFun fun i => x i () * star v) (‖v‖ ^ 2) := by
  ext (i|i) (j|j) : 2 <;> rw [rankOne_apply]
  · exact (rankOne_apply x i j).symm
  · rfl
  · simp [append]
  · exact (Quaternion.self_mul_star v).trans (by
      simp [Quaternion.normSq_eq_norm_mul_self, sq])

theorem rankOne_append_one (x : QCol ι) :
    rankOne (append x 1) = (rankOne x).aug x 1 := by
  rw [rankOne_append, norm_one, one_pow, star_one,
    show (QCol.ofFun fun i => x i () * 1) = x from Matrix.ext fun i _ => mul_one _]

variable [Fintype ι] [Fintype κ] (N : Numerics)

/-- Saturation: exact width affinity upward at the final index. -/
def Sat (A : QHerm (ι ⊕ Unit)) : Prop :=
  ∀ s : ℝ, 0 ≤ s → N.V 0 (A + step s) - N.V 0 A = N.a * s * N.V 0 (A.submatrix inl)

/-- All positive definite augmentations saturated. -/
def Full (ι : Type) [Fintype ι] : Prop :=
  ∀ A : QHerm (ι ⊕ Unit), A.PD → Sat N A

theorem sat_aug {D : QHerm ι} {x : QCol ι} {k : ℝ} :
    Sat N (D.aug x k) ↔ ∀ s : ℝ, 0 ≤ s →
      N.V 0 (D.aug x (k + s)) - N.V 0 (D.aug x k) = N.a * s * N.V 0 D := by
  simp only [Sat, aug_add_step]
  rfl

theorem Rt_zero_bg (D : QHerm ι) (x : QCol ι) (k : ℝ) :
    N.Rt 0 D x (N.a * k) = N.a * k * N.V 0 D - N.V 0 (D.aug x k) := by
  rw [Numerics.Rt, Edges.aug_zero_zero, Numerics.aug, mul_div_cancel_left₀ _ N.a_pos.ne']

variable [N.Centered]

theorem V_reindex (D : QHerm ι) (e : κ ≃ ι) :
    N.V 0 (D.submatrix e) = N.V 0 D :=
  N.V_reindex 0 D e

theorem V_reindex_aug (D : QHerm ι) (e : κ ≃ ι) (x : QCol ι) (k : ℝ) :
    N.V 0 ((D.submatrix e).aug (x.submatrix e id) k) = N.V 0 (D.aug x k) := by
  rw [← V_reindex N (D.aug x k) (e.sumCongr (Equiv.refl Unit))]
  congr 1
  ext (i|i) (j|j) : 2 <;> rfl

theorem sat_reindex_aug (D : QHerm ι) (e : κ ≃ ι) (x : QCol ι) (k : ℝ) :
    Sat N ((D.submatrix e).aug (x.submatrix e id) k) ↔ Sat N (D.aug x k) := by
  simp only [sat_aug, V_reindex_aug, V_reindex]

theorem V_split (D : QHerm ι) (E : QHerm κ) :
    N.V 0 (D.block 0 E) = N.V 0 D * N.V 0 E := by
  simpa using N.V_join 0 0 D E

theorem V_scalar (k : ℝ) : N.V 0 (scalar k) = max 0 (N.a * k) := by
  simp [scalar_eq_diagonal, N.V_zero_diagonal]

theorem V_aug_zero (D : QHerm ι) {k : ℝ} (hk : 0 ≤ k) :
    N.V 0 (D.aug 0 k) = N.a * k * N.V 0 D := by
  rw [aug, V_split, V_scalar, max_eq_right (mul_nonneg N.a_pos.le hk), mul_comm]

theorem sat_zero (D : QHerm ι) {k : ℝ} (hk : 0 ≤ k) :
    Sat N (D.aug 0 k) := by
  refine (sat_aug N).mpr fun s hs => ?_
  rw [V_aug_zero N _ (add_nonneg hk hs), V_aug_zero N _ hk]
  ring

theorem secant_le (A : QHerm (ι ⊕ Unit)) {s : ℝ} (hs : 0 ≤ s) :
    N.V 0 (A + step s) - N.V 0 A ≤ N.a * s * N.V 0 (A.submatrix inl) := by
  obtain ⟨D, x, k, rfl⟩ := exists_aug A
  rw [aug_add_step]
  change _ ≤ N.a * s * N.V 0 D
  have h : (N.a : ℝ) * k ≤ N.a * (k + s) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) N.a_pos.le
  have hl := N.Rt_mono 0 D x h
  rw [Rt_zero_bg, Rt_zero_bg] at hl
  linarith only [hl]

theorem R_of_sat {D : QHerm ι} {x : QCol ι} {k : ℝ}
    (h : Sat N (D.aug x k)) :
    N.R 0 D x = N.a * k * N.V 0 D - N.V 0 (D.aug x k) := by
  refine tendsto_nhds_unique (N.Rt_tendsto 0 D x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (N.a * k)] with t ht
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, t = N.a * c :=
    ⟨_, (mul_div_cancel₀ _ N.a_pos.ne').symm⟩
  have hc : k ≤ c := le_of_mul_le_mul_left ht N.a_pos
  rw [Rt_zero_bg]
  have he := (sat_aug N).mp h (c - k) (sub_nonneg.mpr hc)
  rw [add_sub_cancel] at he
  linarith only [he]

omit [N.Centered] in
/-- To prove saturation on PD, it suffices to reach the endpoints
of segments starting with an isolated zero pivot and whose velocity
column has pivot entry 1. -/
theorem full_of_ray
    (h : ∀ (D : QHerm ι), D.PD → ∀ (u : QCol ι) (k : ℝ), 0 < k →
      Sat N (D.aug 0 0 + k • rankOne (append u 1))) :
    Full N ι := by
  intro A ha
  obtain ⟨D, x, k, rfl⟩ := exists_aug A
  obtain ⟨hk, hd⟩ := aug_pd_iff_right.mp ha
  have hs := h _ hd (k⁻¹ • x) _ hk
  rw [rankOne_append_one, ← aug_smul, ← aug_add, rankOne_smul, smul_smul,
    sq, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, sub_add_cancel,
    zero_add, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, mul_one, zero_add] at hs
  exact hs

theorem V_swap_leaf (D : QHerm ι) (y : QCol ι) (q : ℍ) (k t : ℝ) :
    N.V 0 ((D.aug y t).aug (append 0 (star q)) k) =
      N.V 0 ((D.aug 0 k).aug (append y q) t) := by
  let e := (Equiv.sumAssoc ι Unit Unit).trans (((Equiv.refl _).sumCongr
    (Equiv.sumComm _ _)).trans (Equiv.sumAssoc ..).symm)
  rw [← V_reindex N ((D.aug 0 k).aug (append y q) t) e]
  congr 1
  ext ((i|i)|i) ((j|j)|j) : 2 <;> first | rfl | simp [e, append]

/-- Insert an isolated index before the pivot. -/
theorem sat_insert (D : QHerm ι) (y : QCol ι) (t : ℝ)
    (h : Sat N (D.aug y t)) {k : ℝ} (hk : 0 ≤ k) :
    Sat N ((D.aug 0 k).aug (append y 0) t) := by
  refine (sat_aug N).mpr fun s hs => ?_
  have hh := (sat_aug N).mp h s hs
  rw [← V_swap_leaf, ← V_swap_leaf, star_zero,
    show append (0 : QCol ι) 0 = 0 by ext (i|i) u : 1 <;> rfl,
    V_aug_zero N _ hk, V_aug_zero N _ hk, V_aug_zero N _ hk,
    ← mul_sub, hh]
  ring

theorem V_split_pair (D : QHerm ι) (k : ℝ) (q : ℍ) (t : ℝ) :
    N.V 0 ((D.aug 0 k).aug (append 0 q) t) =
      N.V 0 D * N.V 0 ((scalar k).aug (QCol.ofFun (fun _ => q)) t) := by
  rw [← V_split, ← V_reindex N (D.block _ _) (Equiv.sumAssoc ι Unit Unit)]
  congr 1
  ext ((i|i)|i) ((j|j)|j) : 2 <;> rfl

theorem sat_split_pair (D : QHerm ι) (k : ℝ) (q : ℍ) (t : ℝ)
    (h : Sat N ((scalar k).aug (QCol.ofFun (fun _ => q)) t)) :
    Sat N ((D.aug 0 k).aug (append 0 q) t) := by
  refine (sat_aug N).mpr fun s hs => ?_
  rw [V_split_pair, V_split_pair, ← mul_sub, (sat_aug N).mp h s hs,
    show N.V 0 (D.aug 0 k) = _ from V_split N D (scalar k)]
  ring

def gap (A : QHerm (ι ⊕ Unit)) (s : ℝ) : ℝ :=
  N.a * s * N.V 0 (A.submatrix inl) - (N.V 0 (A + step s) - N.V 0 A)

/-- The expression for the left derivative of gap along a rank-one ray. -/
def rate (A : QHerm (ι ⊕ Unit)) (q : QCol (ι ⊕ Unit)) (s : ℝ) : ℝ :=
  N.a * s * N.R 0 (A.submatrix inl) (q.submatrix inl id) -
    (N.R 0 (A + step s) q - N.R 0 A q)

theorem gap_nonneg (A : QHerm (ι ⊕ Unit)) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ gap N A s :=
  sub_nonneg.mpr (secant_le N A hs)

theorem V_delete_final [DecidableEq ι] (A : QHerm (ι ⊕ Unit))
    (q : QCol (ι ⊕ Unit)) (t : ℝ) :
    let f := Subtype.val (p := fun j : ι ⊕ Unit => j ≠ inr ())
    N.V 0 (N.aug (A.submatrix f) (q.submatrix f id) t) =
      N.V 0 (N.aug (A.submatrix inl) (q.submatrix inl id) t) := by
  intro f
  let g : ι → {j : ι ⊕ Unit // j ≠ inr ()} := fun i => ⟨inl i, by simp⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => Sum.inl.inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨i|⟨⟩, hi⟩
    · exact ⟨i, rfl⟩
    · exact (hi rfl).elim
  exact (V_reindex_aug N _ (Equiv.ofBijective g hg) _ _).symm

theorem rate_le_delegate (A : QHerm (ι ⊕ Unit)) (q : QCol (ι ⊕ Unit))
    {k : ℝ} (hk : 0 ≤ k)
    (hd : Sat N ((A.submatrix inl).aug (q.submatrix inl id) k))
    {s : ℝ} (hs : 0 ≤ s) :
    rate N A q s ≤ N.a * k * gap N A s := by
  classical
  have ha := N.a_pos
  have haug : N.V 0 (N.aug (A.submatrix inl) (q.submatrix inl id) (N.a * k)) =
      N.a * k * N.V 0 (A.submatrix inl) - N.R 0 (A.submatrix inl) (q.submatrix inl id) := by
    rw [R_of_sat N hd, Numerics.aug, mul_div_cancel_left₀ _ ha.ne', sub_sub_cancel]
  unfold rate
  refine le_of_tendsto
    (tendsto_const_nhds.sub ((N.Rt_tendsto 0 _ q).sub (N.Rt_tendsto 0 _ q))) ?_
  filter_upwards [eventually_ge_atTop (N.a * k)] with T hT
  have hp := N.V_proj A q (inr ()) (mul_nonneg ha.le hs) (mul_nonneg ha.le hk) hT
  dsimp only at hp
  rw [V_delete_final, haug, mul_div_cancel_left₀ _ ha.ne', ← step_diagonal] at hp
  simp only [Numerics.Rt, Edges.aug_zero_zero, gap]
  linarith only [hp]

theorem V_binary_head (A : QHerm (Unit ⊕ Unit)) (hy : 0 < N.width A (inl ())) :
    N.V 0 (A.submatrix inl) = N.width A (inl ()) := by
  rw [eq_scalar (A.submatrix inl), V_scalar]
  exact max_eq_right hy.le

theorem rate_le_binary [N.TriSlot] (A : QHerm (Unit ⊕ Unit)) (q : QCol (Unit ⊕ Unit))
    (hy : 0 < N.width A (inl ())) (hx : 0 < N.width A (inr ()))
    {C : ℝ} (hc : N.R 0 (A.submatrix inl) (q.submatrix inl id) ≤ C * N.width A (inl ()))
    {s : ℝ} (hs : 0 ≤ s) :
    rate N A q s ≤ C * gap N A s := by
  let dy := N.width A (inl ())
  have hv := V_binary_head N A hy
  let Δ := N.V 0 (A + step s) - N.V 0 A
  have h : Δ * N.R 0 (A.submatrix inl) (q.submatrix inl id) ≤
      dy * (N.R 0 (A + step s) q - N.R 0 A q) := by
    refine le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (N.Rt_tendsto 0 _ _))
      (tendsto_const_nhds.mul ((N.Rt_tendsto 0 _ q).sub (N.Rt_tendsto 0 _ q))) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have hp := N.tri_slot A q hy hx (mul_nonneg N.a_pos.le hs) hT
    dsimp only at hp
    rw [mul_div_cancel_left₀ _ N.a_pos.ne', ← step_diagonal,
      div_mul_eq_mul_div, le_div_iff₀ hy] at hp
    simp only [Numerics.Rt, Edges.aug_zero_zero, hv, Δ, dy]
    linarith only [hp]
  apply le_of_mul_le_mul_left _ hy
  have hg := mul_le_mul_of_nonneg_left hc (gap_nonneg N A hs)
  dsimp only [Δ, dy] at h
  simp only [rate, gap, hv] at hg ⊢
  linarith only [h, hg]

end OAI.NumberTheory.BSD.C09.Rigid

namespace OAI.NumberTheory.BSD.C09.Rigid

theorem gronwall (g d : ℝ → ℝ) (C : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hc : Continuous g) (hg : g 0 = 0)
    (hd : ∀ t, HasDerivWithinAt g (d t) (Set.Iic t) t)
    (hle : ∀ t ∈ Set.Ioc 0 T, d t ≤ C * g t) :
    g T ≤ 0 := by
  by_contra! hp
  let f := fun t => Real.exp ((-C-1)*t) * g t
  have hfc : Continuous f := by fun_prop
  obtain ⟨t, ht, hm⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hfc.continuousOn
  have hft : 0 < f t :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hp) (hm (Set.right_mem_Icc.mpr hT))
  have hgt := pos_of_mul_pos_right hft (Real.exp_pos _).le
  have ht0 : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hgt.ne' hg)
  have hder := (((hasDerivAt_id' t).const_mul (-C-1)).exp).hasDerivWithinAt.fun_mul (hd t)
  rw [mul_one, hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hder
  have hs : ∀ᶠ y in 𝓝[<] t, 0 ≤ slope f t y := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with y hy
    rw [slope_def_field]
    refine div_nonneg_of_nonpos (sub_nonpos.mpr (hm ?_)) (sub_nonpos.mpr hy.2.le)
    exact ⟨hy.1.le, hy.2.le.trans ht.2⟩
  have hh := ge_of_tendsto hder hs
  have hneg : (-C-1) * g t + d t < 0 := by linarith only [hgt, hle t ⟨ht0, ht.2⟩]
  rw [mul_assoc, ← mul_add] at hh
  exact (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg).not_ge hh

open QHerm

variable {ι κ : Type} [Fintype ι] [Fintype κ] (N : Numerics) [N.Varies]

theorem gap_left (A : QHerm (ι ⊕ Unit)) (q : QCol (ι ⊕ Unit)) (s t : ℝ) :
    HasDerivWithinAt (fun r => gap N (A + r • rankOne q) s)
      (rate N (A + t • rankOne q) q s) (Set.Iic t) t := by
  unfold gap rate
  simp_rw [add_right_comm A _ (step s), submatrix_add, submatrix_smul, submatrix_rankOne]
  exact ((N.V_deriv 0 _ _ t).const_mul _).fun_sub
    ((N.V_deriv 0 _ _ t).fun_sub (N.V_deriv 0 _ _ t))

theorem R_width_affine (hf : Full N ι) (A : QHerm (ι ⊕ Unit)) (q : QCol (ι ⊕ Unit))
    (ha : A.PD) {s : ℝ} (hs : 0 ≤ s) :
    N.R 0 (A + step s) q - N.R 0 A q =
      N.a * s * N.R 0 (A.submatrix inl) (q.submatrix inl id) := by
  have hd := gap_left N A q s 0
  rw [zero_smul, add_zero] at hd
  symm
  apply sub_eq_zero.mp
  refine (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd ?_
  refine (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Iic
  have ht : Tendsto (fun r : ℝ => A + r • rankOne q) (𝓝[≤] 0) (𝓝 A) := by
    have h : Continuous (fun r : ℝ => A + r • rankOne q) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iic 0))
  filter_upwards [ht.eventually (isOpen_pd.mem_nhds ha)] with t ht
  exact sub_eq_zero.mpr (hf _ ht s hs).symm

variable [N.Centered]

theorem propagate {A : QHerm (ι ⊕ Unit)} (q : QCol (ι ⊕ Unit)) (C : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (h : Sat N A)
    (hle : ∀ t ∈ Set.Ioc 0 T, ∀ s : ℝ, 0 ≤ s →
      rate N (A + t • rankOne q) q s ≤ C * gap N (A + t • rankOne q) s) :
    Sat N (A + T • rankOne q) := by
  intro s hs
  symm
  apply sub_eq_zero.mp
  refine le_antisymm ?_ (gap_nonneg N _ hs)
  refine gronwall (fun t => gap N (A + t • rankOne q) s) _ C hT ?_ ?_
    (gap_left N A q s) (fun t ht => hle t ht s hs)
  · unfold gap
    exact ((N.V_continuous _).comp' (by fun_prop) |>.const_mul _).sub
      (((N.V_continuous _).comp' (by fun_prop)).sub ((N.V_continuous _).comp' (by fun_prop)))
  · simpa only [zero_smul, add_zero, gap, sub_eq_zero] using (h s hs).symm

theorem delegate {A : QHerm (ι ⊕ Unit)} (u : QCol ι) (v : ℍ)
    {T k : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k) (h : Sat N A)
    (hd : ∀ t : ℝ, 0 ≤ t →
      Sat N ((A.submatrix inl + t • rankOne u).aug u k)) :
    Sat N (A + T • rankOne (append u v)) := by
  refine propagate N _ (N.a * k) hT h fun t ht _ hs => rate_le_delegate N _ _ hk ?_ hs
  rw [submatrix_add, submatrix_smul, submatrix_rankOne,
    show (append u v).submatrix inl id = u from rfl]
  exact hd t ht.1.le

theorem binary [N.TriSlot] : Full N Unit := by
  refine full_of_ray N fun D hd u T hT => ?_
  let R := N.R 0 (D + T • rankOne u) u
  have w : 0 < N.width D () := mul_pos N.a_pos (hd.diag_pos ())
  refine propagate N _ (R / N.width D ()) hT.le (sat_zero N D le_rfl) ?_
  intro t ht s hs
  have hw : N.width D () ≤ N.width (D + t • rankOne u) () :=
    mul_le_mul_of_nonneg_left (diag_le (le_add_of_nonneg_right
      (smul_nonneg ht.1.le (rankOne_nonneg _))) ()) N.a_pos.le
  rw [rankOne_append_one, ← aug_smul, ← aug_add, mul_one, zero_add, zero_add]
  refine rate_le_binary N (aug (D + t • rankOne u) (t • u) t) _ (w.trans_le hw)
    (mul_pos N.a_pos ht.1) ?_ hs
  have hR : N.R 0 (D + t • rankOne u) u ≤ R :=
    N.R_mono 0 u (by gcongr; exact rankOne_nonneg _; exact ht.2)
  refine hR.trans ?_
  calc
    R = (R / N.width D ()) * N.width D () := (div_mul_cancel₀ _ w.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (div_nonneg (N.R_nonneg _ _ _) w.le)

/-- Saturated at some nonnegative probe diagonal, uniform given a PD lower bound. -/
def Large (x : QCol ι) : Prop :=
  ∀ B : QHerm ι, B.PD → ∃ k : ℝ, 0 ≤ k ∧ ∀ D : QHerm ι, B ≤ D → Sat N (D.aug x k)

omit [N.Varies] [N.Centered] in
theorem large_of_full (hf : Full N ι) (x : QCol ι) :
    Large N x := by
  classical
  intro B hb
  obtain ⟨k, hk⟩ := exists_gt (B⁻¹.eval x)
  obtain ⟨hk, hd⟩ := aug_pd_iff_right.mp (aug_pd_iff_left.mpr ⟨hb, hk⟩)
  exact ⟨k, hk.le, fun _ h => hf _ (aug_pd_iff_right.mpr
    ⟨hk, hd.mono (by gcongr)⟩)⟩

theorem full_of_large (hl : ∀ x : QCol ι, Large N x) :
    Full N ι := by
  refine full_of_ray N fun D hd u T hT => ?_
  obtain ⟨k, hk, h⟩ := hl u D hd
  refine delegate N _ _ hT.le hk (sat_zero N D le_rfl) fun t ht => ?_
  exact h (D + t • rankOne u)
    (le_add_of_nonneg_right (smul_nonneg ht (rankOne_nonneg _)))

omit [Fintype ι] in
theorem rankOne_leaf : rankOne (append (0 : QCol ι) 1) = aug 0 0 1 := by
  rw [rankOne_append_one, rankOne_zero]

theorem sat_leaf_swapped (hb : Full N Unit)
    (B : QHerm ι) (y : QCol ι) (t : ℝ) (hs : Sat N (B.aug y t))
    {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d) :
    Sat N ((B.aug 0 (d + δ⁻¹)).aug (append y 1) (t + δ)) := by
  let u := append (0 : QCol ι) 1
  obtain ⟨k, hk, h⟩ := large_of_full N hb (QCol.ofFun (fun _ => 1)) (scalar d) (scalar_pd.mpr hd)
  have del (r : ℝ) (hr : 0 ≤ r) : Sat N ((B.aug 0 d + r • rankOne u).aug u k) := by
    rw [show rankOne u = _ from rankOne_leaf, ← aug_smul, ← aug_add, smul_zero,
      smul_zero, mul_one, add_zero, add_zero]
    exact sat_split_pair N _ _ _ _ (h _ (scalar_le_scalar.mpr (le_add_of_nonneg_right hr)))
  have hsat := delegate N u δ (inv_pos.mpr hδ).le hk (sat_insert N B y t hs hd.le) del
  have hy : append y 0 + δ⁻¹ • (QCol.ofFun fun i => u i () * star (δ : ℍ)) = append y 1 := by
    ext (i|i) j : 1 <;>
      simp [u, append, ← Quaternion.coe_mul_eq_smul]
    exact inv_mul_cancel₀ (fun e => hδ.ne' (congrArg (fun q : ℍ => q.re) e))
  rw [rankOne_append, ← aug_smul, ← aug_add, hy,
    show rankOne u = _ from rankOne_leaf, ← aug_smul, ← aug_add, smul_zero, smul_zero,
    mul_one, add_zero, add_zero] at hsat
  simpa [abs_of_pos hδ, sq, ← mul_assoc, hδ.ne'] using hsat

theorem sat_leaf_transfer (hf : Full N ι)
    (B : QHerm ι) (y : QCol ι) (t : ℝ) (hd : (B.aug y t).PD) {k : ℝ} (hk : 0 < k)
    (hs : ∀ K : ℝ, k ≤ K → Sat N ((B.aug 0 K).aug (append y 1) t)) :
    Sat N ((B.aug y t).aug (append 0 1) k) := by
  classical
  have hb : B.PD := (aug_pd_iff_left.mp hd).1
  have hb' : (B.aug 0 k).PD := aug_pd_iff_right.mpr ⟨hk, by simpa⟩
  refine (sat_aug N).mpr fun s hs0 => ?_
  have swap := V_swap_leaf N B y 1
  rw [star_one] at swap
  rw [swap, swap]
  have hh := R_width_affine N hf _ (append y 1) hb' hs0
  rw [aug_add_step,
    show (B.aug 0 k).submatrix inl = B from rfl,
    show (append y 1).submatrix inl id = y from rfl,
    R_of_sat N (hf _ hd),
    R_of_sat N (hs k le_rfl),
    R_of_sat N (hs (k + s) (le_add_of_nonneg_right hs0)),
    V_aug_zero N _ hk.le, V_aug_zero N _ (add_nonneg hk.le hs0)] at hh
  linarith only [hh]

theorem exists_pd_sub {D : QHerm ι} (hd : D.PD) (E : QHerm ι) :
    ∃ δ : ℝ, 0 < δ ∧ (D - δ • E).PD := by
  have hc : Continuous (fun δ : ℝ => D - δ • E) := by fun_prop
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), (D - δ • E).PD :=
    (hc.tendsto 0) (isOpen_pd.mem_nhds (by simpa using hd))
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (h.and (he.filter_mono nhdsWithin_le_nhds)).exists

theorem large_leaf (hf : Full N ι) (hb : Full N Unit) :
    Large N (append (0 : QCol ι) 1) := by
  intro D₀ hd
  obtain ⟨δ, hδ, hd'⟩ := exists_pd_sub hd (aug 0 0 1)
  have hk : 0 < 1 + δ⁻¹ := by positivity
  refine ⟨_, hk.le, fun D h => ?_⟩
  obtain ⟨B, y, t, rfl⟩ := exists_aug D
  refine sat_leaf_transfer N hf B y t (hd.mono h) hk fun K hK => ?_
  have hpd := hd'.mono (sub_le_sub h le_rfl)
  rw [← aug_smul, ← aug_sub, smul_zero, smul_zero, mul_one, sub_zero, sub_zero] at hpd
  have hpos : 0 < K - δ⁻¹ := by linarith only [hK]
  simpa only [sub_add_cancel] using sat_leaf_swapped N hb B y _ (hf _ hpd) hδ hpos

omit [N.Varies] in
theorem large_zero : Large N (0 : QCol ι) :=
  fun _ _ => ⟨0, le_rfl, fun D _ => sat_zero N D le_rfl⟩

theorem large_linear {x u : QCol ι} (hx : Large N x) (hu : Large N u) (r : ℍ) :
    Large N (x + QCol.ofFun (fun i => u i () * r)) := by
  intro D₀ hd
  obtain ⟨δ, hδ, hd'⟩ := exists_pd_sub hd (rankOne u)
  obtain ⟨k, hk, hx⟩ := hx _ hd'
  obtain ⟨K, hK, hu⟩ := hu _ hd'
  let v := star (δ⁻¹ • r)
  refine ⟨k + δ * ‖v‖ ^ 2, by positivity, fun D h => ?_⟩
  have hstart := hx _ (sub_le_sub h le_rfl)
  have hdel (t : ℝ) (ht : 0 ≤ t) : Sat N ((D - δ • rankOne u + t • rankOne u).aug u K) :=
    hu _ (le_add_of_le_of_nonneg (sub_le_sub h le_rfl) (smul_nonneg ht (rankOne_nonneg _)))
  have he : δ • QCol.ofFun (fun i => u i () * star v) = QCol.ofFun (fun i => u i () * r) := by
    ext i j : 1
    simp [v, smul_smul, hδ.ne']
  have hsat := delegate N u v hδ.le hK hstart hdel
  rw [rankOne_append, ← aug_smul, ← aug_add, sub_add_cancel, he] at hsat
  exact hsat

omit [N.Varies] in
theorem large_reindex (x : QCol ι) (e : κ ≃ ι)
    (h : Large N (x.submatrix e id)) : Large N x := by
  intro B hb
  obtain ⟨k, hk, h⟩ := h _ (hb.submatrix e.injective)
  exact ⟨k, hk, fun D hd => (sat_reindex_aug N D e x k).mp (h _ (submatrix_le hd e))⟩

def dropEquiv [DecidableEq ι] (j : ι) : {i : ι // i ≠ j} ⊕ Unit ≃ ι :=
  (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe j)

variable [N.TriSlot]

theorem full : Full N ι := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
  classical
  let v := fun j : ι => QCol.ofFun (Pi.single j 1)
  have hv (j : ι) : Large N (v j) := by
    have hf : Full N {i : ι // i ≠ j} :=
      ih _ (by rw [← hn]; exact Fintype.card_subtype_lt (not_not.mpr rfl)) rfl
    apply large_reindex N _ (dropEquiv j)
    have e : (v j).submatrix (dropEquiv j) id = append 0 1 := by
      ext (i|i) r : 1
      · exact Pi.single_eq_of_ne i.property _
      · change (Pi.single j (1 : ℍ) : ι → ℍ) j = 1
        simp
    rw [e]
    exact large_leaf N hf (binary N)
  refine full_of_large N fun x => ?_
  let y := fun s : Finset ι => QCol.ofFun (fun i => if i ∈ s then x i () else 0)
  have hy (s : Finset ι) : Large N (y s) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show y ∅ = 0 by ext : 1; simp [y]]
      exact large_zero N
    | @insert j s hj hs =>
      have e : y (insert j s) = y s + QCol.ofFun (fun i => v j i () * x j ()) := by
        ext i r : 1
        by_cases h : i = j <;> simp [y, v, h, hj]
      rw [e]
      exact large_linear N hs (hv j) _
  have e : y Finset.univ = x := by ext : 1; simp [y]
  exact e ▸ hy Finset.univ

theorem sat_psd {A : QHerm (ι ⊕ Unit)} (ha : 0 ≤ A) : Sat N A := by
  classical
  intro s hs
  have hc : Tendsto (fun t : ℝ => A + t • 1) (𝓝[>] 0) (𝓝 A) := by
    have h : Continuous (fun t : ℝ => A + t • 1) := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₁ := (N.V_continuous 0).continuousAt.tendsto.comp hc
  have h₂ := (N.V_continuous 0).continuousAt.tendsto.comp (hc.add_const (step s))
  have h₃ := ((N.V_continuous 0).comp (continuous_submatrix inl)).continuousAt.tendsto.comp hc
  refine tendsto_nhds_unique_of_eventuallyEq (h₂.sub h₁) (h₃.const_mul (N.a * s)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact full N (A + t • 1) ((pd_one.smul ht).mono (le_add_of_nonneg_left ha)) s hs

omit [N.Varies] [N.TriSlot] in
theorem V_smul (D : QHerm ι) {r : ℝ} (hr : 0 < r) :
    N.V 0 (r • D) = r ^ Fintype.card ι * N.V 0 D := by
  have hw : ∀ _ : ι, 0 < Real.sqrt r := fun _ => Real.sqrt_pos.2 hr
  have e : r • D = D.weight (fun _ => Real.sqrt r) := by
    ext i j : 2
    rw [smul_m, Matrix.smul_apply, weight_apply, Real.mul_self_sqrt hr.le]
  rw [e, N.V_weight _ _ hw (fun _ _ _ => rfl)]
  simp [Real.sq_sqrt hr.le]

omit [N.TriSlot] in
theorem R_self (x : QCol ι) :
    N.R 0 (rankOne x) x = Fintype.card ι * N.V 0 (rankOne x) := by
  have hd := N.V_deriv 0 (rankOne x) x 0
  rw [zero_smul, add_zero] at hd
  refine (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd ?_
  have hp := (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow (Fintype.card ι)).mul_const
    (N.V 0 (rankOne x))
  simp only [add_zero, one_pow, mul_one] at hp
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ Set.self_mem_Iic
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 from by norm_num)] with t ht
  have hr : 0 < 1 + t := by linarith only [ht]
  simp only [Pi.pow_apply]
  rw [← V_smul N _ hr, add_smul, one_smul]

theorem V_attach (x : QCol ι) :
    N.V 0 (rankOne (append x 1)) =
      (N.a - (Fintype.card ι : ℝ)) * N.V 0 (rankOne x) := by
  have hs := sat_psd N (rankOne_nonneg (append x 1))
  rw [rankOne_append_one] at hs ⊢
  rw [sub_mul, ← R_self, R_of_sat N hs, mul_one, sub_sub_cancel]

theorem V_ones :
    N.V 0 (rankOne (QCol.ofFun (fun _ : ι => 1))) = N.a.descFactorial (Fintype.card ι) := by
  classical
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [show rankOne (QCol.ofFun (fun _ : ι => 1)) = diagonal 0 from
      ext (Matrix.ext (fun i => isEmptyElim i)), N.V_zero_diagonal]
    simp
  | succ n ih =>
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    let σ := {i : ι // i ≠ j}
    let e : σ ⊕ Unit ≃ ι := dropEquiv j
    have hs : Fintype.card σ = n := by simpa [hn] using Fintype.card_congr e
    rw [← V_reindex N _ e, submatrix_rankOne,
      show (QCol.ofFun (fun _ : ι => 1)).submatrix e id =
        append (QCol.ofFun (fun _ : σ => 1)) 1 by ext (i|i) j : 1 <;> rfl,
      V_attach, ih hs, hs, Nat.descFactorial_succ, Nat.cast_mul]
    rcases le_or_gt n N.a with h | h
    · rw [Nat.cast_sub h]
    · simp [Nat.descFactorial_of_lt h]

public theorem rigid : N.Rigid where
  V_zero_aug_affine := by
    intro ι _ D x t h s hs
    have h' := (sat_aug N).mp (sat_psd N h) (s / N.a) (div_nonneg hs N.a_pos.le)
    rw [mul_div_cancel₀ _ N.a_pos.ne', sub_eq_iff_eq_add', ← add_div] at h'
    exact h'
  V_zero_ones _ := V_ones N

end OAI.NumberTheory.BSD.C09.Rigid
