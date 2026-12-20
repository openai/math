module

public import OAI.NumberTheory.BSD.C02.Model.BoxFacts
public import OAI.NumberTheory.BSD.C02.Model.DLen
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Box
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.RingPrism

open Filter Set MeasureTheory RankCircuits
open scoped Topology Pointwise

variable {p : Nat.Primes} (P : RingPrism p)
variable {ι ι' : Type} {M : Type} [AddCommGroup M] [Module P.R M]

section Rounding

lemma mean_eq {f g : ℝ → ℝ} (e : ∀ t ∈ Ico (0:ℝ) 1, f t = g t) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, g t := by
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le zero_le_one]
  exact fun t h => e t ⟨h.1.le,h.2⟩

lemma mean_const (c : ℝ) : (∫ _ in (0:ℝ)..1, c) = c := by simp

lemma mean_shift (f : ℝ → ℝ) (a : ℝ) :
    (∫ t in (0:ℝ)..1, f (Int.fract (a + t))) = ∫ t in (0:ℝ)..1, f t := by
  have h : Function.Periodic (fun t => f (Int.fract t)) (1:ℝ) :=
    fun _ => congrArg f (Int.fract_add_one _)
  rw [intervalIntegral.integral_comp_add_left (fun t => f (Int.fract t)),
    add_zero, h.intervalIntegral_add_eq _ 0, zero_add]
  exact mean_eq fun _ ht => congrArg f (Int.fract_eq_self.mpr ht)

variable {s t x y : ℝ}

lemma rnd_mono (ts : t ≤ s) (xy : x ≤ y) : P.rnd t x ≤ P.rnd s y :=
  Nat.floor_mono (add_le_add (div_le_div_of_nonneg_right xy P.μ_pos.le) ts)

lemma rnd_of_nonpos (ht : t < 1) (h : x ≤ 0) : P.rnd t x = 0 :=
  Nat.floor_eq_zero.mpr (add_lt_of_nonpos_of_lt
    (div_nonpos_of_nonpos_of_nonneg h P.μ_pos.le) ht)

lemma rnd_posPart (ht : t < 1) (x) : P.rnd t x⁺ = P.rnd t x := by
  rcases le_total 0 x with h|h
  · rw [posPart_eq_self.mpr h]
  · rw [posPart_eq_zero.mpr h, P.rnd_of_nonpos ht le_rfl, P.rnd_of_nonpos ht h]

lemma rnd_steps (ht : t ∈ Ico (0:ℝ) 1) (n : ℕ) : P.rnd t (n * P.μ) = n := by
  rw [rnd, mul_div_cancel_right₀ _ P.μ_pos.ne', add_comm, Nat.floor_add_natCast ht.1,
    Nat.floor_eq_zero.mpr ht.2, zero_add]

lemma rnd_phase (t0 : 0 ≤ t) (x0 : 0 ≤ x) :
    (P.rnd t x : ℝ) = x/P.μ + t - Int.fract (x/P.μ + t) := by
  rw [Int.self_sub_fract, rnd, ← Int.natCast_floor_eq_floor
    (add_nonneg (div_nonneg x0 P.μ_pos.le) t0), Int.cast_natCast]

lemma int_rnd (x) : IntervalIntegrable (fun t => (P.rnd t x : ℝ)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => Nat.cast_le.mpr (P.rnd_mono h le_rfl)

lemma mean_rnd (x) :
    (∫ t in (0:ℝ)..1, (P.rnd t x : ℝ)) = x⁺ / P.μ := by
  let a := x⁺ / P.μ
  have ia : IntervalIntegrable (fun _ : ℝ => a) volume 0 1 := intervalIntegrable_const
  have ii : IntervalIntegrable (fun t => t) volume (0:ℝ) 1 := monotone_id.intervalIntegrable
  have e : (∫ t in (0:ℝ)..1, a+t-(P.rnd t x : ℝ)) = ∫ t in (0:ℝ)..1, t := by
    rw [← mean_shift (fun t => t) a]
    apply mean_eq
    intro t ht
    rw [← P.rnd_posPart ht.2, P.rnd_phase ht.1 (posPart_nonneg _), sub_sub_cancel]
  have i : IntervalIntegrable (fun t => a+t) volume (0:ℝ) 1 := ia.add ii
  rw [intervalIntegral.integral_sub i (P.int_rnd x), intervalIntegral.integral_add ia ii,
    mean_const] at e
  change _ = a
  cash

lemma int_steps (x) : IntervalIntegrable (fun t => P.rnd t x * P.μ) volume (0:ℝ) 1 :=
  (P.int_rnd x).mul_const _

lemma mean_steps (x) :
    (∫ t in (0:ℝ)..1, P.rnd t x * P.μ) = x⁺ := by
  rw [intervalIntegral.integral_mul_const, mean_rnd, div_mul_cancel₀ _ P.μ_pos.ne']

lemma rnd_stable (t x) : ∀ᶠ t' in 𝓝[≥] t, P.rnd t' x = P.rnd t x := by
  have h : ∀ᶠ t' in 𝓝 t, x/P.μ+t' < (P.rnd t x : ℝ)+1 :=
    (tendsto_const_nhds.add tendsto_id).eventually (gt_mem_nhds (Nat.lt_floor_add_one _))
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with t' e h
  exact le_antisymm (Nat.le_of_lt_succ
    ((Nat.floor_lt' (Nat.succ_ne_zero _)).mpr (by rwa [Nat.cast_succ]))) (P.rnd_mono e le_rfl)

end Rounding

/-! ## Kernels -/

section Grid

open RankCircuits.WPrism

variable {k l m n : ℕ}

lemma gridBox_pair : Bi (p.val : P.R) P.u :=
  bi_prime P.p_prime (.of_ne_zero P.p_prime.ne_zero)
    (.of_ne_zero P.u_prime.ne_zero) P.p_ndvd

lemma gridBox_box (k m) :
    P.gridBox k m = box ((p.val : P.R)^k) (P.u^m) := rfl

lemma gridBox_anti (h : k ≤ l) (g : m ≤ n) : P.gridBox l n ≤ P.gridBox k m :=
  box_mono (pow_dvd_pow _ h) (pow_dvd_pow _ g)

lemma gridBox_mem_p {x} (h : (p.val : P.R)^k ∣ x) : x ∈ P.gridBox k m :=
  box_of_dvd _ h

lemma gridBox_mem_u {x} (h : P.u^m ∣ x) : x ∈ P.gridBox k m :=
  box_of_dvd_right _ h

lemma gridBox_zero_k (m) : P.gridBox 0 m = ⊤ :=
  top_unique fun _ _ => P.gridBox_mem_p (by simp)

lemma gridBox_zero_n (k) : P.gridBox k 0 = ⊤ :=
  top_unique fun _ _ => P.gridBox_mem_u (by simp)

lemma gridBox_drop_p (k l m x) :
    (p.val : P.R)^l * x ∈ P.gridBox (l+k) m ↔ x ∈ P.gridBox k m := by
  rw [gridBox_box, pow_add, box_comm, (P.gridBox_pair.powers l m).symm.box_cancel, box_comm]
  rfl

lemma gridBox_drop_u (k m n x) :
    P.u^n * x ∈ P.gridBox k (n+m) ↔ x ∈ P.gridBox k m := by
  rw [gridBox_box, pow_add]
  exact (P.gridBox_pair.powers k n).box_cancel

end Grid

lemma rowKer_anti (r : ι → P.Row M) {m n} (h : m ≤ n) :
    P.rowKer r n ≤ P.rowKer r m :=
  fun _ x => P.mem_rowKer.mpr fun i => P.gridBox_anti le_rfl (h i) (P.mem_rowKer.mp x i)

lemma mem_snapKer {r : ι → P.Row M} {d t x} :
    x ∈ P.snapKer r d t ↔ ∀ i, (r i).y x ∈ P.gridBox (r i).k (P.rnd t (d i)) :=
  P.mem_rowKer

lemma snapKer_anti (r : ι → P.Row M) {d d'} (h : d ≤ d') (t) :
    P.snapKer r d' t ≤ P.snapKer r d t :=
  P.rowKer_anti _ fun i => P.rnd_mono le_rfl (h i)

lemma snapKer_posPart (r : ι → P.Row M) (d : ι → ℝ) {t} (ht : t < 1) :
    P.snapKer r (fun i => (d i)⁺) t = P.snapKer r d t := by
  unfold snapKer
  simp_rw [P.rnd_posPart ht]

lemma snapKer_top (r : ι → P.Row M) {d : ι → ℝ} (h : ∀ i, d i ≤ 0) {t} (ht : t < 1) :
    P.snapKer r d t = ⊤ := by
  refine top_unique fun x _ => P.mem_snapKer.mpr fun i => ?_
  rw [P.rnd_of_nonpos ht (h i), gridBox_zero_n]
  trivial

lemma snapKer_steps (r : ι → P.Row M) (n : ι → ℕ) {t} (ht : t ∈ Ico (0:ℝ) 1) :
    P.snapKer r (fun i => n i * P.μ) t = P.rowKer r n := by
  unfold snapKer
  simp_rw [P.rnd_steps ht]

lemma snapKer_elim (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d') (t) :
    P.snapKer (Sum.elim r r') (Sum.elim d d') t =
      P.snapKer r d t ⊓ P.snapKer r' d' t := by
  ext
  simp [mem_snapKer]

lemma snapKer_stable [Finite ι] (r : ι → P.Row M) (d t) :
    ∀ᶠ t' in 𝓝[≥] t, P.snapKer r d t' = P.snapKer r d t := by
  filter_upwards [eventually_all.mpr fun i => P.rnd_stable t (d i)] with t' ht
  unfold snapKer
  simp_rw [ht]

lemma col_congr_snap (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d')
    (h : ∀ t ∈ Ico (0:ℝ) 1, P.snapKer r d t = P.snapKer r' d' t) :
    P.col r d = P.col r' d' :=
  mean_eq (fun t ht => congrArg (P.dlen ⊤) (h t ht))

lemma col_posPart (r : ι → P.Row M) (d : ι → ℝ) :
    P.col r (fun i => (d i)⁺) = P.col r d :=
  P.col_congr_snap _ _ _ _ fun _ ht => P.snapKer_posPart _ _ ht.2

lemma col_zero_avg (r : ι → P.Row M) (d : ι → ℝ) (h : ∀ i, d i ≤ 0) :
    P.col r d = 0 := by
  refine Eq.trans ?_ (mean_const 0)
  apply mean_eq
  intro t ht
  rw [P.snapKer_top r h ht.2]
  exact P.dlen_of_le le_rfl

lemma col_nonneg_avg (r : ι → P.Row M) (d) : 0 ≤ P.col r d :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => P.dlen_nonneg ..)

variable [BoxFacts]

lemma dFin_gridBox (k n) : DFin ⊤ (P.gridBox k n) :=
  (P.dLen_gridBox ..).1

lemma dFin_test (r : P.Row M) (n) : DFin ⊤ (Submodule.comap r.y (P.gridBox r.k n)) := by
  rw [DFin.comap_right]
  exact (P.dFin_gridBox _ _).mono le_top le_rfl

section Finite

variable [Finite ι] [Finite ι']

lemma dFin_rowKer (r : ι → P.Row M) (n) : DFin ⊤ (P.rowKer r n) :=
  DFin.iInf fun i => P.dFin_test (r i) (n i)

lemma dFin_snapKer (r : ι → P.Row M) (d t) : DFin ⊤ (P.snapKer r d t) :=
  P.dFin_rowKer _ _

lemma col_discrete_avg (r : ι → P.Row M) (n : ι → ℕ) :
    P.DLen ⊤ (P.rowKer r n) (P.col r (fun i => n i * P.μ)) := by
  refine ⟨P.dFin_rowKer _ _, Eq.trans (mean_const _).symm ?_⟩
  exact mean_eq (fun _ ht => (congrArg _ (P.snapKer_steps r n ht)).symm)

lemma int_snapKer (r : ι → P.Row M) (d) :
    IntervalIntegrable (fun t => P.dlen ⊤ (P.snapKer r d t)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h =>
    P.dlen_mono (P.dFin_snapKer _ _ _) le_rfl (P.rowKer_anti _ fun _ => P.rnd_mono h le_rfl)

lemma col_le_of_snapKer_avg (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d')
    (h : ∀ t ∈ Ico (0:ℝ) 1, P.snapKer r' d' t ≤ P.snapKer r d t) :
    P.col r d ≤ P.col r' d' :=
  intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (P.int_snapKer ..) (P.int_snapKer ..)
    (fun t ht => P.dlen_mono (P.dFin_snapKer _ _ _) le_rfl (h t ⟨ht.1.le,ht.2⟩))

lemma col_le_elim_avg (r : ι → P.Row M) (d) (r' : ι' → P.Row M) (d') :
    P.col r d ≤ P.col (Sum.elim r r') (Sum.elim d d') :=
  P.col_le_of_snapKer_avg _ _ _ _ fun _ _ => by rw [snapKer_elim]; exact inf_le_left

lemma col_mono_avg (r : ι → P.Row M) (d d' : ι → ℝ)
    (h : ∀ i, (d i)⁺ ≤ (d' i)⁺) :
    P.col r d ≤ P.col r d' := by
  rw [← P.col_posPart r d, ← P.col_posPart r d']
  exact P.col_le_of_snapKer_avg _ _ _ _ fun t _ => P.snapKer_anti r h t

end Finite

/-! ## Lipschitz estimate -/

lemma dlen_grid_diff (k) {m n} (h : n ≤ m) :
    P.dlen (P.gridBox k n) (P.gridBox k m) = k * (m * P.μ - n * P.μ) := by
  have e := P.dlen_add (P.dFin_gridBox k m) le_top (P.gridBox_anti le_rfl h)
  rw [(P.dLen_gridBox ..).2, (P.dLen_gridBox ..).2] at e
  cash

section Lip

variable [Fintype ι] (r : ι → P.Row M)

lemma dlen_rows_diff {m n : ι → ℕ} (h : n ≤ m) :
    P.dlen ⊤ (P.rowKer r m) - P.dlen ⊤ (P.rowKer r n) ≤
      ∑ i, (r i).k * (m i * P.μ - n i * P.μ) := by
  rw [← P.dlen_add (P.dFin_rowKer _ _) le_top (P.rowKer_anti r h), add_sub_cancel_left]
  have fin (i) : DFin (P.rowKer r n) (Submodule.comap (r i).y (P.gridBox (r i).k (m i))) :=
    (P.dFin_test (r i) (m i)).mono le_top le_rfl
  refine (P.dlen_iInf_le fin).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [dlen_comap, ← P.dlen_grid_diff _ (h i)]
  exact P.dlen_mono ((P.dFin_gridBox _ _).mono le_top le_rfl)
    (Submodule.map_le_iff_le_comap.mpr (fun _ x => P.mem_rowKer.mp x i)) le_rfl

lemma col_sub_of_le {d d'} (h : d ≤ d') :
    P.col r d' - P.col r d ≤ ∑ i, (r i).k * ((d' i)⁺ - (d i)⁺) := by
  let f (i : ι) (t : ℝ) :=
    (r i).k * (P.rnd t (d' i) * P.μ - P.rnd t (d i) * P.μ)
  have hf (i) : IntervalIntegrable (f i) volume 0 1 :=
    ((P.int_steps _).sub (P.int_steps _)).const_mul _
  unfold col
  rw [← intervalIntegral.integral_sub (P.int_snapKer ..) (P.int_snapKer ..)]
  calc
    _ ≤ ∫ t in (0:ℝ)..1, ∑ i, f i t :=
      intervalIntegral.integral_mono_on zero_le_one
        ((P.int_snapKer r d').sub (P.int_snapKer r d)) (by
          simp_rw [← Finset.sum_apply]
          exact IntervalIntegrable.sum _ (fun i _ => hf i))
        (fun _ _ => P.dlen_rows_diff r (fun i => P.rnd_mono le_rfl (h i)))
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => hf i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold f
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (P.int_steps _) (P.int_steps _), mean_steps, mean_steps]

lemma col_sub_le_avg (d d' : ι → ℝ) :
    P.col r d - P.col r d' ≤ ∑ i, (r i).k * ((d i)⁺ - (d' i)⁺)⁺ := by
  have a := P.col_mono_avg r d (d ⊔ d') (fun i => sup_le_sup_right (le_sup_left) _)
  refine (sub_le_sub a le_rfl).trans ((P.col_sub_of_le r le_sup_right).trans ?_)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  change max (max (d i) (d' i)) 0 - max (d' i) 0 ≤ max (max (d i) 0 - max (d' i) 0) 0
  cash

lemma col_abs_sub_le_avg (d d' : ι → ℝ) :
    |P.col r d - P.col r d'| ≤ ∑ i, (r i).k * |d i - d' i| := by
  rw [abs_sub_le_iff]
  constructor
  · refine (P.col_sub_le_avg r d d').trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    change max (max (d i) 0 - max (d' i) 0) 0 ≤ _
    cash
  · refine (P.col_sub_le_avg r d' d).trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    change max (max (d' i) 0 - max (d i) 0) 0 ≤ _
    cash

end Lip

lemma col_continuous_avg [Finite ι] (r : ι → P.Row M) : Continuous (P.col r) := by
  let := Fintype.ofFinite ι
  let k : NNReal := ⟨∑ i, ((r i).k : ℝ), Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _⟩
  suffices h : LipschitzWith k (P.col r) from h.continuous
  refine .of_dist_le_mul fun d d' => ?_
  rw [Real.dist_eq, show (k : ℝ) = ∑ i, ((r i).k : ℝ) from rfl, Finset.sum_mul]
  exact (P.col_abs_sub_le_avg r d d').trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq]; exact dist_le_pi_dist ..) (Nat.cast_nonneg _))

lemma integrable_col_pos [Finite ι] (r : ι → P.Row M)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (d : Ω → ι → ℝ) (h : ∀ i, Integrable (fun t => (d t i)⁺) μ) :
    Integrable (fun t => P.col r (d t)) μ := by
  let := Fintype.ofFinite ι
  have bound : Integrable (fun t => ∑ i, (r i).k * |(d t i)⁺|) μ :=
    integrable_finsetSum _ fun i _ => (h i).abs.const_mul _
  simp_rw [← P.col_posPart r (d _)]
  refine bound.mono' ((P.col_continuous_avg r).comp_aestronglyMeasurable
    (AEMeasurable.of_eval (fun i => (h i).1.aemeasurable)).aestronglyMeasurable) ?_
  filter_upwards with t
  simpa only [Pi.zero_apply, sub_zero, P.col_zero_avg r 0 (fun _ => le_rfl), Real.norm_eq_abs]
    using P.col_abs_sub_le_avg r (fun i => (d t i)⁺) 0

/-! ## Shifting all rows -/

section
omit [BoxFacts]

lemma rnd_shift {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) (x) :
    P.rnd t (x+w) - P.rnd t w = P.rnd (Int.fract (w/P.μ+t)) x := by
  rw [rnd, ← Nat.floor_sub_natCast, P.rnd_phase ht hw, add_div, rnd]
  congr 1
  abel

lemma gridBox_sub_u (k m n x) :
    P.u^n * x ∈ P.gridBox k m ↔ x ∈ P.gridBox k (m-n) := by
  rcases le_total n m with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [gridBox_drop_u, Nat.add_sub_cancel_left]
  · rw [Nat.sub_eq_zero_of_le h, gridBox_zero_n]
    exact iff_of_true (P.gridBox_mem_u ((pow_dvd_pow _ h).trans (dvd_mul_right ..))) trivial

lemma dlen_map_rowKer (U : Submodule P.R M) (r : ι → P.Row M) (m) (n : ℕ) :
    P.dlen (P.u ^ n • U) (P.rowKer r m) = P.dlen U (P.rowKer r (fun i => m i - n)) := by
  let f := DistribSMul.toLinearMap P.R M (P.u ^ n)
  have e : (P.rowKer r m).comap f = P.rowKer r (fun i => m i - n) := by
    ext x
    change P.u ^ n • x ∈ P.rowKer r m ↔ _
    simp only [mem_rowKer, map_smul, smul_eq_mul, gridBox_sub_u]
  rw [← e, dlen_comap]
  rfl

end

lemma pSub_le_rowKer (r : ι → P.Row M) (m) {k} (hr : P.RowsBound r k) :
    P.pSub k ≤ P.rowKer r m := by
  intro x hx
  refine P.mem_rowKer.mpr fun i => ?_
  rw [gridBox_eq]
  exact P.pSub_le_liftSub (P.pSub_anti (hr i) (P.map_pSub_le _ ⟨x,hx,rfl⟩))

variable {X : Type}

lemma rowKer_unit_box (k n) :
    P.rowKer (P.unitRows k) (fun _ : X => n) = P.liftSub k n ⊤ := by
  ext
  rw [mem_rowKer, mem_liftSub_top]
  rfl

variable [Finite X]

lemma col_unitRows_avg (k : ℕ) (w : ℝ) :
    P.col (P.unitRows k) (fun _ : X => w) = (Nat.card X * (k : ℝ)) * w⁺ := by
  rw [← P.mean_steps w, ← intervalIntegral.integral_const_mul]
  apply mean_eq
  intro t _
  rw [snapKer, rowKer_unit_box, (P.dLen_liftSub_top ..).2]
  ring

lemma col_shift_avg [Finite ι]
    (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (hr : P.RowsBound r k)
    {w : ℝ} (hw : 0 ≤ w) :
    P.col (Sum.elim r (P.unitRows k))
        (Sum.elim (fun i => d i + w) (fun _ => w)) =
      P.col r d + (Nat.card X * (k : ℝ)) * w := by
  have c := P.col_unitRows_avg (X := X) k w
  rw [posPart_eq_self.mpr hw] at c
  rw [← c, ← sub_eq_iff_eq_add, col, col, col,
    ← intervalIntegral.integral_sub (P.int_snapKer ..) (P.int_snapKer ..),
    ← mean_shift (fun t => P.dlen ⊤ (P.snapKer r d t)) (w/P.μ)]
  apply mean_eq
  intro t ht
  rw [snapKer_elim, inf_comm, ← P.dlen_eq_inf (P.dFin_snapKer _ _ _) (P.dFin_snapKer _ _ _)]
  unfold snapKer
  rw [rowKer_unit_box, liftSub]
  let m (i) := P.rnd t (d i + w)
  have cap (V) : P.dlen (V ⊔ P.pSub k) (P.rowKer r m) = P.dlen V (P.rowKer r m) := by
    rw [← P.dlen_sup_left (V ⊔ _) _, sup_assoc,
      sup_eq_right.mpr (P.pSub_le_rowKer r m hr), dlen_sup_left]
  rw [cap, dlen_map_rowKer]
  unfold m
  simp_rw [P.rnd_shift hw ht.1]

lemma col_le_width_avg [Finite ι]
    (k : ℕ) (r : ι → P.Row (X → P.R)) (d : ι → ℝ) (hr : P.RowsBound r k)
    {w : ℝ} (hw : 0 ≤ w) (hd : ∀ i, d i ≤ w) :
    P.col r d ≤ (Nat.card X * (k : ℝ)) * w := by
  have c := P.col_shift_avg k r (fun i => d i - w) hr hw
  simp_rw [sub_add_cancel] at c
  rw [P.col_zero_avg r _ (fun i => sub_nonpos.mpr (hd i)), zero_add] at c
  rw [← c]
  exact P.col_le_elim_avg ..

/-! ## The G identity -/

variable (k : ℕ)
variable (r : ι → P.Row (X → P.R)) (d : ι → ℝ)
variable (r' : ι' → P.Row (X → P.R)) (d' : ι' → ℝ)

omit [BoxFacts] [Finite X] in
lemma col2_neg {w : ℝ} (hw : 0 ≤ w) :
    P.col2 k r d r' d' (-w) =
      P.col (Sum.elim r r') (Sum.elim d (fun i => d' i - w)) := by
  unfold col2
  apply P.col_congr_snap
  intro t ht
  rw [snapKer_elim, snapKer_elim, snapKer_top _ (P.unitRows k) (fun _ => neg_nonpos.mpr hw) ht.2,
    inf_top_eq, snapKer_elim]
  simp only [sub_eq_add_neg]

section
variable [Finite ι] [Finite ι']
variable (hr : P.RowsBound r k) (hr' : P.RowsBound r' k)

lemma col2_mono_avg : Monotone (P.col2 k r d r' d') := by
  intro v w h
  unfold col2
  apply P.col_mono_avg
  rintro (i|j|x)
  · exact le_rfl
  · exact sup_le_sup_right (add_le_add le_rfl h) _
  · exact sup_le_sup_right h _

include hr hr'

lemma col2_symm_pos {w : ℝ} (hw : 0 ≤ w) :
    P.col2 k r d r' d' w = P.col2 k r' d' r d (-w) + (Nat.card X * (k : ℝ)) * w := by
  have b : P.RowsBound (Sum.elim r' r) k := by
    rintro (i|i)
    · exact hr' i
    · exact hr i
  rw [P.col2_neg _ _ _ _ _ hw, ← P.col_shift_avg k (Sum.elim r' r) _ b hw]
  unfold col2
  apply P.col_congr_snap
  intro t _
  ext
  simp [mem_snapKer, and_assoc, and_left_comm]

lemma col2_symm_avg (w : ℝ) :
    P.col2 k r d r' d' w = P.col2 k r' d' r d (-w) + (Nat.card X * (k : ℝ)) * w := by
  rcases le_total 0 w with h|h
  · exact P.col2_symm_pos k r d r' d' hr hr' h
  · rw [P.col2_symm_pos k r' d' r d hr' hr (neg_nonneg.mpr h), neg_neg, mul_neg,
      add_assoc, neg_add_cancel, add_zero]

lemma colG_swap (w : ℝ) :
    P.colG k r d r' d' w = P.col2 k r' d' r d (-w) - P.col r' d' := by
  rw [colG, P.col2_symm_avg k r d r' d' hr hr' w]
  abel

lemma colG_nonneg_all (w : ℝ) : 0 ≤ P.colG k r d r' d' w := by
  rw [P.colG_swap k r d r' d' hr hr', col2, sub_nonneg]
  exact P.col_le_elim_avg ..

lemma colG_anti_all : Antitone (P.colG k r d r' d') := by
  intro v w h
  simp only [P.colG_swap k r d r' d' hr hr']
  exact sub_le_sub (P.col2_mono_avg _ _ _ _ _ (neg_le_neg h)) le_rfl

lemma colG_lip_avg (v w : ℝ) :
    |P.colG k r d r' d' w - P.colG k r d r' d' v| ≤ (Nat.card X * (k : ℝ)) * |w-v| := by
  wlog h : v ≤ w generalizing v w
  · rw [abs_sub_comm, abs_sub_comm w]
    exact this _ _ (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr (P.colG_anti_all k r d r' d' hr hr' h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  unfold colG
  cash [P.col2_mono_avg k r d r' d' h]

lemma colG_zero_avg {w : ℝ} (hw : 0 ≤ w) (hd : ∀ i, d i ≤ w) :
    P.colG k r d r' d' w = 0 := by
  rw [P.colG_swap k r d r' d' hr hr', P.col2_neg _ _ _ _ _ hw, sub_eq_zero]
  exact P.col_congr_snap _ _ _ _ fun _ ht => by
    rw [snapKer_elim, snapKer_top _ _ (fun i => sub_nonpos.mpr (hd i)) ht.2, inf_top_eq]

omit [Finite ι'] hr' in
lemma colG_self_avg {w : ℝ} (hw : 0 ≤ w) : P.colG k r d r d w = 0 := by
  rw [P.colG_swap k r d r d hr hr, P.col2_neg _ _ _ _ _ hw, sub_eq_zero]
  exact P.col_congr_snap _ _ _ _ fun t _ => by
    rw [snapKer_elim, inf_eq_left.mpr (P.snapKer_anti r (fun _ => sub_le_self _ hw) t)]

lemma colG_discrete_avg (n : ι → ℕ) (n' : ι' → ℕ) (m : ℕ) :
    P.DLen ((P.u ^ m) • P.rowKer r' n') (P.rowKer r n)
      (P.colG k r (fun i => n i * P.μ) r' (fun i => n' i * P.μ) (m * P.μ)) := by
  refine ⟨(P.dFin_rowKer r n).mono le_top le_rfl, ?_⟩
  rw [P.colG_swap k r _ r' _ hr hr', col2_neg _ _ _ _ _ _
    (mul_nonneg (Nat.cast_nonneg _) P.μ_pos.le), dlen_map_rowKer,
    P.dlen_eq_inf (P.dFin_rowKer _ _) (P.dFin_rowKer _ _), (P.col_discrete_avg r' n').2]
  congr 1
  symm
  refine Eq.trans ?_ (mean_const _)
  apply mean_eq
  intro t ht
  have e (i) : P.rnd t (n i * P.μ - m * P.μ) = n i - m := by
    rw [rnd, sub_div, mul_div_cancel_right₀ (m : ℝ) P.μ_pos.ne', sub_add_eq_add_sub,
      Nat.floor_sub_natCast, ← rnd, P.rnd_steps ht]
  rw [snapKer_elim, P.snapKer_steps _ _ ht, snapKer]
  simp_rw [e]

end

lemma colG_lip_rows_avg [Fintype ι] [Fintype ι']
    (g : ι → ℝ) (g' : ι' → ℝ) (w : ℝ) :
    |P.colG k r d r' d' w - P.colG k r g r' g' w| ≤
      (∑ i, (r i).k * |d i - g i|) + 2 * ∑ i, (r' i).k * |d' i - g' i| := by
  let := Fintype.ofFinite X
  have h : |P.col2 k r d r' d' w - P.col2 k r g r' g' w| ≤
      (∑ i, (r i).k * |d i - g i|) + ∑ i, (r' i).k * |d' i - g' i| := by
    refine (P.col_abs_sub_le_avg ..).trans ?_
    simp
  unfold colG
  cash [P.col_abs_sub_le_avg r' d' g']

end OAI.NumberTheory.BSD.C02.RingPrism
