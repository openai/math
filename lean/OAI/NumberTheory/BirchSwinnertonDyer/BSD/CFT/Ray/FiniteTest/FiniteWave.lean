module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.Wave

/-!
# Local zeta integrals: finite places

In the ramified case we take the inverse multiplicative character
on the units. Detect support of its Fourier transform by additive
translation and unit rotation.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray
open MeasureTheory Filter Topology DVR
open scoped ComplexConjugate ENNReal
variable {K : Type} [Field K] [NumberField K] [Places K]

namespace FiniteTest
variable (m : Ray K) (v : FPlace K)
local notation "F" => v.Completion
local notation "j" => Place.finite v

open Classical in
private def f (x : F) : ℂ :=
  if m.Unr v then (O j : Set F).indicator (fun _ => 1) x
  else if h : ‖x‖ = 1 then
    conj (m.atV j (Units.mk0 x (norm_pos_iff.mp (h.symm ▸ zero_lt_one))))
  else 0

private lemma f_unr (h : m.Unr v) : f m v = (O j : Set F).indicator (fun _ => 1) :=
  funext fun _ => _root_.ite_eq_left h

private lemma f_unit (x : Fˣ) (hx : x ∈ U j) :
    f m v x = conj (m.atV j x) := by
  unfold f
  split
  · rename_i h
    rw [Set.indicator_of_mem hx.1,h x hx,map_one]
  rw [_root_.dite_eq_left ((U_finite v _).mp hx)]
  exact congrArg _ (congrArg _ (Units.ext rfl))

private lemma f_off (h : ¬ m.Unr v) (x : F) (hx : ‖x‖ ≠ 1) : f m v x = 0 := by
  simp [f,h,hx]

private lemma f_nonzero {x} (hx : f m v x ≠ 0) : ‖x‖ ≤ 1 := by
  contrapose! hx
  by_cases h : m.Unr v
  · rw [f_unr m v h, Set.indicator_of_notMem (show x ∉ O j from hx.not_ge)]
  · exact f_off _ _ h _ hx.ne'

private lemma norm_f (x) : ‖f m v x‖ ≤ 1 := by
  unfold f
  split
  · by_cases h : x ∈ (O j : Set F) <;> simp [Set.indicator,h]
  · split <;> simp [m.norm_at]

private lemma f_add (t : F) (ht : ‖t‖ ≤ ‖(π v:F)‖ ^ m.exponent v) (x : F) :
    f m v (x+t) = f m v x := by
  by_cases h : m.Unr v
  · rw [(m.exp_zero _).mpr h,pow_zero] at ht
    have e : x+t ∈ (O j : Set F) ↔ x ∈ (O j : Set F) :=
      (O j).add_mem_cancel_right (show t ∈ O j from ht)
    rw [f_unr m v h]
    by_cases k : x ∈ (O j : Set F)
    · rw [Set.indicator_of_mem k,Set.indicator_of_mem (e.mpr k)]
    · rw [Set.indicator_of_notMem k,Set.indicator_of_notMem (mt e.mp k)]
  have nz := mt (m.exp_zero _).mp h
  have s : dist (x+t) x < 1 :=
    (by simpa using ht : dist (x+t) x ≤ _).trans_lt
      (pow_lt_one₀ (norm_nonneg _) (pi_lt v) nz)
  by_cases k : ‖x‖ = 1
  · have l : ‖x+t‖ = 1 := (LocalFld.norm_eq_of_close F (by rwa [k])).trans k
    let a := Units.mk0 x (norm_pos_iff.mp (by rw [k]; exact zero_lt_one))
    let b := Units.mk0 (x+t) (norm_pos_iff.mp (by rw [l]; exact zero_lt_one))
    have ha : a ∈ U j := (U_finite v _).mpr k
    have hb : b ∈ U j := (U_finite v _).mpr l
    have e : m.atV j (b / a) = 1 := by
      refine (m.kills_iff v _).mpr le_rfl _ ((U j).div_mem hb ha) ?_
      rw [Units.val_div_eq_div_val, div_sub_one a.ne_zero,norm_div]
      change ‖x+t-x‖ / ‖x‖ ≤ _
      simpa [k]
    change f m v b = f m v a
    rw [f_unit m v b hb,f_unit m v a ha, ← div_mul_cancel b a,map_mul,e,one_mul]
  · have l : ‖x+t‖ ≠ 1 := fun e =>
      k ((LocalFld.norm_eq_of_close F (by rwa [dist_comm,e])).trans e)
    rw [f_off m v h _ k,f_off m v h _ l]

private lemma f_cont : Continuous (f m v) := by
  refine continuous_iff_continuousAt.mpr (fun x => tendsto_const_nhds.congr' ?_)
  filter_upwards [Metric.closedBall_mem_nhds x
    (pow_pos (norm_pos_iff.mpr (π v).ne_zero) (m.exponent v))] with y hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  exact (f_add m v _ hy x).symm.trans (by rw [add_sub_cancel])

private lemma f_mul (h : ¬ m.Unr v) (a : Fˣ) (ha : a ∈ U j) (x : F) :
    f m v (a*x) = conj (m.atV j a) * f m v x := by
  by_cases k : ‖x‖ = 1
  · lift x to Fˣ using isUnit_iff_ne_zero.mpr (by rintro rfl; simp at k)
    have hx := (U_finite v x).mpr k
    rw [← Units.val_mul, f_unit _ _ _ ((U j).mul_mem ha hx), f_unit _ _ _ hx,map_mul,map_mul]
  · rw [f_off _ _ h _ k,mul_zero,f_off _ _ h _ (by rwa [norm_mul,(U_finite v _).mp ha,one_mul])]

private lemma char_unit (a) : m.atV j a * conj (m.atV j a) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,m.norm_at]
  norm_num

section Fourier

variable [MeasurableSpace v.Completion] [BorelSpace v.Completion]
  (μ : Measure v.Completion) [μ.IsAddHaarMeasure]
  (D : Standard.Differentials K)

private def ft (y : F) := ∫ x, f m v x * Standard.ψ j (x*y) ∂μ

private lemma bound {y} (hy : ft m v μ y ≠ 0) :
    ‖(m.twist D j : F)*y‖ ≤ 1 := by
  let p := (π v : F) ^ m.exponent v
  change ‖(↑(D.d v * π v ^ m.exponent v) : F)*y‖ ≤ 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val,mul_assoc, ← D.iff]
  intro t ht
  apply mul_left_cancel₀ hy
  rw [mul_one]
  change ft m v μ y * Standard.ψ j (p * y * t) = _
  unfold ft
  rw [← integral_mul_const, ← integral_add_right_eq_self (fun x => f m v x * Standard.ψ j (x*y)) (p*t)]
  refine integral_congr_ae (.of_forall (fun x => ?_))
  have k : ‖p*t‖ ≤ ‖(π v:F)‖ ^ m.exponent v := by
    rw [norm_mul, ← norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  dsimp only
  rw [f_add m v _ k, mul_assoc, ← AddChar.map_add_eq_mul, show x*y+p*y*t=(x+p*t)*y by ring]

private lemma cov (h : ¬ m.Unr v) (y) (a : Fˣ) (ha : a ∈ U j) :
    ft m v μ (y*a) = m.atV j a * ft m v μ y := by
  have one : modAt j a = 1 := by
    rw [DVR.mod,(ord_zero _ _).mpr ha,neg_zero,zpow_zero]
  have t := integral_scale j μ a (fun x => f m v x * Standard.ψ j (x*y))
  rw [one,Complex.ofReal_one,inv_one,one_mul] at t
  unfold ft
  rw [← t, ← integral_const_mul]
  refine integral_congr_ae (.of_forall (fun x => ?_))
  dsimp only
  rw [f_mul m v h a ha, show x*(y*a)=↑a*x*y by ring,
    ←mul_assoc, ←mul_assoc,char_unit,one_mul]

omit [BorelSpace v.Completion] [μ.IsAddHaarMeasure] in
private lemma congr_ft (y z) (e : ‖(D.d v:F) * (z-y)‖ ≤ 1) :
    ft m v μ z = ft m v μ y := by
  refine integral_congr_ae (.of_forall (fun x => ?_))
  dsimp only
  by_cases h : f m v x = 0
  · simp [h]
  rw [show x*z=x*y+(z-y)*x by ring, AddChar.map_add_eq_mul,
    (D.iff v _).mpr e x (f_nonzero m v h),mul_one]

private lemma exact_bound (h : ¬ m.Unr v) {y} (hy : ft m v μ y ≠ 0) :
    ‖(m.twist D j:F)*y‖ = 1 := by
  by_contra ne
  have low := (bound m v μ D hy).lt_of_ne ne
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (mt (m.exp_zero _).mp h)
  suffices m.Kills v k by have := (m.kills_iff v k).mp this; omega
  intro a ha d
  apply mul_right_cancel₀ hy
  rw [one_mul, ← cov m v μ h y a ha]
  apply congr_ft m v μ D
  have small : ‖(m.twist D j:F)*y‖ ≤ ‖(π v:F)‖ := by
    simpa using (pi_succ v ((m.twist D j:F)*y) 1).mp (by simpa using low)
  change ‖(↑(D.d v * π v ^ m.exponent v) : F)*y‖ ≤ _ at small
  rw [Units.val_mul, Units.val_pow_eq_pow_val,hk,norm_mul,norm_mul,norm_pow,pow_succ] at small
  rw [← mul_sub_one,norm_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d
    (norm_nonneg _)) (norm_nonneg _)).trans ?_
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (π v).ne_zero)]
  linarith

private lemma fourier (one : μ (O j) = 1) :
    ∃ c : ℂ, (m.Unr v → c = 1) ∧
      ∀ y, ft m v μ y = c * conj (f m v ((m.twist D j:F)*y)) := by
  by_cases h : m.Unr v
  · refine ⟨1, fun _ => rfl, fun y => ?_⟩
    rw [one_mul,f_unr m v h]
    by_cases k : ‖(m.twist D j:F)*y‖ ≤ 1
    · rw [Set.indicator_of_mem (show _ ∈ O j from k),map_one]
      have t : m.twist D j = D.d v := by
        change D.d v * π v ^ m.exponent v = _
        rw [(m.exp_zero _).mpr h,pow_zero,mul_one]
      rw [congr_ft m v μ D 0 y (by rwa [sub_zero, ← t])]
      unfold ft
      simp only [mul_zero, AddChar.map_zero_eq_one,mul_one,f_unr m v h]
      rw [integral_indicator (show MeasurableSet (O j : Set F) from (show IsOpen (O j : Set F) from O_open j).measurableSet),setIntegral_const]
      simp [measureReal_def,one]
    · rw [Set.indicator_of_notMem (show _ ∉ O j from k), map_zero]
      exact not_ne_iff.mp (mt (bound m v μ D) k)
  refine ⟨ft m v μ (m.twist D j:F)⁻¹, fun e => (h e).elim, fun y => ?_⟩
  by_cases k : ‖(m.twist D j:F)*y‖ = 1
  · let a : Fˣ := Units.mk0 _ (norm_pos_iff.mp (k.symm ▸ zero_lt_one))
    have ha : a ∈ U j := (U_finite v a).mpr k
    change _ = _ * conj (f m v a)
    rw [f_unit _ _ _ ha,starRingEnd_self_apply,mul_comm, ← cov m v μ h _ a ha]
    exact congrArg _ (inv_mul_cancel_left₀ (m.twist D j).ne_zero y).symm
  · rw [f_off _ _ h _ k,map_zero,mul_zero]
    exact not_ne_iff.mp (mt (exact_bound m v μ D h) k)

end Fourier

section Mellin

private lemma on_shell (s : ℂ) (h : m.Unr v) (x : Fˣ) (n : ℕ) (e : ord v x = n) :
    m.melland j (f m v) s x = (m.atV j (π v) * (v.q:ℂ)^(-s))^n := by
  have xf : (x:F) ∈ O j := (ord_nonneg v x).mp (by rw [e]; exact Int.natCast_nonneg _)
  obtain ⟨u,hu,a⟩ := DVR.split v x
  have mx : m.atV j x = m.atV j (π v) ^ n := by
    rw [a,e,zpow_natCast,map_mul,map_pow,h u hu,mul_one]
  rw [melland,f_unr m v h,Set.indicator_of_mem xf,mul_one,weight,mx,
    DVR.mod,e,Real.log_zpow,mul_comm, mul_pow]
  have q : 0 < (v.q:ℝ) := by exact_mod_cast v.q_pos
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast q.ne'),
    ← Complex.ofReal_log q.le, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

private lemma shell_sum {X : Type} [MeasurableSpace X] (ν : Measure X)
    (g : X → ℂ) (r : ℂ) (hr : ‖r‖ < 1)
    (S : ℕ → Set X) (ms : ∀ n, MeasurableSet (S n)) (vol : ∀ n, ν (S n) = 1)
    (d : Pairwise (Function.onFun Disjoint S))
    (onS : ∀ n, Set.EqOn g (fun _ => r^n) (S n))
    (off : ∀ x ∉ ⋃ n, S n, g x = 0) :
    Integrable g ν ∧ ∫ x, g x ∂ν = (1 - r)⁻¹ := by
  have h : IntegrableOn g (⋃ n, S n) ν := by
    apply integrableOn_iUnion_of_summable_integral_norm
    · intro n
      exact IntegrableOn.congr_fun (integrableOn_const (by simp [vol])) (onS n).symm (ms n)
    refine (summable_geometric_of_lt_one (norm_nonneg _) hr).congr (fun n => ?_)
    rw [setIntegral_congr_fun (ms n) (g:=fun _ => ‖r^n‖)
      (fun _ h => congrArg norm (onS n h)),setIntegral_const]
    simp [measureReal_def, vol]
  refine ⟨h.integrable_of_forall_notMem_eq_zero off, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off,integral_iUnion ms d h,
    ← (hasSum_geometric_of_norm_lt_one hr).tsum_eq]
  refine tsum_congr (fun n => ?_)
  rw [setIntegral_congr_fun (ms n) (onS n),setIntegral_const]
  simp [measureReal_def, vol]

variable [MeasurableSpace v.Completionˣ] [BorelSpace v.Completionˣ]
    (ν : Measure v.Completionˣ) [ν.IsHaarMeasure]
    (one : ν (U (.finite v)) = 1)
include one

private lemma mellin (s : ℂ) (hs : 1 < s.re) :
    Integrable (fun x : Fˣ => m.melland j (f m v) s x) ν ∧
    ∫ x : Fˣ, m.melland j (f m v) s x ∂ν = m.factor j s := by
  by_cases h : m.Unr v
  · rw [factor,m.D_unr h]
    apply shell_sum _ _ _ _ (fun n => {x | ord v x = n})
    · exact fun _ => (measurableSet_singleton _).preimage (ord_loc v).continuous.measurable
    · intro n
      have e : {x | ord v x = (n:ℤ)} = (fun x => x * (π v ^ n)⁻¹) ⁻¹' (U j : Set Fˣ) := by
        ext x
        change ord v x = _ ↔ x * (π v ^ n)⁻¹ ∈ U j
        rw [← div_eq_mul_inv, ← ord_zero,ord_div,ord_pow,ord_pi,mul_one,sub_eq_zero]
      rw [e,measure_preimage_mul_right,one]
    · exact fun _ _ ne => Set.disjoint_left.mpr
        (fun _ a b => ne (Int.ofNat_inj.mp (Eq.trans (Eq.symm a) b)))
    · exact fun n x e => on_shell m v s h x n e
    · intro x hx
      have z : f m v x = 0 := by
        by_contra k
        obtain ⟨n,en⟩ := Int.eq_ofNat_of_zero_le ((ord_nonneg _ x).mpr (f_nonzero m v k))
        exact hx (Set.mem_iUnion.mpr ⟨n,en⟩)
      rw [melland,z,mul_zero]
    · have q : 1 < (v.q:ℝ) := by exact_mod_cast v.one_lt_q
      rw [norm_mul,m.norm_at,one_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg q (by linarith)
  · have e : (fun x : Fˣ => m.melland j (f m v) s x) =
        (U j : Set Fˣ).indicator (fun _ => (1:ℂ)) := by
      funext x
      by_cases k : x ∈ U j
      · rw [Set.indicator_of_mem k, melland,f_unit m v _ k,weight,DVR.mod,
          (ord_zero _ _).mpr k,neg_zero,zpow_zero,Real.log_one,Complex.ofReal_zero,
          mul_zero,Complex.exp_zero,one_mul,char_unit]
      · rw [Set.indicator_of_notMem k,melland,
          f_off _ _ h _ (mt (U_finite _ _).mpr k),mul_zero]
    have ms : MeasurableSet (U j : Set Fˣ) :=
      (show IsOpen (U j : Set Fˣ) from U_open j).measurableSet
    rw [e]
    refine ⟨(integrable_indicator_iff ms).mpr (integrableOn_const (by simp [one])),?_⟩
    rw [factor,m.D_ram h,integral_indicator ms,setIntegral_const]
    simp [measureReal_def,one]

private lemma abs (h : m.Unr v) (s : ℂ) (hs : 1 < s.re) :
    ∫ x : Fˣ, ‖m.melland j (f m v) s x‖ ∂ν = ‖(1:Ray K).factor j s.re‖ := by
  let g (x : Fˣ) := ‖m.melland j (f m v) s x‖
  have e : (fun x : Fˣ => (1:Ray K).melland j (f 1 v) s.re x) =
      (fun x => (g x : ℂ)) := by
    funext x
    unfold g
    rw [melland,melland,f_unr m v h,f_unr 1 v (fun _ _ => rfl)]
    by_cases k : (x:F) ∈ O j
    · rw [Set.indicator_of_mem k,mul_one,mul_one,weight,weight,
        show (1:Ray K).atV j x = 1 from rfl, mul_one,norm_mul,m.norm_at,mul_one]
      simp [Complex.norm_exp]
    · rw [Set.indicator_of_notMem k]; simp
  rw [← (mellin 1 v ν one s.re (by simpa)).2,e,integral_complex_ofReal,Complex.norm_real,
    Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
end Mellin

open TopologicalSpace

lemma exists_wave [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (D : Standard.Differentials K) : Nonempty (m.Wave D j) := by
  have ao : IsOpen (O j : Set F) := O_open j
  have uo : IsOpen (U j : Set Fˣ) := U_open j
  let μ := Measure.addHaarMeasure (G:=F)
    ⟨⟨_,O_compact v⟩,0, mem_interior_iff_mem_nhds.mpr (ao.mem_nhds (O j).zero_mem)⟩
  let ν := Measure.haarMeasure (G:=Fˣ)
    ⟨⟨_,U_compact v⟩,1, mem_interior_iff_mem_nhds.mpr (uo.mem_nhds (U j).one_mem)⟩
  have o : μ (O j) = 1 := Measure.addHaarMeasure_self
  have u : ν (U j) = 1 := Measure.haarMeasure_self
  obtain ⟨c,ec,ft⟩ := fourier m v μ D o
  refine ⟨{ f := f m v
            μ := μ, ν := ν
            scalar := c
            g := (O j : Set F).indicator (fun _ => 1)
            haar := TranslationHaar.of_measurable (fun g ↦ measurable_const_add g)
              (map_add_left_eq_self μ)
            haar' := TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g)
              (map_mul_left_eq_self ν)
            cont := f_cont m v
            int_g := (integrable_indicator_iff ao.measurableSet).mpr
              (integrableOn_const (by simp [o]))
            dom := ?_
            zero := ?_
            pos := ?_
            fourier := ft
            mellin := mellin m v ν u
            μ_reg := fun _ => o
            ν_reg := fun _ => u
            scalar_reg := ec
            f_reg := f_unr m v
            g_reg := fun h => (f_unr m v h).symm
            abs_reg := abs m v ν u }⟩
  · intro x y h
    by_cases k : f m v x = 0
    · rw [k,norm_zero]; exact norm_nonneg _
    have hy : y ∈ O j := by simpa using (O j).sub_mem (f_nonzero m v k) h
    rw [Set.indicator_of_mem hy,norm_one]
    exact norm_f _ _ _
  · intro h
    have k : m.Unr v := by
      intro x _
      change m.χ _ = _
      rw [h]
      rfl
    rw [f_unr m v k,Set.indicator_of_mem (O j).zero_mem]
  · intro n
    have k : m.Unr v := by
      by_contra h
      exact n (f_off m v h _ (by simp))
    change f m v 0 = 1 ∧ ∀ x : F, ∃ r : ℝ, 0 ≤ r ∧ f m v x = r
    rw [f_unr m v k]
    refine ⟨Set.indicator_of_mem (O j).zero_mem _,fun x => ?_⟩
    by_cases h : x ∈ O j
    · exact ⟨1,zero_le_one,by rw [Set.indicator_of_mem h,Complex.ofReal_one]⟩
    · exact ⟨0,le_rfl,by rw [Set.indicator_of_notMem h,Complex.ofReal_zero]⟩

end FiniteTest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray
