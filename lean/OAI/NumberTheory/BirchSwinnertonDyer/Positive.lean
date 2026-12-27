module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Product
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import Mathlib.Data.Finset.Interval


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.EC
open P6.Three89.Split Complex Filter Topology Set
open BSDSpec.Taylor Page

variable (E : EC ℚ)

theorem page_L_lim : Tendsto (fun x : ℝ => E.page.L (1+x)) atTop (𝓝 1) := by
  refine E.eulerCompatible.good.tendsto_L_real.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [page_L, entireL_eq_L E (by simp; linarith)]
  exact congrArg E.euler.L (show (x:ℂ) = 1+x-1 by ring)

variable [HalfPlane]

theorem page_H_ray_ne {x : ℝ} (hx : 0 < x) : E.page.H x ≠ 0 := by
  have h := E.page_G_right (z:=(x:ℂ)) (by simpa)
  rw [Page.G] at h
  exact right_ne_zero_of_mul h

omit [HalfPlane] in
theorem page_A_pos : 0 < E.page.A := Apos E

omit [HalfPlane] in
private theorem lim_x : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atTop (𝓝 0) := by
  simpa using tendsto_inv_atTop_zero (𝕜:=ℝ) |>.ofReal

theorem page_ratio_lim :
    Tendsto (fun x : ℝ => E.page.H (x+1) / ((x+1)*E.page.H x))
      atTop (𝓝 E.page.A) := by
  have h₁ := E.page_L_lim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
  have h₂ := ((lim_x.const_add 1).pow E.page.r)
  have h := ((h₁.div E.page_L_lim one_ne_zero).const_mul (E.page.A:ℂ)).div h₂ (by simp)
  simp only [div_one, mul_one, add_zero, one_pow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hp : (x:ℂ)+1 ≠ 0 := by exact_mod_cast (show x+1 ≠ 0 by linarith)
  have ha := ofReal_ne_zero.mpr E.page_A_pos.ne'
  have gh := E.page_H_ray_ne hx
  have gn := Gamma_ne_zero_of_re_pos (s:=1+(x:ℂ)) (by simpa using (show 0 < 1+x by linarith))
  have hans : (E.page.A : ℂ)^(-(x:ℂ)) ≠ 0 := cpow_ne_zero_iff.mpr (.inl ha)
  simp only [Pi.div_apply, Function.comp_apply,id_eq,ofReal_add,ofReal_one,
    Page.L, add_sub_cancel_left, Page.u]
  rw [neg_add, cpow_add _ _ ha, cpow_neg (y:=1), cpow_one,
    ← add_assoc, Gamma_add_one _ (by rwa [add_comm]),
    show 1+(x:ℂ)⁻¹ = (x+1)/x by field_simp, div_pow]
  rw [add_comm (x:ℂ) 1] at *
  field_simp

omit [HalfPlane] in
private theorem atom_ratio (t : Half) :
    Tendsto (fun x : ℝ =>
      (1 + (x+1 : ℂ)^2 / ((t:ℝ):ℂ)^2) / (1 + (x:ℂ)^2 / ((t:ℝ):ℂ)^2)) atTop (𝓝 1) := by
  have h := (lim_x.const_mul (((t:ℝ):ℂ))).pow 2
  have h' := (h.add ((lim_x.const_add 1).pow 2)).div (h.add_const 1) (by simp)
  simp only [mul_zero, zero_pow (by decide:2≠0),zero_add,add_zero,one_pow,div_one] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have ht : 0 < (t:ℝ) := t.property
  have hn := ofReal_ne_zero.mpr hx.ne'
  have hu := ofReal_ne_zero.mpr ht.ne'
  simp only [Pi.div_apply]
  field_simp

theorem page_support_infinite : {t : Half | E.page.m t ≠ 0}.Infinite := by
  classical
  intro h
  have he (z : ℂ) : E.page.H z / E.page.B = E.hBlock h.toFinset z := by
    rw [← (E.page_product z).tprod_eq]
    refine tprod_eq_prod fun t ht => ?_
    simp only [Finite.mem_toFinset, _root_.Set.mem_ofPred_eq, not_ne_iff] at ht
    simp [ht]
  have hp : Tendsto (fun x : ℝ => E.page.H (x+1) / E.page.H x) atTop (𝓝 1) := by
    have hp := tendsto_finsetProd h.toFinset (fun t _ => (atom_ratio t).pow (E.page.m t))
    simp only [one_pow,Finset.prod_const_one, div_pow, Finset.prod_div_distrib] at hp
    refine hp.congr (fun x => ?_)
    change E.hBlock _ _ / E.hBlock _ _ = _
    rw [← he, ← he, div_div_div_cancel_right₀ (ofReal_ne_zero.mpr E.page_B_pos.ne')]
  have hq := hp.mul (lim_x.comp (tendsto_atTop_add_const_right _ 1 tendsto_id))
  rw [mul_zero] at hq
  refine ofReal_ne_zero.mpr E.page_A_pos.ne' (tendsto_nhds_unique E.page_ratio_lim
    (hq.congr (fun x => ?_)))
  simp only [Function.comp_apply,id_eq,ofReal_add,ofReal_one, div_eq_mul_inv, mul_inv]
  ring

theorem page_infinite : E.page.heights.Infinite := by
  exact ((E.page_support_infinite.image (injOn_of_injective Subtype.val_injective)).mono
    (by rintro _ ⟨t,h,rfl⟩; exact ⟨t.property,h⟩))

end BSD.Common.EC

namespace BSDSpec.Taylor.Page
open Filter Set

theorem heights_finite (P : Page) (hs : Summable fun t : Half => P.m t / (t:ℝ)^2)
    (T : ℝ) : (P.heights ∩ Iic T).Finite := by
  obtain ⟨R,hR,hRT⟩ : ∃ R : ℝ, 0 < R ∧ T ≤ R :=
    ⟨max T 1, zero_lt_one.trans_le (le_max_right _ _), le_max_left _ _⟩
  have h := hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (by positivity : 0 < 1/R^2))
  refine (h.image (Subtype.val : Half → ℝ)).subset ?_
  rintro t ⟨⟨ht,hm⟩,htT⟩
  refine ⟨⟨t,ht⟩, not_lt_of_ge (show 1/R^2 ≤ P.m t/t^2 from ?_), rfl⟩
  gcongr
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  · exact le_trans htT hRT

theorem has_least {s : Set ℝ} (hne : s.Nonempty)
    (h : ∀ T, (s ∩ Iic T).Finite) : ∃ t, IsLeast s t := by
  obtain ⟨T,hT⟩ := hne
  let t := sInf (s ∩ Iic T)
  obtain ⟨⟨ht,(htT : t ≤ T)⟩,hl⟩ := (h T).isCompact.isLeast_sInf ⟨T,hT,self_mem_Iic⟩
  refine ⟨t,ht, fun x hx => ?_⟩
  rcases le_total T x with h|h
  · exact htT.trans h
  exact hl ⟨hx,h⟩

end BSDSpec.Taylor.Page

namespace BSD.Common.EC
open Complex Filter Topology Set
open scoped ComplexOrder
open BSDSpec.Taylor Page

variable (E : EC ℚ) [HalfPlane]

theorem page_first : IsLeast E.page.heights E.page.first := by
  obtain ⟨t,ht⟩ := has_least E.page_infinite.nonempty (heights_finite _ E.page_summable)
  rwa [first, ht.csInf_eq]

theorem page_first_pos : 0 < E.page.first := E.page_first.1.1

end BSD.Common.EC

namespace BSDSpec.Taylor.Page
open Complex Filter Topology Set

/-! Some coefficient calculus. -/

variable {f g : ℂ → ℂ}

theorem tc_zero (f : ℂ → ℂ) : tc f 0 = f 0 := by simp [tc]

theorem tc_div_const (f : ℂ → ℂ) (c : ℂ) (n : ℕ) :
    tc (fun z => f z / c) n = tc f n / c := by
  rw [tc,tc,iteratedDeriv_div_const]
  ring

theorem tc_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc (fun z => f z + g z) n = tc f n + tc g n := by
  rw [tc,tc,tc,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem tc_shift (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    tc (fun z => z * f z) (n+1) = tc f n := by
  rw [show (fun z => z * f z) = id * f from rfl]
  rw [tc,tc,iteratedDeriv_mul contDiffAt_id hf.contDiffAt,
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_id, Nat.factorial_succ]
    have : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  · intro b _ hb; simp [iteratedDeriv_id,hb]

theorem tc_limit {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {s : Set ℂ}
    (hs : IsOpen s) (h0 : 0 ∈ s)
    (h : TendstoLocallyUniformlyOn F f l s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) s) (n : ℕ) :
    Tendsto (fun i => tc (F i) n) l (𝓝 (tc f n)) := by
  suffices TendstoLocallyUniformlyOn (fun i => iteratedDeriv n (F i))
      (iteratedDeriv n f) l s by
    exact (this.tendsto_at h0).div_const _
  induction n generalizing F f with
  | zero => simpa
  | succ n ih =>
    simp_rw [iteratedDeriv_succ']
    exact ih (h.deriv hd hs) (hd.mono fun i hi => hi.deriv hs)

end BSDSpec.Taylor.Page

namespace BSD.Common.EC
open Complex Filter Topology Set
open scoped ComplexOrder
open BSDSpec.Taylor Page

variable (E : EC ℚ)

private theorem step {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ n, 0 ≤ tc f (2*n)) (t : ℂ) (ht : 0 < t) (k : ℕ) :
    (∀ n, tc f (2*n) ≤ tc (fun z => (1 + z^2/t^2)^k * f z) (2*n)) ∧
      (k ≠ 0 → ∀ n, 0 < tc f (2*n) →
        0 < tc (fun z => (1 + z^2/t^2)^k * f z) (2*(n+1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g (z : ℂ) := (1 + z^2/t^2)^k * f z
    have hg : AnalyticAt ℂ g 0 :=
      ((analyticAt_const.fun_add ((analyticAt_id.fun_pow _).div_const)).fun_pow _).fun_mul hf
    have he (n : ℕ) :
        tc (fun z => (1 + z^2/t^2)^(k+1) * f z) (2*(n+1)) =
          tc g (2*(n+1)) + tc g (2*n)/t^2 := by
      have he : (fun z => (1 + z^2/t^2)^(k+1) * f z) =
          fun z => g z + z * (z * g z) / t^2 := by
        funext z; unfold g; ring
      have hid : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
      have hg' := hid.fun_mul hg
      rw [he, tc_add hg ((hid.fun_mul hg').div_const),
        tc_div_const, Nat.mul_add,Nat.mul_one, tc_shift hg',tc_shift hg]
    have hn n : 0 ≤ tc g (2*n) := (h n).trans (ih.1 n)
    constructor
    · rintro (_|n)
      · simp [tc_zero]
      rw [he]
      exact (ih.1 _).trans (le_add_of_nonneg_right (div_nonneg (hn n) (pow_nonneg ht.le _)))
    · intro _ n hp
      rw [he]
      exact add_pos_of_nonneg_of_pos (hn _) (div_pos (hp.trans_le (ih.1 _)) (pow_pos ht _))

variable [HalfPlane]

theorem page_H_positive (n : ℕ) :
    0 < tc E.page.H (2*n) := by
  classical
  let c s n := tc (E.hBlock s) (2*n)
  have hs s t (ht : t ∉ s) (h : ∀ n, 0 ≤ c s n) :
      (∀ n, c s n ≤ c (insert t s) n) ∧
      (E.page.m t ≠ 0 → ∀ n, 0 < c s n → 0 < c (insert t s) (n+1)) := by
    have he : E.hBlock (insert t s) = fun z =>
        (1 + z^2 / ((t:ℝ):ℂ)^2)^E.page.m t * E.hBlock s z :=
      funext fun z => Finset.prod_insert ht
    unfold c
    rw [he]
    exact step ((E.diff_hBlock s).analyticAt 0) h _ (zero_lt_real.mpr t.property) _
  have hp s : ∀ n, 0 ≤ c s n := by
    induction s using Finset.induction_on with
    | empty =>
      intro n
      unfold c hBlock
      cases n <;> simp [tc,iteratedDeriv_const]
    | insert t s ht ih => exact fun n => (ih n).trans ((hs s t ht ih).1 n)
  have hm : Monotone (fun s => c s n) :=
    Finset.monotone_iff_forall_le_insert.mpr fun s t ht => (hs s t ht (hp s)).1 n
  have hex (j) : ∃ s, 0 < c s j := by
    induction j with
    | zero => exact ⟨∅,by simp [c,tc_zero,hBlock]⟩
    | succ j ih =>
      obtain ⟨s,hj⟩ := ih
      obtain ⟨t,ht,hn⟩ := E.page_support_infinite.exists_notMem_finset s
      exact ⟨_, (hs s t hn (hp s)).2 ht j hj⟩
  obtain ⟨s, hs⟩ := hex n
  have hl := tc_limit isOpen_univ (mem_univ _)
    E.hBlock_limit (Eventually.of_forall fun s => (E.diff_hBlock s).differentiableOn) (2*n)
  rw [tc_div_const] at hl
  have he := hs.trans_le (ge_of_tendsto hl
    ((eventually_ge_atTop s).mono fun _ h => hm h))
  have hb := zero_lt_real.mpr E.page_B_pos
  simpa only [div_mul_cancel₀ _ hb.ne'] using mul_pos he hb

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
