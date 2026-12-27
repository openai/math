module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Entry
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-!
# Symbols to packets via twisted Eisenstein series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E GF
open UpperHalfPlane OnePoint Filter Topology
open scoped MatrixGroups LaurentSeries

variable {p : Nat.Primes} {m : ℕ} {U : Level}

namespace Eisen

open EisensteinSeries Matrix

private abbrev Row := Fin 2 → ℤ
private def cusp (v : Row) := GL2.cuspOf (-(v 1 : ℚ)) (v 0)

private def rows (γ : SL(2,ℤ)) : Row ≃ Row where
  toFun v := v ᵥ* γ.val
  invFun v := v ᵥ* γ⁻¹.val
  left_inv v := by
    beta_reduce
    rw [vecMul_vecMul]
    change v ᵥ* (γ * γ⁻¹).val = v
    simp
  right_inv v := by
    beta_reduce
    rw [vecMul_vecMul]
    change v ᵥ* (γ⁻¹ * γ).val = v
    simp

private theorem cusp_rows (γ : SL(2,ℤ)) {v} (hv : v ≠ 0) :
    (GQ.int γ)⁻¹ • cusp v = cusp (rows γ v) := by
  unfold cusp
  rw [GQ.smul_cuspOf, ← map_inv]
  · simp [rows, vecMul, dotProduct, Fin.sum_univ_two, SpecialLinearGroup.SL2_inv_expl]
    ring_nf
  · simp
    contrapose! hv
    funext i; fin_cases i
    · exact hv.2
    · exact hv.1

variable (x : Raw (PMod p)) (k : Khat) (a : OnePoint ℚ)

private def term (z : ℍ) (v : Row) : ℂ :=
  phase (x (includeG k) a (cusp v)) * eisSummand 12 v z

private theorem norm_term (z : ℍ) (v) :
    ‖term x k a z v‖ = ‖v 0 * (z : ℂ) + v 1‖ ^ (-12 : ℤ) := by
  rw [term,eisSummand,norm_mul,norm_phase,one_mul,norm_zpow]

private def sum (z : ℍ) := ∑' v, term x k a z v

private theorem change (γ : SL(2,ℤ)) (z : ℍ) :
    sum x (Khat.int γ * k) (GQ.int γ • a) (γ • z) =
    den γ z ^ (12 : ℤ) * sum x k a z := by
  rw [sum,sum,← tsum_mul_left,← (rows γ).tsum_eq (f := fun v => (_ ^ _) * _)]
  refine tsum_congr fun v => ?_
  rw [term,term,map_mul, ← rat_int, x.covariance, eisSummand_SL2_apply,den_eq]
  by_cases hv : v = 0
  · subst v
    norm_num [rows,eisSummand]
  rw [inv_smul_smul,cusp_rows _ hv, mul_left_comm]
  rfl

private theorem bound (A : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ b : Row → ℝ, Summable b ∧
      ∀ k a z, z ∈ verticalStrip A B → ∀ v, ‖term x k a z v‖ ≤ b v := by
  refine ⟨_, (summable_one_div_norm_rpow (k := 12) (by norm_num)).mul_left
    (r ⟨⟨A,B⟩,hB⟩ ^ (-12 : ℝ)), fun k a z hz v => ?_⟩
  rw [norm_term, ← Real.rpow_intCast]
  push_cast
  exact summand_bound_of_mem_verticalStrip (by norm_num) v hB hz

private theorem hol (z : ℍ) :
    AnalyticAt ℂ (sum x k a ∘ ofComplex) (z : ℂ) := by
  obtain ⟨A,hA⟩ := exists_gt |z.re|
  obtain ⟨B,hB,hB'⟩ := exists_between z.im_pos
  let S := {y : ℂ | |y.re| < A} ∩ {y | B < y.im}
  have ho : IsOpen S :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  obtain ⟨b,hb,H⟩ := bound x A hB
  have h := tendstoUniformlyOn_tsum (s := S) (f := fun v y => term x k a (ofComplex y) v) hb
    (fun v y hy => H _ _ _ (by
      rw [ofComplex_apply_of_im_pos (hB.trans hy.2)]
      exact ⟨le_of_lt hy.1,le_of_lt hy.2⟩) _)
  refine (h.tendstoLocallyUniformlyOn.differentiableOn (.of_forall ?_) ho).analyticAt
    (ho.mem_nhds ⟨hA,hB'⟩)
  exact fun _ => DifferentiableOn.fun_sum fun _ _ => .mul (differentiableOn_const _)
    ((eisSummand_extension_differentiableOn _ _).mono (fun _ hy => hB.trans hy.2))

private def axis (v : Row) : ℝ :=
  if v 0 = 0 then (v 1 : ℝ) ^ (-12 : ℤ) else 0

private theorem pos : 0 < ∑' v, axis v := by
  have ha v : 0 ≤ axis v := by
    unfold axis; split
    · norm_num; positivity
    · exact le_rfl
  have h := summable_norm_eisSummand (k := 12) (by decide) I
  refine (h.of_nonneg_of_le ha ?_).tsum_pos ha ![0,1] (by simp [axis])
  intro v
  by_cases hv : v 0 = 0
  · have eq : eisSummand 12 v I = (axis v : ℂ) := by simp [axis,hv,eisSummand]
    rw [eq,Complex.norm_real,Real.norm_of_nonneg (ha v)]
  · simp [axis,hv]

private theorem limit :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (sum x k a) atImInfty (𝓝 c) := by
  let d := phase (x (includeG k) a ∞)
  refine ⟨d * ↑(∑' v, axis v), mul_ne_zero (phase_ne_zero _) (by exact_mod_cast pos.ne'), ?_⟩
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  choose n hn using fun z : ℍ => ModularGroup_T_zpow_mem_verticalStrip z (Nat.zero_lt_one)
  simp only [Nat.cast_one, one_mul] at hn
  let γ (z) := ModularGroup.T ^ n z
  let F (z) := term x (Khat.int (γ z) * k) (GQ.int (γ z) • a) (γ z • z)
  have eq z : ∑' v, F z v = sum x k a z := by
    refine (change x k a (γ z) z).trans ?_
    simp [γ,den_apply,ModularGroup.coe_T_zpow]
  have hi : Tendsto im atImInfty atTop := tendsto_comap
  obtain ⟨b,hb,H⟩ := bound x 1 one_pos
  rw [← funext eq]
  apply tendsto_tsum_of_dominated_convergence hb _
    ((hi.eventually (eventually_ge_atTop 1)).mono fun z hz => H _ _ _
      (verticalStrip_anti_right _ hz (hn z)))
  intro v
  change Tendsto (fun z => F z v) _ _
  by_cases hv : v 0 = 0
  · refine tendsto_const_nhds.congr fun z => ?_
    have he : (GQ.int (γ z))⁻¹ • (∞ : OnePoint ℚ) = ∞ := by
      rw [inv_smul_eq_iff,eq_comm,GQ.smul_infty_eq,GQ.int_apply]
      simp [γ,ModularGroup.coe_T_zpow]
    unfold F term
    rw [map_mul, ← rat_int,x.covariance, inv_smul_smul]
    simp [cusp,hv,axis,eisSummand,d,he]
  rw [axis,_root_.ite_eq_right hv, Complex.ofReal_zero,mul_zero]
  let g (z) := ‖v 0 * ((γ z • z : ℍ) : ℂ) + v 1‖
  have hg : Tendsto g atImInfty atTop := by
    have hpos : 0 < |(v 0 : ℝ)| := by positivity
    apply tendsto_atTop_mono _ (hi.const_mul_atTop hpos)
    intro z
    refine (mul_le_mul_of_nonneg_left (hn z).2 hpos.le).trans ?_
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [γ,abs_mul,abs_of_pos (im_pos _)]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  unfold F; simp_rw [norm_term]
  simp_rw [zpow_neg,zpow_ofNat]
  exact ((tendsto_pow_atTop (n := 12) (by decide)).comp hg).inv_tendsto_atTop

private def sheet : Mer := Mer.ofHol _ (hol x k a) / delta

private theorem spec (z) : (sheet x k a).Spec z (sum x k a z / delta z) :=
  ((Mer.hol_ofHol _ _ z).spec).div (hol_delta z).spec (delta_nz z)

private theorem ratio (b) : sheet x k a =
    algebraMap ℂ Mer (phase (x (includeG k) a b)) * sheet x k b := by
  ext z
  rw [(spec x k a z).eq,
    ((Mer.Spec.scalar _).mul (spec x k b z)).eq,
    ← mul_div_assoc,sum,sum,← tsum_mul_left]
  congr 1
  exact tsum_congr fun v => by rw [term,term,← mul_assoc,← phase_add,x.cocycle]

private theorem covariant (γ : SL(2,ℤ)) :
    sheet x (Khat.int γ * k) (GQ.int γ • a) =
    Mer.slash (GQ.int γ)⁻¹ (sheet x k a) := by
  apply (Mer.slash (GQ.int γ)).injective
  rw [← Mer.slash_mul, inv_mul_cancel, Mer.slash_one]
  ext z
  rw [Mer.slash_int, (spec _ _ _ _).eq, (spec _ _ _ _).eq, change,
    wt_delta.slash_apply (fun _ => hol_delta) 1 γ z,
    mul_div_mul_left _ _ (zpow_ne_zero _ (den_nz γ z))]

private theorem fixed (hx : Fixed U x) (u : Khat) (hu : u ∈ U.compact) :
    sheet x (k * u) a = sheet x k a := by
  ext z
  rw [(spec _ _ _ _).eq, (spec _ _ _ _).eq]
  simp only [sum,term,map_mul,Raw.shift hx _ (h := includeG u) hu]

private def Rate (f : Mer) (d : ℕ) (i : ℤ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z => f z / qp d z ^ i) atImInfty (𝓝 c)

private theorem Rate.ne {f : Mer} {d i} (h : Rate f d i) : f ≠ 0 := by
  rintro rfl
  obtain ⟨c,hc,h⟩ := h
  simp only [Mer.zero_apply,zero_div] at h
  exact hc (tendsto_nhds_unique h tendsto_const_nhds)

private theorem Rate.le {f : Mer} {d i j} (h : Rate f d i) (h' : Rate f d j) (hd : 0 < d) :
    i ≤ j := by
  by_contra! lt
  obtain ⟨b,_,hb⟩ := h
  obtain ⟨c,n,hc⟩ := h'
  have hp := ((qp_lim hd).mono_right nhdsWithin_le_nhds).zpow₀ (i-j)
    (.inr (sub_nonneg.mpr lt.le))
  rw [zero_zpow _ (by omega)] at hp
  have h := hb.mul hp
  rw [mul_zero] at h
  refine n (tendsto_nhds_unique hc (h.congr fun z => ?_))
  rw [zpow_sub₀ (qp_ne _), ← mul_div_assoc,div_mul_cancel₀ _ (zpow_ne_zero _ (qp_ne _))]

private theorem Rate.order {f : Mer} {d i} {s} (h : Rate f d i) (hs : f.HasQ d s) :
    s.order = i :=
  have h' : Rate f d s.order :=
    ⟨_,by simpa using mt hs.zero_iff.mpr h.ne,hs.tendsto⟩
  le_antisymm (h'.le h hs.pos) (h.le h' hs.pos)

private theorem rate (m : ℕ) {d : ℕ} (hd : 0 < d) :
    Rate (sheet x k a ^ m) d (-(m * d : ℤ)) := by
  have : NeZero d := ⟨hd.ne'⟩
  have h := (q_delta.dilate d).tendsto
  rw [one_mul,(good_delta.dilate d).order,mul_one,(good_delta.dilate d).lead] at h
  obtain ⟨c,n,hc⟩ := limit x k a
  refine ⟨_,pow_ne_zero _ (div_ne_zero n one_ne_zero), ((hc.div h one_ne_zero).pow m).congr
    fun z => ?_⟩
  simp only [Pi.div_apply]
  rw [((spec _ _ _ _).pow m).eq, div_div_eq_mul_div, mul_div_right_comm,
    zpow_neg, div_inv_eq_mul,mul_comm (m : ℤ),zpow_mul,zpow_natCast _ m,mul_pow]

end Eisen

structure Sharp (m : ℕ) (f : E U) : Prop where
  hol (k : Khat) : (eval (includeG k) f).Hol
  cusp (k : Khat) {d : ℕ} (w : Width U (includeG k) d) :
    (w.series f).order = -(m * d : ℤ)

lemma Sharp.small {f : E U} (h : Sharp m f) : Small m f :=
  ⟨h.hol, fun k _ w => (h.cusp k w).ge⟩

open Eisen

lemma eisen (hm : Power p m) {x : Raw (PMod p)} (hx : Fixed U x) (hk : m • x = 0) :
    ∃ y : Kummer m U, Links x y ∧ ∃ f, y.Rep f ∧ Sharp m f := by
  have ne k a := (rate x k a m Nat.zero_lt_one).ne
  have eq k a b : sheet x k a ^ m = sheet x k b ^ m := by
    rw [ratio _ _ _ b,mul_pow, ← map_pow, ← phase_nsmul, ← Raw.smul_apply,hk]
    simp
  obtain ⟨f,hf⟩ := from_compact (U := U) (fun k => sheet x k ∞ ^ m)
    (fun γ k => by rw [eq _ _ (GQ.int γ • ∞),covariant,map_pow])
    (fun k u h => by rw [Eisen.fixed _ _ _ hx _ h])
    (fun k => by
      obtain ⟨_,_,h⟩ := rate x k ∞ m Nat.zero_lt_one
      exact Mer.growth_of_limit Nat.zero_lt_one h)
  have u : IsUnit f := isUnit_iff.mpr fun k h => ne k ∞ (by
    rw [← hf,readAt_def,h,map_zero])
  obtain ⟨x',v,s,e⟩ := stem_compact hm u (sheet x)
    (fun _ _ _ => covariant ..)
    (fun _ _ h _ => Eisen.fixed _ _ _ hx _ h)
    (fun k a => by rw [hf,eq k a ∞])
  have same : x = x' := same_symbol fun k a b => by
    rw [s.reads,eq_div_iff (s.nonzero _ _),e,e]
    exact (ratio ..).symm
  subst x'
  have r : Kum.Rep (Kum.unit m u.unit) f := (Kum.rep_iff u.unit).mpr rfl
  refine ⟨_, ⟨f,r,v,s⟩, f,r, ?_, ?_⟩
  · intro k
    change (readAt _ _).Hol
    rw [hf]
    exact fun z => (spec _ _ _ _).reg.pow m
  · intro k d w
    exact Rate.order (by rw [← readAt_def,hf]; exact rate _ _ _ _ w.pos) (w.hasQ f)

lemma Links.sharp (hm : Power p m) {x : Raw (PMod p)} {y : Kummer m U} (h : Links x y) :
    ∃ f, y.Rep f ∧ Sharp m f := by
  obtain ⟨z,r,e⟩ := eisen hm h.fixed h.killed
  rwa [h.unique r hm.pos]

/-! ### Cleanness at a marked level

Compare an arbitrary Laurent point with once-around expansions
(at an upstairs point, or at the cusp), using orbit integrality.
-/

open HahnSeries

lemma order_inv' (s : ℂ⸨X⸩) : (s⁻¹).order = -s.order := by
  rcases eq_or_ne s 0 with rfl|h
  · simp
  rw [eq_neg_iff_add_eq_zero, ← order_mul (inv_ne_zero h) h, inv_mul_cancel₀ h,order_one]

lemma order_zpower (s : ℂ⸨X⸩) (n : ℤ) : (s ^ n).order = n * s.order := by
  cases n with
  | ofNat n => simp
  | negSucc n => rw [zpow_negSucc,order_inv',order_pow_mul,←neg_mul]; rfl

lemma orderTop' {s : ℂ⸨X⸩} (h : s ≠ 0) : s.orderTop = s.order := by
  rw [orderTop_of_ne_zero h,order_of_ne h]

namespace Probe

private def localRing : ValuationSubring ℂ⸨X⸩ where
  carrier := {x | 0 ≤ x.orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' h k := by
    simp only [_root_.Set.mem_ofPred_eq] at *
    exact (le_min h k).trans min_orderTop_le_orderTop_add
  neg_mem' h := by simpa using h
  mul_mem' h k := by
    simp only [_root_.Set.mem_ofPred_eq,orderTop_mul]
    exact add_nonneg h k
  mem_or_inv_mem' x := by
    change 0 ≤ x.orderTop ∨ 0 ≤ (x⁻¹).orderTop
    rw [zero_le_orderTop_iff,zero_le_orderTop_iff,order_inv',neg_nonneg]
    exact le_total ..

private lemma mem_local {s : ℂ⸨X⸩} : s ∈ localRing ↔ 0 ≤ s.order :=
  zero_le_orderTop_iff

private abbrev C := algebraMap ℂ ℂ⸨X⸩

private lemma ct {a : ℂ} (h : a ≠ 0) : (C a).orderTop = 0 := by
  rw [orderTop' ((map_ne_zero C).mpr h),order_c]
  rfl

private lemma cancel {s : ℂ⸨X⸩} (h : s.orderTop = 0) :
    0 < (s - C s.leadingCoeff).orderTop := by
  have hn : s ≠ 0 := by rintro rfl; simp at h
  exact le_orderTop_of_leadingCoeff_eq (g := 0) h (ct (leadingCoeff_ne_zero.mpr hn))
    (lead_c _).symm

private lemma negative {s : ℂ⸨X⸩} (h : s.orderTop < 0) (a) :
    (s - C a).orderTop = s.orderTop :=
  orderTop_sub (h.trans_le (zero_le_orderTop_iff.mpr (order_c _).ge))

private lemma positive {s : ℂ⸨X⸩} (h : 0 < s.orderTop) {a} (ha : a ≠ 0) :
    (s - C a).orderTop = 0 := by
  rw [← neg_sub,orderTop_neg,orderTop_sub ((ct ha).trans_lt h),ct ha]

private def Center (s : ℂ⸨X⸩) : Option ℂ → Prop
| none => s.orderTop < 0
| .some a => 0 < (s - C a).orderTop

private lemma exists_center (s) : ∃ a, Center s a := by
  rcases lt_trichotomy s.orderTop 0 with h|h|h
  · exact ⟨none,h⟩
  · exact ⟨.some _,cancel h⟩
  · exact ⟨.some 0,by simpa [Center]⟩

private def weight : Option ℂ → ℂ → ℤ
| none, _ => -1
| .some a, b => if a = b then 1 else 0

private lemma normalize {s : ℂ⸨X⸩} (n : ∀ a, s - C a ≠ 0)
    {c} (h : Center s c) :
    ∃ i : ℤ, 0 < i ∧ ∀ a, (s - C a).order = weight c a * i := by
  cases c with
  | none =>
    have sn : s ≠ 0 := by simpa using n 0
    refine ⟨-s.order,neg_pos.mpr ?_,fun a => ?_⟩
    · rwa [← WithTop.coe_lt_coe,←orderTop' sn]
    · rw [weight,neg_one_mul,neg_neg, ← WithTop.coe_eq_coe, ← orderTop' (n _),
          ← orderTop' sn]
      exact negative h _
  | some c =>
    refine ⟨(s - C c).order, (zero_lt_orderTop_iff (n _)).mp h, fun a => ?_⟩
    rw [weight]
    split
    · subst c; rw [one_mul]
    · rename_i ne
      rw [zero_mul, ← WithTop.coe_eq_coe, ← orderTop' (n _)]
      have e := positive h (sub_ne_zero.mpr (Ne.symm ne))
      rwa [map_sub,sub_sub_sub_cancel_right] at e

private lemma j_unit (U : Level) (a : ℂ) :
    IsUnit (j U - algebraMap ℂ _ a) := by
  refine isUnit_iff.mpr fun k => ?_
  rw [map_sub,eval_j,AlgHom.commutes,sub_ne_zero]
  exact fun e => F.transcendental_j (e ▸ isAlgebraic_algebraMap a)

private abbrev Point (U) := E U →ₐ[ℂ] ℂ⸨X⸩

private lemma avoids (v : Point U) (a) : v (j U) - C a ≠ 0 := by
  simpa [C] using ((j_unit U a).map v).ne_zero

private lemma val_recip (v : Point U) (x) :
    v (recip x) = (v x)⁻¹ :=
  map_recip v.toRingHom x

private lemma same_base {v w : Point ⊤} {c}
    (hv : Center (v (j ⊤)) c) (hw : Center (w (j ⊤)) c)
    (y) (h : w y ∈ localRing) : v y ∈ localRing := by
  obtain ⟨i,hi,im⟩ := normalize (avoids v) hv
  obtain ⟨l,hl,lm⟩ := normalize (avoids w) hw
  have e (x) : (v x = 0 ↔ w x = 0) ∧ (v x).order * l = (w x).order * i := by
    induction x using top_induction with
    | const a =>
      rw [AlgHom.commutes,AlgHom.commutes,order_c]
      simp
    | lin a =>
      rw [map_sub,map_sub,AlgHom.commutes,AlgHom.commutes]
      refine ⟨iff_of_false (avoids v a) (avoids w a), ?_⟩
      rw [im,lm,mul_right_comm]
    | mul x y hx hy =>
      rw [map_mul,map_mul]
      constructor
      · simp [hx.1,hy.1]
      · by_cases h : v x = 0
        · simp [h,hx.1.mp h]
        by_cases k : v y = 0
        · simp [k,hy.1.mp k]
        rw [order_mul h k, order_mul (hx.1.not.mp h) (hy.1.not.mp k),
            add_mul, add_mul, hx.2,hy.2]
    | inv x hx =>
      rw [val_recip,val_recip,order_inv',order_inv']
      simp [hx.1,hx.2]
  rw [mem_local] at *
  exact nonneg_of_mul_nonneg_left ((e y).2.symm ▸ mul_nonneg h hi.le) hl

private def deeper {U W : Level} (d : W ≤ U) (norm : (⊤ : Level).sub ≤ Subgroup.normalizer W.sub)
    (k : Khat) := shift (includeG k) (shift_smaller d (norm (by simp)))

private lemma all {W} (d : W ≤ U) (norm : (⊤ : Level).sub ≤ Subgroup.normalizer W.sub)
    {v : Point U} {w : Point W} {c}
    (hv : Center (v (j U)) c) (hw : Center (w (j W)) c)
    {x} (h : ∀ k, 0 ≤ (w (deeper d norm k x)).order) :
    0 ≤ (v x).order := by
  obtain ⟨_,r,hr⟩ := U.reps ⊤
  rw [← mem_local]
  refine via_conjugates le_top le_top hr (fun i => shift_smaller d (norm (hr.mem i)))
    (localRing.toSubring.comap w.toRingHom) v.toRingHom localRing
    (same_base (v := v.comp (pull le_top)) (w := w.comp (pull le_top))
      (by simpa [pull_j]) (by simpa [pull_j]))
    ?_
  intro i
  obtain ⟨k,e⟩ := (⊤ : Level).le_range (hr.mem i)
  have eq (a) : shift (r i) a x = deeper d norm k x := ext' (by simp [deeper,e])
  rw [eq]
  exact mem_local.mpr (h k)

private structure Compare (v : Point U) (w : Khat → Point U) : Prop where
  unit {x} : (∀ k, w k x ≠ 0) → IsUnit x
  integral {x} : (∀ k, 0 ≤ (w k x).order) → 0 ≤ (v x).order

private lemma unit_tag {v w} (h : Compare (U := U) v w)
    {x} (hx : IsUnit x) (hv : (v x).order = 0) :
    ∃ k, (w k x).order = 0 := by
  let c := (v x).leadingCoeff
  have n := (hx.map v).ne_zero
  have cn : c ≠ 0 := leadingCoeff_ne_zero.mpr n
  have hp := cancel (s := v x) (by rw [orderTop' n,hv]; rfl)
  by_contra! hn
  let y := x - algebraMap ℂ _ c
  have hy k : (w k y).orderTop ≤ 0 := by
    have : (w k x).orderTop ≠ 0 := by
      simpa [orderTop' (hx.map (w k)).ne_zero] using hn k
    rw [show w k y = w k x - C c by simp [y,C]]
    rcases lt_or_gt_of_ne this with hk|hk
    · rw [negative hk]; exact hk.le
    · exact (positive hk cn).le
  have n k : w k y ≠ 0 := by
    intro e; simpa [e] using hy k
  have pos : 0 < (v y).order := (zero_lt_orderTop_iff ((h.unit n).map v).ne_zero).mp (by
    simpa [y,c,C] using hp)
  have nn : 0 ≤ (v (recip y)).order := h.integral fun k => by
    rw [val_recip,order_inv',neg_nonneg]
    simpa [orderTop' (n k)] using hy k
  rw [val_recip,order_inv'] at nn
  omega

private lemma ratio {v w} (h : Compare (U := U) v w)
    {x y} (hx : IsUnit x) (hy : IsUnit y) :
    ∃ k, (v x).order * (w k y).order = (v y).order * (w k x).order := by
  set i := (v x).order
  set l := (v y).order
  let z := hx.unit ^ l * hy.unit ^ (-i)
  have hz (u : Point U) : (u z).order = l * (u x).order - i * (u y).order := by
    have eq : u z = u x ^ l * u y ^ (-i) := by
      change (Units.map u.toMonoidHom z).val = _
      simp only [z,map_mul,map_zpow,Units.val_mul, Units.val_zpow_eq_zpow_val]
      rfl
    rw [eq, order_mul (zpow_ne_zero _ (hx.map u).ne_zero)
      (zpow_ne_zero _ (hy.map u).ne_zero), order_zpower, order_zpower, neg_mul]
    rfl
  obtain ⟨k,hk⟩ := unit_tag h z.isUnit (by rw [hz]; exact sub_eq_zero.mpr (mul_comm ..))
  rw [hz,sub_eq_zero] at hk
  exact ⟨k,hk.symm⟩

private lemma cusp_case {v : Point U} (hv : Center (v (j U)) none)
    {f} (u : IsUnit f) (hf : Sharp m f) :
    (m : ℤ) ∣ (v f).order := by
  obtain ⟨N,n,d⟩ := U.exists_principal_le
  have : NeZero N := ⟨n⟩
  let W := Level.principal N
  have ord {V : Level} {k} (a : Width V (includeG k) N) :
      (a.series (j V)).order = -N := by
    rw [a.series_j,(F.good_j.dilate N).order,mul_neg_one]
  let b := Width.principal (U := W) le_rfl 1
  have hw : Center (b.series (j W)) none := by
    have t := (show IsUnit (j W) by simpa using j_unit W 0)
    unfold Center
    rw [orderTop' (t.map b.series).ne_zero, ord b]
    exact WithTop.coe_lt_coe.mpr (by omega)
  let a := Width.principal d
  have h : Compare v (fun k => (a k).series) :=
    ⟨fun H => isUnit_iff.mpr fun k => mt ((a k).series_zero _).mpr (H k),
     fun H => all (W := W) d W.top_le_normalizer hv hw fun k => by
       simpa [Width.series_eq,deeper] using H k⟩
  obtain ⟨k,e⟩ := ratio h u (show IsUnit (j U) by simpa using j_unit U 0)
  rw [ord, hf.cusp, ← mul_neg, ← mul_assoc] at e
  rw [mul_right_cancel₀ (by simpa) e]
  exact dvd_mul_left ..

private def upstairs (z : ℍ) (k : Khat) : Point U :=
  (Mer.expansion z).comp (readAt (includeG k))

private lemma compared {v : Point U} {z : ℍ}
    (hv : Center (v (j U)) (.some (F.j.mer z))) :
    Compare v (upstairs z) := by
  obtain ⟨N,n,d⟩ := U.exists_principal_le
  have : NeZero N := ⟨n⟩
  let W := Level.principal N
  have hw : Center (upstairs z 1 (j W)) (.some (F.j.mer z)) := by
    unfold Center
    have t := (F.hol_j z).spec.sub (Mer.Spec.scalar (F.j.mer z))
    rw [sub_self] at t
    rw [upstairs,AlgHom.comp_apply,readAt_def,eval_j]
    have o := (Mer.reg_iff _ _).mp t.reg
    have n := mt (Mer.ne_zero_iff _ _).mpr (not_not_intro t.eq)
    simpa [C] using lt_of_le_of_ne o (Ne.symm n)
  refine ⟨fun {x} h => isUnit_iff.mpr (fun k e => h k ?_),
    fun h => all (W := W) d W.top_le_normalizer hv hw (fun k => ?_)⟩
  · simp [upstairs,readAt_def,e]
  · simpa [upstairs,readAt_def,deeper] using h k

private lemma uniformizer (marked : Marked U) (z : ℍ) :
    ∃ x : E U, ∀ k, (upstairs z k x).orderTop = 1 := by
  obtain ⟨N,n,d⟩ := marked
  have : NeZero N := ⟨by omega⟩
  obtain ⟨f,h,e⟩ := F.uniformizer N n (F.j.mer z)
  obtain ⟨x,-,hx⟩ := realize h
  refine ⟨pull d x, fun k => ?_⟩
  obtain ⟨γ,hγ⟩ := hx k
  rw [upstairs,AlgHom.comp_apply,readAt_def,eval_pull,hγ]
  exact e z rfl _

private lemma finite_case {v : Point U} {a} (hv : Center (v (j U)) (.some a))
    (marked : Marked U)
    {f} (u : IsUnit f) {x : Raw (PMod p)} {g} (hg : Stem m f x g) :
    (m : ℤ) ∣ (v f).order := by
  obtain ⟨z,rfl⟩ := F.j_surjective a
  obtain ⟨y,hy⟩ := uniformizer marked z
  have c := compared hv
  have n k : upstairs z k y ≠ 0 := by
    intro e; simpa [e] using hy k
  obtain ⟨k,hk⟩ := ratio c u (c.unit n)
  have oy : (upstairs z k y).order = 1 := WithTop.coe_eq_coe.mp (by rw [←orderTop' (n _),hy]; rfl)
  rw [oy,mul_one] at hk
  rw [hk,upstairs,AlgHom.comp_apply,← hg.root _ ∞,map_pow,order_pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right ..) _

end Probe

open Probe

lemma clean_of_links (hm : Power p m) (hU : Marked U)
    {x : Raw (PMod p)} {y : Kummer m U} (h : Links x y) : y.Clean ℂ := by
  obtain ⟨f,r,hf⟩ := h.sharp hm
  obtain ⟨g,hg⟩ := h.rep hm.pos r
  intro v
  rw [(r.map v).wind_zero]
  obtain ⟨_|a,hv⟩ := exists_center (v (j U))
  · exact cusp_case hv r.isUnit hf
  · exact finite_case hv hU r.isUnit hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
