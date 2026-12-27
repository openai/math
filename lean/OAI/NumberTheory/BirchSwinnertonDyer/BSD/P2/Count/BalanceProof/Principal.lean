module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAbsolute
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.ClassNumber


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count.BalanceProof

open Filter Pole NumberField

variable {F : Level} {p q : Pole}

lemma valid_growth (a : F) : (growth a).Valid F :=
  ⟨isPin_growth _, growth_atLevel a⟩

private lemma bal_zero : Balance 0 F 1 where
  nonzero _ := one_ne_zero
  mem _ := one_mem _
  error := ⟨0, Valid.zero, le_rfl, by simp⟩
  finite := by simp

private def Bal (F : Level) (p : Pole) : Prop := ∃ a, Balance p F a

private lemma bal_add (vp : p.Valid F) (vq : q.Valid F)
    (hp : Bal F p) (hq : Bal F q)
    (h : ∀ w : FPlace F, p.down F (.finite w) = 0 ∨ q.down F (.finite w) = 0) :
    Bal F (p + q) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  refine ⟨fun k => a k * b k, ?_, ?_, ?_, ?_⟩
  · exact fun _ => mul_ne_zero (ha.nonzero _) (hb.nonzero _)
  · exact fun _ => mul_mem (ha.mem _) (hb.mem _)
  · obtain ⟨c, vc, pc, hac⟩ := ha.error
    obtain ⟨d, vd, pd, hbd⟩ := hb.error
    refine ⟨_, vc.add vd, add_nonneg pc pd, fun k => ?_⟩
    rw [growth_mul (ha.nonzero _) (hb.nonzero _), smul_add, add_sub_add_comm]
    exact (abs_add_le ..).trans (add_le_add (hac k) (hbd k))
  · intro k v hv
    obtain ⟨w, hw⟩ := AbsPlace.finite_of_not_isArch hv F
    specialize h w
    rw [← hw, vp.2.down_res, vq.2.down_res] at h
    rw [map_mul, add_apply]
    rcases h with e | e
    · rw [le_antisymm ((ha.finite k v hv).1 e.le) ((ha.finite k v hv).2 e.ge), e,
          one_mul, zero_add]
      exact hb.finite k v hv
    · rw [le_antisymm ((hb.finite k v hv).1 e.le) ((hb.finite k v hv).2 e.ge), e,
          mul_one, add_zero]
      exact ha.finite k v hv

private lemma bal_principal (a : F) (ha : a ≠ 0) (r : ℝ) :
    Bal F (r • growth a) := by
  let f (k : ℕ) := ⌊k * r⌋
  have hn (k) : (a : Qbar) ^ f k ≠ 0 := zpow_ne_zero _ (by simpa using ha)
  refine ⟨_, hn, fun k => (a ^ f k).property, ?_, ?_⟩
  · refine ⟨|growth a|, (valid_growth a).sup (valid_growth a).neg, abs_nonneg _, fun k => ?_⟩
    rw [growth_zpow, ← Int.cast_smul_eq_zsmul ℝ, abs_sub_comm, smul_smul, ← sub_smul]
    intro x
    rw [abs_apply, abs_apply, Pole.smul_apply, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le
  · intro k v _
    have hs := v.abs.pos_iff.mpr (hn k)
    rw [← Real.log_nonpos_iff hs.le, ← Real.log_nonneg_iff hs, ← growth_inl,
      growth_zpow, ← Int.cast_smul_eq_zsmul ℝ, Pole.smul_apply, Pole.smul_apply]
    have hp (hr : 0 ≤ r) : 0 ≤ (f k : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg k) hr)
    have hn (hr : r ≤ 0) : (f k : ℝ) ≤ 0 := by
      exact_mod_cast Int.floor_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hr)
    simp only [mul_nonpos_iff, mul_nonneg_iff]
    constructor <;> exact Or.imp (And.imp_left hp) (And.imp_left hn)

open NumberField.Units dirichletUnitTheorem

private def archProj (F : Level) : Pole →ₗ[ℝ] logSpace F where
  toFun p w := w.1.mult * p.down F (.infinite (IPlace.equivInfinite.symm w.1))
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp; ring

private lemma archProj_unit (u : (𝓞 F)ˣ) :
    archProj F (growth (u : F)) = logEmbedding F (Additive.ofMul u) := by
  ext w
  simp only [archProj, LinearMap.coe_mk, AddHom.coe_mk, logEmbedding_component, down_growth]
  change _ * Real.log ‖algebraMap F (IPlace.Completion _) (u : F)‖ = _
  rw [IPlace.norm_eq, IPlace.toInfinite, Equiv.apply_symm_apply]

private lemma down_unit (u : (𝓞 F)ˣ) (w : FPlace F) :
    (growth (u : F)).down F (.finite w) = 0 := by
  rw [down_growth]
  change Real.log (w.abs (u : F)) = 0
  have h := le_antisymm (w.abs_le_one u) (calc
    1 = w.abs (u⁻¹ : (𝓞 F)ˣ) * w.abs u := by rw [← map_mul]; simp
    _ ≤ w.abs u := mul_le_of_le_one_left (w.abs.nonneg _) (w.abs_le_one _))
  rw [h, Real.log_one]

private lemma bal_archProj (x : logSpace F) :
    ∀ c : ℝ, ∃ p : Pole, p.Valid F ∧ p.width = 0 ∧ Bal F p ∧
      (∀ w : FPlace F, p.down F (.finite w) = 0) ∧ archProj F p = c • x := by
  have hx : x ∈ Submodule.span ℝ (unitLattice F : Set (logSpace F)) := by
    rw [unitLattice_span_eq_top]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, _, rfl⟩ := hx
    intro c
    exact ⟨_, (valid_growth (u.toMul : F)).smul c, by simp, bal_principal _ (by simp) c,
      fun w => by rw [down_smul, down_unit, mul_zero], by rw [map_smul, archProj_unit]; rfl⟩
  | zero => exact fun c => ⟨0, Valid.zero, by simp, ⟨_, bal_zero⟩, by simp⟩
  | add x y _ _ ih jh =>
    intro c
    obtain ⟨p, hp, wp, bp, fp, ep⟩ := ih c
    obtain ⟨q, hq, wq, bq, fq, eq⟩ := jh c
    exact ⟨_, hp.add hq, by simp [wp,wq],
      bal_add hp hq bp bq (fun _ => Or.inl (fp _)),
      by simp [fp,fq], by rw [map_add, ep, eq, smul_add]⟩
  | smul a x _ ih =>
    intro c
    rw [smul_smul]
    exact ih _

lemma le_of_down (hp : p.Valid F) (hq : q.Valid F)
    (h : ∀ v, p.down F v ≤ q.down F v) : p ≤ q := by
  rintro (v|v)
  · simpa [hp.2.down_res,hq.2.down_res] using h (v.res F)
  · rw [hp.1 v,hq.1 v]

private lemma le_of_archProj (hp : p.Valid F) (hq : q.Valid F)
    (h : ∀ w : FPlace F, p.down F (.finite w) ≤ q.down F (.finite w))
    (he : archProj F p = archProj F q)
    (h₀ : p.down F (.infinite (IPlace.equivInfinite.symm w₀)) ≤
          q.down F (.infinite (IPlace.equivInfinite.symm w₀))) : p ≤ q := by
  apply le_of_down hp hq
  rintro (v|v)
  · exact h v
  obtain ⟨w,rfl⟩ := IPlace.equivInfinite.symm.surjective v
  by_cases hw : w = w₀
  · exact hw ▸ h₀
  exact le_of_eq (mul_left_cancel₀ InfinitePlace.mult_coe_ne_zero (congrFun he ⟨w,hw⟩))

private lemma bal_arch (hp : p.Valid F) (wp : p.width = 0)
    (fp : ∀ w : FPlace F, p.down F (.finite w) = 0) : Bal F p := by
  obtain ⟨q, hq, wq, bq, fq, he⟩ := bal_archProj (archProj F p) 1
  rw [one_smul] at he
  let v : Place F := .infinite (IPlace.equivInfinite.symm w₀)
  suffices p = q by rwa [this]
  rcases le_total (p.down F v) (q.down F v) with h|h
  · exact eq_of_le_of_width_ge (le_of_archProj hp hq (by simp [fp,fq]) he.symm h) (by rw [wp,wq])
  · exact (eq_of_le_of_width_ge (le_of_archProj hq hp (by simp [fp,fq]) he h)
      (by rw [wp,wq])).symm

lemma principal_finite (v : FPlace F) :
    ∃ a : F, a ≠ 0 ∧ (growth a).down F (.finite v) < 0 ∧
      ∀ w ≠ v, (growth a).down F (.finite w) = 0 := by
  let I : nonZeroDivisors (Ideal (𝓞 F)) :=
    ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.toPrime.ne_bot⟩
  have h : ClassGroup.mk0 (I ^ classNumber F) = 1 := by
    rw [map_pow]; exact pow_card_eq_one
  obtain ⟨⟨a,ha⟩⟩ := (ClassGroup.mk0_eq_one_iff (I ^ classNumber F).property).mp h
  have ha0 : (a : F) ≠ 0 := by
    apply RingOfIntegers.coe_ne_zero_iff.mpr
    intro e
    apply nonZeroDivisors.coe_ne_zero (I ^ classNumber F)
    simp [ha,e]
  change v.asIdeal ^ classNumber F = Ideal.span {a} at ha
  refine ⟨a, ha0, ?_, fun w hw => ?_⟩
  · rw [down_growth]
    apply Real.log_neg (v.abs.pos_iff.mpr ha0)
    rw [v.abs_lt_one_iff_mem, ← Ideal.span_singleton_le_iff_mem, ← ha]
    exact Ideal.pow_le_self (classNumber_ne_zero _)
  · rw [down_growth]
    suffices w.abs (a : F) = 1 from congrArg Real.log this |>.trans Real.log_one
    refine (w.abs_le_one a).eq_of_not_lt fun hlt => hw ?_
    rw [w.abs_lt_one_iff_mem, ← Ideal.span_singleton_le_iff_mem, ← ha] at hlt
    exact FPlace.asIdeal_injective (v.toPrime.isMaximal.eq_of_le w.toPrime.isMaximal.ne_top
      (Ideal.IsPrime.le_of_pow_le hlt)).symm

private lemma bal (s : Finset (FPlace F)) (hp : p.Valid F) (wp : p.width = 0)
    (fp : ∀ w ∉ s, p.down F (.finite w) = 0) : Bal F p := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact bal_arch hp wp (by simpa using fp)
  | @insert v s _ ih =>
    obtain ⟨a,ha,hv,hf⟩ := principal_finite v
    let q := (p.down F (.finite v) / (growth a).down F (.finite v)) • growth a
    have hq : q.Valid F := (valid_growth a).smul _
    have fq (w) (hw : w ≠ v) : q.down F (.finite w) = 0 := by simp [q,hf w hw]
    have eq : (p - q).down F (.finite v) = 0 := by simp [q,hv.ne]
    have h := ih (hp.sub hq) (by simp [q,wp]) (by
      intro w hw
      by_cases he : w = v
      · rwa [he]
      rw [down_sub, fp w (by simp [he,hw]), fq w he, sub_zero])
    rw [← sub_add_cancel p q]
    apply bal_add (hp.sub hq) hq h (bal_principal a ha _)
    exact fun w => (em (w = v)).imp (fun e => by rwa [e]) (fq w)

theorem balance_spec (hp : p.Valid F) (hw : p.width = 0) : Balance p F (balance F p) := by
  have hs := (p.finite_support_down F).preimage (f := Place.finite) (fun _ _ _ _ => Place.finite.inj)
  have h : ∃ a, Balance p F a := bal hs.toFinset hp hw (by simp)
  unfold balance
  split
  · subst p; exact bal_zero
  exact h.choose_spec

lemma integral_of_abs {x : Qbar} (h : ∀ v : AbsPlace, ¬v.IsArch → v.abs x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨F,x,rfl⟩ := Level.exists_coe x
  rw [show (x : Qbar) = algebraMap F Qbar x from rfl]
  apply (isIntegral_algebraMap_iff (A := F) (B := Qbar)).mpr
  have hx := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x (by
      intro w
      obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective w
      apply (v.norm_le_one_iff x).mp
      specialize h _ (AbsPlace.not_isArch_of_res (F.res_above (.finite v)))
      rwa [AbsPlace.abs_coe, Level.res_above] at h)
  obtain ⟨y,rfl⟩ := hx
  exact y.property

theorem integral {a : ℕ → Qbar} (h : Balance p F a)
    {w : ℝ} (hp : p ≤ w • Pole.H) (k) : IsIntegral ℤ (a k) := by
  apply integral_of_abs
  intro v hv
  apply (h.finite k v hv).1
  exact (hp _).trans (by simp [H_inl,hv])

lemma scalarBound (σ : Scale) {a : ℕ → Qbar} (h : Balance p F a) :
    ScalarBound σ F p (fun n => a (σ.k n)) where
  mem := Eventually.of_forall fun _ _ => h.mem _
  outside := by
    classical
    refine ⟨insert (.infinite ratInf) p.finite_baseSupport.toFinset,
      Eventually.of_forall fun n _ v hv => ?_⟩
    simp only [Finset.mem_insert, Set.Finite.mem_toFinset, not_or] at hv
    apply (h.finite _ v hv.1).1
    exact le_of_eq (by_contra fun hn => hv.2 (mem_baseSupport hn))
  point v ε hε := by
    obtain ⟨b, _, _, he⟩ := h.error
    filter_upwards [σ.mul_rad_le (lt_add_of_pos_right (p (.inl v)) hε)
      (Real.exp (b (.inl v)))] with n hn i
    apply le_trans _ hn
    rw [Scale.rad, ← Real.exp_add, ← Real.log_le_iff_le_exp (v.abs.pos_iff.mpr (h.nonzero _))]
    specialize he (σ.k n) (.inl v)
    rw [abs_apply, sub_apply, growth_inl, Pole.smul_apply] at he
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans he)

lemma inv {a : ℕ → Qbar} (h : Balance p F a) : Balance (-p) F (fun n => (a n)⁻¹) where
  nonzero _ := inv_ne_zero (h.nonzero _)
  mem _ := F.toIntermediateField.inv_mem (h.mem _)
  error := by
    obtain ⟨b,hb,hb0,he⟩ := h.error
    refine ⟨b,hb,hb0,fun k => ?_⟩
    rw [growth_inv, smul_neg, ← neg_sub', abs_neg]
    exact he k
  finite k v hv := by
    have hpos := v.abs.pos_iff.mpr (h.nonzero k)
    rw [map_inv₀, inv_le_one₀ hpos, one_le_inv₀ hpos, neg_apply, neg_nonpos, neg_nonneg]
    exact (h.finite k v hv).symm

lemma scalarBound_inv (σ : Scale) {a : ℕ → Qbar} (h : Balance p F a) :
    ScalarBound σ F (-p) (fun n => (a (σ.k n))⁻¹) :=
  scalarBound σ (inv h)

/-! ### Literal bounds with single error o(k); clearing denominators -/
open Topology
variable {σ : Scale} {I : ℕ → Type} {x : ∀ n, I n → Qbar}

private lemma k_pos (σ : Scale) (n) : 0 < (σ.k n : ℝ) := by exact_mod_cast σ.k_pos n

theorem fits_expansion (hx : Bound σ F p x) (hp : p.Valid F) :
    ∃ b : Pole, b.Valid F ∧ 0 ≤ b ∧ ∃ m : ℕ → ℕ,
      Tendsto (fun n => (m n : ℝ) / σ.k n) σ.f (𝓝 0) ∧
      ∀ᶠ n in σ.f, ∀ i, ((σ.k n : ℝ) • p + (m n : ℝ) • b).Fits (x n i) := by
  classical
  obtain ⟨s,hs⟩ := hx.outside
  let t := s ∪ p.finite_baseSupport.toFinset
  let b := ∑ w ∈ t, atBase w
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => atBase_nonneg _
  refine ⟨b, ⟨IsPin.sum (fun _ _ => isPin_atBase _),
    AtLevel.sum (fun _ _ => atLevel_atBase _ F)⟩, hb, ?_⟩
  let P n (a : ℕ) := ∀ i, ((σ.k n : ℝ) • p + (a : ℝ) • b).Fits (x n i)
  have hP (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in σ.f, P n ⌈σ.k n * ε⌉₊ := by
    have hh : ∀ᶠ n in σ.f, ∀ w ∈ t, ∀ v : {v : Place F // v.below ℚ = w}, ∀ i,
        ‖localize F v (x n i)‖ ≤ σ.rad n (p.down F v + ε) :=
      (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => hx.loc _ ε hε
    filter_upwards [hs,hh,hx.mem] with n hs hh hm i v
    rw [add_apply, Pole.smul_apply, Pole.smul_apply]
    by_cases hv : v.base ∈ t
    · rw [← norm_localize F v (hm i), ← hp.2.down_res, sum_apply,
        Finset.sum_eq_single_of_mem v.base hv, atBase_inl, _root_.ite_eq_left rfl, mul_one]
      · apply (hh _ hv ⟨_,v.below F⟩ i).trans
        change σ.rad n (p.down F (v.res F) + ε) ≤ _
        rw [Scale.rad, mul_add]
        exact Real.exp_le_exp.mpr (add_le_add le_rfl (Nat.le_ceil _))
      · intro w _ hw; simp [atBase_inl, Ne.symm hw]
    · have hon : v.base ∉ s ∧ v.base ∉ p.baseSupport := by simpa [t] using hv
      have he : p (.inl v) = 0 := by_contra fun hn => hon.2 (mem_baseSupport hn)
      rw [he,mul_zero,zero_add]
      exact (hs i v hon.1).trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hb _)))
  let m n := if h : ∃ a, P n a then Nat.find h else 0
  refine ⟨m,?_,?_⟩
  · refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun n =>
      hc.trans_le (by positivity), fun c hc => ?_⟩
    filter_upwards [hP _ (half_pos hc),
      (σ.k_real.atTop_mul_const (half_pos hc)).eventually (eventually_ge_atTop 1)] with n hn hk
    rw [div_lt_iff₀ (k_pos σ n)]
    have hmn : m n ≤ ⌈σ.k n * (c/2)⌉₊ := by
      have : ∃ a, P n a := ⟨_,hn⟩
      rw [show m n = Nat.find this from _root_.dite_eq_left this]
      exact Nat.find_min' _ hn
    exact (Nat.cast_le (α := ℝ)).mpr hmn |>.trans_lt
      ((Nat.ceil_lt_add_one (by positivity)).trans_le (by linarith))
  · filter_upwards [hP 1 one_pos] with n hn
    have : ∃ a, P n a := ⟨_,hn⟩
    change P n (m n)
    rw [show m n = Nat.find this from _root_.dite_eq_left this]
    exact Nat.find_spec this

theorem eventually_zero (hx : Bound σ F p x) (hp : p.Valid F) (h : p.width < 0) :
    ∀ᶠ n in σ.f, x n = 0 := by
  obtain ⟨b,vb,_,m,hm,hx⟩ := fits_expansion hx hp
  have hh := hm.mul_const b.width
  rw [zero_mul] at hh
  filter_upwards [hx, hh.eventually (gt_mem_nhds (neg_pos.mpr h))] with n hx hh
  funext i
  by_contra hne
  have hw := (hx i).width_nonneg hne
  rw [((hp.1.smul _).add (vb.1.smul _)).pin_eq, width_add, width_smul, width_smul] at hw
  rw [div_mul_eq_mul_div, div_lt_iff₀ (k_pos σ n)] at hh
  linarith

theorem of_fits_expansion (hm : ∀ᶠ n in σ.f, ∀ i, x n i ∈ F.toIntermediateField)
    {m : ℕ → ℕ} (h : Tendsto (fun n => (m n : ℝ) / σ.k n) σ.f (𝓝 0))
    (hx : ∀ᶠ n in σ.f, ∀ i, ((σ.k n : ℝ) • p + (m n : ℝ) • q).Fits (x n i)) :
    Bound σ F p x where
  mem := hm
  point v ε hε := by
    have hh := h.mul_const (q (.inl v))
    rw [zero_mul] at hh
    filter_upwards [hx, hh.eventually (gt_mem_nhds hε)] with n hx hh i
    rw [div_mul_eq_mul_div, div_lt_iff₀ (k_pos σ n), mul_comm ε] at hh
    apply (hx i v).trans
    rw [Scale.rad,mul_add,add_apply,Pole.smul_apply,Pole.smul_apply]
    exact Real.exp_le_exp.mpr (add_le_add le_rfl hh.le)
  outside := by
    refine ⟨(p.finite_baseSupport.union q.finite_baseSupport).toFinset, ?_⟩
    filter_upwards [hx] with n hx i v hv
    simp only [Set.Finite.mem_toFinset, Set.mem_union, not_or] at hv
    have hp : p (.inl v) = 0 := by_contra fun hn => hv.1 (mem_baseSupport hn)
    have hq : q (.inl v) = 0 := by_contra fun hn => hv.2 (mem_baseSupport hn)
    simpa [hp,hq] using hx i v

private lemma clearPlaces (F : Level) (p : Pole) :
    ∃ d : ℕ, 0 < d ∧ ∀ v : FPlace F, v.abs d ≤ Real.exp (-p.down F (.finite v)) := by
  classical
  let s := ((p.finite_support_down F).preimage (f := Place.finite)
    (fun _ _ _ _ => Place.finite.inj)).toFinset
  have h (v : FPlace F) : ∃ a : ℕ, 0 < a ∧ v.abs a ≤ Real.exp (-p.down F (.finite v)) := by
    have hp : v.abs v.p.val < 1 := by
      rw [v.abs_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-p.down F (.finite v))) hp
    exact ⟨_, pow_pos v.p.property.pos n, by simpa using hn.le⟩
  choose a ha hv using h
  refine ⟨∏ v ∈ s, a v, Finset.prod_pos fun _ _ => ha _, fun v => ?_⟩
  have hk (k : ℕ) : v.abs k ≤ 1 := by simpa using v.abs_le_one k
  by_cases he : p.down F (.finite v) = 0
  · simpa [he] using hk (∏ v ∈ s, a v)
  have hs : v ∈ s := by simpa [s]
  obtain ⟨k,hk'⟩ := Finset.dvd_prod_of_mem a hs
  rw [hk', Nat.cast_mul, map_mul]
  exact (mul_le_of_le_one_right (v.abs.nonneg _) (hk k)).trans (hv v)

lemma clearPole (hp : p.Valid F) :
    ∃ (d : ℕ) (w : ℝ), 0 < d ∧ growth d + p ≤ w • H := by
  obtain ⟨d,hd,h⟩ := clearPlaces F p
  let q := growth d + p
  obtain ⟨w,hw⟩ := (Set.finite_range fun v => q.down F (.infinite v)).bddAbove
  refine ⟨d,w,hd,?_⟩
  have he : ((d : F) : Qbar) = d := map_natCast F.toIntermediateField.val _
  have vd : (growth d).Valid F := by rw [← he]; exact valid_growth _
  apply le_of_down (vd.add hp) (Valid.H.smul _)
  intro v
  rw [down_smul, down_eq H, H_inl]
  cases v with
  | infinite v =>
    rw [_root_.ite_eq_left (AbsPlace.isArch_of_res (F.res_above _)),mul_one]
    exact hw (Set.mem_range_self v)
  | finite v =>
    rw [_root_.ite_eq_right (AbsPlace.not_isArch_of_res (F.res_above _)), mul_zero, down_add,
        ← he, down_growth, ← le_sub_iff_add_le, zero_sub]
    exact (Real.log_le_iff_le_exp (v.abs.pos_iff.mpr (by exact_mod_cast hd.ne'))).mpr (h v)

lemma integral_fits {x : Qbar} {w : ℝ} (hx : (w • H).Fits x) : IsIntegral ℤ x := by
  apply integral_of_abs
  intro v hv
  simpa [H_inl,hv] using hx v

theorem clear_small {w : ℝ} (hx : Bound σ F (w • Pole.H) x) :
    ∃ d : ℕ → ℕ, (∀ n, 0 < d n) ∧ Slow σ d ∧
      ScalarBound σ F 0 (fun n => d n) ∧ ScalarBound σ F 0 (fun n => (d n : Qbar)⁻¹) ∧
      ∀ᶠ n in σ.f, ∀ i, IsIntegral ℤ ((d n : Qbar) * x n i) := by
  obtain ⟨b,vb,_,m,hm,hx⟩ := fits_expansion hx (Valid.H.smul _)
  obtain ⟨d,u,hd,hdb⟩ := clearPole vb
  have h (a : Qbar) (ha : a ∈ F.toIntermediateField) :
      ScalarBound σ F 0 (fun n => a ^ m n) := by
    refine of_fits_expansion (q := growth a) (Eventually.of_forall fun _ _ => pow_mem ha _) hm ?_
    exact Eventually.of_forall fun n _ => by simpa [Nat.cast_smul_eq_nsmul] using (Fits.self a).pow (m n)
  refine ⟨fun n => d ^ m n,fun _ => pow_pos hd _, Slow.iff_tendsto.mpr ?_, ?_, ?_, ?_⟩
  · simpa [Real.log_pow, div_mul_eq_mul_div] using hm.mul_const (Real.log d)
  · simpa using h d (natCast_mem _ _)
  · simpa using h _ (F.toIntermediateField.inv_mem (natCast_mem _ d))
  · filter_upwards [hx] with n hx i
    rw [Nat.cast_pow]
    apply integral_fits (w := σ.k n * w + m n * u)
    apply (((Fits.self _).pow _).mul (hx i)).mono
    rw [← Nat.cast_smul_eq_nsmul ℝ, add_left_comm, ← smul_add, add_smul, mul_smul, mul_smul]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left hdb (Nat.cast_nonneg _))

lemma scale {a : ℕ → Qbar} (ha : ScalarBound σ F p a) (hx : Bound σ F q x) :
    Bound σ F (p+q) (fun n i => a n * x n i) :=
  (ha.reindex (fun _ _ => ())).mul hx

theorem clear_large (hx : Bound σ F p x) (hp : p.Valid F) :
    ∃ (w : ℝ) (d : ℕ → ℕ), (∀ n, 0 < d n) ∧
      ScalarBound σ F (w • Pole.H) (fun n => d n) ∧
      Bound σ F (w • Pole.H) (fun n i => (d n : Qbar) * x n i) ∧
      ∀ᶠ n in σ.f, ∀ i, IsIntegral ℤ ((d n : Qbar) * x n i) := by
  obtain ⟨d,w,hd,hw⟩ := clearPole (hp.sup Valid.zero)
  have h : ScalarBound σ F (growth d) (fun n => (d : Qbar) ^ σ.k n) := by
    refine of_fits_expansion (m := 0) (q := 0)
      (Eventually.of_forall fun _ _ => pow_mem (natCast_mem _ _) _) (by simp) ?_
    exact Eventually.of_forall fun n _ => by
      simpa [Nat.cast_smul_eq_nsmul] using (Fits.self d).pow (σ.k n)
  have hy := (scale h (hx.mono le_sup_left)).mono hw
  have h' := h.mono ((le_add_of_nonneg_right le_sup_right).trans hw)
  obtain ⟨c,hc,_,hb,_,hi⟩ := clear_small hy
  refine ⟨w,fun n => c n * d ^ σ.k n,fun _ => mul_pos (hc _) (pow_pos hd _), ?_, ?_, ?_⟩
  · simpa using scale hb h'
  · simpa [mul_assoc] using scale hb hy
  · simpa [mul_assoc] using hi

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BalanceProof
