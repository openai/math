module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Volume

/-!
# Single-place ratios and recovery
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open Abelian NumberField NumberField.InfinitePlace Module
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K]

/-! ## Isolating a real place -/

lemma single_exists (w : RealPlace K) : ∃ d, d ≠ 0 ∧ Single w d := by
  let t (u : InfinitePlace K) : K := if u = w.val then -1 else 1
  obtain ⟨d,hd⟩ := (denseRange_algebraMap_pi K).exists_dist_lt
    (fun u => algebraMap K _ (t u)) zero_lt_one
  rw [dist_pi_lt_iff zero_lt_one] at hd
  have hs : Single w d := by
    intro u
    have h := hd u.val
    rw [dist_eq_norm] at h
    change u.val (t u.val - d) < 1 at h
    rw [← norm_embedding_of_isReal u.property] at h
    change ‖realMap u (t u.val - d)‖ < 1 at h
    rw [map_sub,Real.norm_eq_abs,abs_lt] at h
    rw [Subtype.ext_iff]
    by_cases e : u.val = w.val
    · rw [show t u.val = -1 from ite_eq_left e,map_neg,map_one] at h
      exact iff_of_true (by linarith) e
    · rw [show t u.val = 1 from ite_eq_right e,map_one] at h
      exact iff_of_false (by linarith) e
  exact ⟨d,(map_ne_zero _).mp (((hs w).mpr rfl).ne),hs⟩

lemma singleQuadratic_exists (w : RealPlace K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      SingleQuadratic w L := by
  obtain ⟨a,_,ha⟩ := single_exists w
  have hn := (ha w).mpr rfl
  have hnosq (b : K) : b^2 ≠ a := by
    intro h
    rw [← h, map_pow] at hn
    exact not_lt.mpr (sq_nonneg _) hn
  obtain ⟨L,_,_,t,ht⟩ := rootField_exists a hnosq
  have := ht.finite
  refine ⟨L,inferInstance,NumberField.of_module_finite K L,inferInstance,
    ht.degree,fun u => ?_⟩
  constructor
  · intro he
    by_contra hu
    have h0 : 0 ≤ realMap u a := not_lt.mp ((ha u).not.mpr hu)
    let := (realMap u).toAlgebra
    obtain ⟨i,_⟩ := ht.lift _ (Real.sq_sqrt h0)
    let j := (algebraMap ℝ ℂ).comp i.toRingHom
    have hj : (InfinitePlace.mk j).IsReal := by
      rw [isReal_mk_iff,ComplexEmbedding.isReal_iff]
      ext x
      exact Complex.conj_ofReal _
    apply he
    refine ⟨⟨_,hj⟩,?_⟩
    change InfinitePlace.mk (j.comp (algebraMap K L)) = _
    have e : j.comp (algebraMap K L) = u.val.embedding := by
      unfold j
      rw [← realMap_complex,RingHom.comp_assoc]
      exact congrArg (algebraMap ℝ ℂ).comp i.comp_algebraMap
    rw [e,mk_embedding]
  · rintro rfl ⟨s,hs⟩
    rw [← realMap_comp _ _ _ hs, RingHom.comp_apply, ← ht.sq, map_pow] at hn
    exact not_lt.mpr (sq_nonneg _) hn

lemma flips_single (w : RealPlace K) (a : K) (ha : Single w a) (u : RealPlace K) :
    flips a u.val = if u = w then 1 else 0 := by
  have he : fiber K u.val = {u.val} := by
    ext z
    rw [mem_fiber,Finset.mem_singleton]
    rfl
  rw [flips_card,he,Finset.filter_singleton]
  simp_rw [flip_real,ha u]
  split <;> simp

lemma flips_quadratic [NumberField L] [Algebra K L]
    (w : RealPlace K) (h : SingleQuadratic w L) (u : RealPlace K) :
    flips (1 : L) u.val = if u = w then 1 else 0 := by
  let s := fiber L u.val
  have unr (z) (hz : z ∈ s) : z.IsUnramified K ↔ z.IsReal := by
    have hz' : z.comap (algebraMap K L) = u.val := (mem_fiber ..).mp hz
    rw [isUnramified_iff, hz', or_iff_left (not_isComplex_iff_isReal.mpr u.property)]
  have e : s.filter (Flip 1) = s.filter (¬ ·.IsUnramified K) := by
    refine Finset.filter_congr (fun z hz => ?_)
    rw [unr z hz]
    simp [Flip, not_lt.mpr (zero_le_one : (0:ℝ) ≤ 1)]
  have k : (s.filter (·.IsUnramified K)).card = 0 ↔ u = w := by
    rw [← h.2 u, ← nonpos_iff_eq_zero, ← not_lt, Finset.card_pos]
    refine not_congr ⟨?_,?_⟩
    · rintro ⟨z,hz⟩
      obtain ⟨hz,hk⟩ := Finset.mem_filter.mp hz
      exact ⟨⟨_,(unr z hz).mp hk⟩, (mem_fiber ..).mp hz⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,Finset.mem_filter.mpr ⟨(mem_fiber ..).mpr hz,z.property.isUnramified K⟩⟩
  rw [flips_card,e]
  simp_rw [← k]
  have f := (fiber_count L u.val).trans h.1
  have calc' (x y : ℕ) (e : x + 2*y = 2) : y = if x = 0 then 1 else 0 := by split <;> omega
  exact calc' _ _ f

/-! ## Period ratios -/

lemma rootDisc_pos : 0 < rootDisc K := by
  rw [rootDisc, Real.sqrt_pos, abs_pos, Int.cast_ne_zero]
  exact NumberField.discr_ne_zero K

lemma rootDisc_scaled : Scaled Qbar (rootDisc K : ℂ) 1 := by
  apply Scaled.of_algebraicReal rootDisc_pos.ne'
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [rootDisc, Real.sq_sqrt (abs_nonneg _), ← Int.cast_abs]
  exact isAlgebraic_intCast _

lemma normRoot_scaled {a : K} (ha : a ≠ 0) : Scaled Qbar (normRoot a : ℂ) 1 := by
  apply Scaled.of_algebraicReal (normRoot_pos ha).ne'
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [normRoot,Real.sq_sqrt (abs_nonneg _), ← Rat.cast_abs]
  exact isAlgebraic_ratCast ℚ _

abbrev CShape (A : Curve K) (w : RealPlace K) : ℂ := A.shape w

namespace Curve

variable (A : Curve K)

omit [NumberField K] in
lemma shape_ne (w : RealPlace K) : CShape A w ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (A.shape_pos w).ne'

lemma total_scaled : Scaled Qbar (v A.spec : ℂ) A.total := by
  have h := A.reportValues.total.complex
  rw [Complex.ofReal_mul] at h
  simpa using (rootDisc_scaled.symm.mul_right _).trans h

variable [NumberField L] [Algebra K L]

lemma q_scaled {D : Points L} {a : L} (h : Twist (A.spec.over L) D a) :
    Scaled Qbar (q A.spec D : ℂ)
      (∏ w : RealPlace K, CShape A w ^ flips a w.val) := by
  obtain ⟨B,rfl,hB⟩ := (A.extend L).match_twist h
  have m := (hB.change h.2.1).complex
  push_cast at m
  have e := ((normRoot_scaled h.2.1).symm.mul B.total_scaled).trans m
  have ne : (A.total : ℂ) ^ finrank K L ≠ 0 := pow_ne_zero _ (by exact_mod_cast A.total_pos.ne')
  rw [q, Complex.ofReal_div,Complex.ofReal_pow]
  simpa only [one_mul, mul_div_cancel_left₀ _ ne] using e.div (A.total_scaled.pow (finrank K L))

lemma relative_scaled (x : Sample A.spec) :
    Scaled Qbar x.relative (∏ w : RealPlace K, CShape A w ^ x.count w) := by
  simp_rw [← flips_count]
  exact A.q_scaled x.twist

lemma generator_scaled (u : RealPlace K) (z : ℂ) (h : Generator A.spec u z) :
    Scaled Qbar z (CShape A u) := by
  rcases h with ⟨d,D,hd,hD,rfl⟩ | ⟨L,_,_,_,hL,rfl⟩
  · simpa [flips_single _ _ hd, apply_ite] using A.q_scaled hD
  · simpa [flips_quadratic _ hL, apply_ite] using A.q_scaled (A.twist_base L)

/-! ## Recovery -/

lemma parameter_scaled (w : RealPlace K) {d : K} {D : Points K}
    (hd : Single w d) (h : Twist A.spec D d) :
    0 < parameter A.spec D d ∧ Scaled ℚ (parameter A.spec D d) (A.shape w) := by
  obtain ⟨B,rfl,hB⟩ := (A.extend K).match_twist h
  change 0 < normRoot d * v B.spec / v A.spec ∧ _
  refine ⟨div_pos (mul_pos (normRoot_pos h.2.1) B.reportValues.pos) A.reportValues.pos,?_⟩
  have m : Scaled ℚ (normRoot d * B.total) (A.total * A.shape w) := by
    simpa [flips_single _ _ hd,apply_ite] using hB.change h.2.1
  have m' := ((B.reportValues.total.mul_left _).trans m).div A.reportValues.total
  rw [mul_div_cancel_left₀ _ A.total_pos.ne', mul_left_comm,
    mul_div_mul_left _ _ rootDisc_pos.ne'] at m'
  exact m'

lemma recover (w : RealPlace K) {d : K} {D : Points K}
    (hd : Single w d) (h : Twist A.spec D d) :
    ∃ b : (real A.spec w).LieBasis 1, Frame b (parameter A.spec D d) := by
  obtain ⟨hp,hs⟩ := A.parameter_scaled w hd h
  exact ⟨_, (A.realFiber w).frame_normal _ hp hs⟩

/-! ## Relations and representatives -/

section

omit [NumberField K]

abbrev rel (u w : RealPlace K) := Related (real A.spec u) (real A.spec w)

variable (u w : RealPlace K)

lemma rel_iff :
    A.rel u w ↔ IsRat (A.shape u / A.shape w) ∨ IsRat (A.shape u * A.shape w) :=
  (A.calibrated u).related (A.calibrated w)

lemma plus :
    HasEigen (real A.spec u) (real A.spec w) 1 ↔ IsRat (A.shape u / A.shape w) :=
  (A.calibrated u).plus (A.calibrated w)

lemma minus :
    HasEigen (real A.spec u) (real A.spec w) (-1) ↔ IsRat (A.shape u * A.shape w) :=
  (A.calibrated u).minus (A.calibrated w)

lemma plus_scale :
    IsRat (A.shape u / A.shape w) ↔ Scaled ℚ (A.shape u) (A.shape w) :=
  ⟨fun h => h.scaled_of_div (A.shape_pos u).ne' (A.shape_pos w).ne',
    fun h => h.div_isRat (A.shape_pos w).ne'⟩

lemma minus_scale :
    IsRat (A.shape u * A.shape w) ↔ Scaled ℚ (A.shape u) (A.shape w)⁻¹ := by
  rw [← div_inv_eq_mul]
  have nw := inv_ne_zero (A.shape_pos w).ne'
  exact ⟨fun h => h.scaled_of_div (A.shape_pos u).ne' nw, fun h => h.div_isRat nw⟩

lemma rel_scale :
    A.rel u w ↔ Scaled ℚ (A.shape u) (A.shape w) ∨ Scaled ℚ (A.shape u) (A.shape w)⁻¹ := by
  rw [rel_iff, plus_scale, minus_scale]

lemma rel_equivalence : Equivalence A.rel where
  refl _ := (A.rel_scale ..).mpr (.inl (Scaled.refl _))
  symm := by
    simp_rw [rel_scale]
    rintro u w (h|h)
    · exact .inl h.symm
    · exact .inr (by simpa using h.symm.inv)
  trans := by
    simp_rw [rel_scale]
    rintro u v w (h|h) (k|k)
    · exact .inl (h.trans k)
    · exact .inr (h.trans k)
    · exact .inr (h.trans k.inv)
    · exact .inl (by simpa using h.trans k.inv)

lemma excl (hn : ¬CM A.spec)
    (h : IsRat (A.shape u / A.shape w)) (g : IsRat (A.shape u * A.shape w)) : False := by
  apply hn
  rw [A.cm_shape u]
  have : A.shape u ^ 2 = A.shape u / A.shape w * (A.shape u * A.shape w) := by
    have := (A.shape_pos w).ne'
    field_simp
  rw [this]
  exact h.mul g

lemma signs (hn : ¬CM A.spec) (h : A.rel u w) :
    (sign A.spec u w = 1 ∨ sign A.spec u w = -1) ∧
    ∀ f : HomC (real A.spec u) (real A.spec w), Eigen f (sign A.spec u w) := by
  let R := (A.realFiber u).normal
  let S := (A.realFiber w).normal
  simp_rw [sign, A.plus, A.minus]
  split
  · rename_i k
    exact ⟨.inl rfl, fun f => (R.eigen_one S f).mpr (by
      by_contra him
      exact A.excl u w hn k (((A.calibrated u).axes (A.calibrated w) f).2 him))⟩
  · rename_i k
    rw [ite_eq_left (((A.rel_iff ..).mp h).resolve_left k)]
    exact ⟨.inr rfl, fun f => (R.eigen_neg S f).mpr (by
      by_contra hre
      exact k (((A.calibrated u).axes (A.calibrated w) f).1 hre))⟩

lemma sign_scaled (h : A.rel u w) :
    Scaled Qbar (CShape A w) (CShape A u ^ sign A.spec u w) := by
  simp_rw [sign,A.plus,A.minus,A.plus_scale,A.minus_scale]
  split
  · rename_i k
    rw [zpow_one]
    exact k.symm.complex
  · rename_i k
    have g := ((A.rel_scale ..).mp h).resolve_left k
    rw [ite_eq_left g,zpow_neg, zpow_one]
    simpa using g.complex.symm.inv

lemma sign_zero (h : ¬A.rel u w) : sign A.spec u w = 0 := by
  rw [rel_iff, not_or] at h
  simp [sign,A.plus,A.minus,h.1,h.2]

lemma cm_algebraic (w : RealPlace K) (h : CM A.spec) :
    IsAlgebraic ℚ (A.shape w) := by
  obtain ⟨q,hq⟩ := (A.cm_shape w).mp h
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [hq]
  exact isAlgebraic_ratCast _ _

lemma representatives : ∃ S, Representatives A.spec S := by
  by_cases h : CM A.spec
  · exact ⟨∅, fun _ => rfl, fun hn => (hn h).elim⟩
  let s : Setoid (RealPlace K) := ⟨_, A.rel_equivalence⟩
  refine ⟨Set.range (Quotient.out (s := s)), fun hc => (h hc).elim, fun _ v => ?_⟩
  let q := Quotient.mk s v
  refine ⟨⟨q.out, q, rfl⟩, Quotient.exact q.out_eq, ?_⟩
  rintro ⟨x,r,rfl⟩ hr
  have e : r = q := r.out_eq.symm.trans (Quotient.sound hr)
  exact Subtype.ext (congrArg Quotient.out e)

variable {S : Set (RealPlace K)}

lemma rep_noncm (h : Representatives A.spec S) (u : S) : ¬CM A.spec := by
  intro hc
  have := u.prop
  exact Set.notMem_empty u.val ((h.1 hc) ▸ this)

lemma rep_distinct (h : Representatives A.spec S) (u w : S) (huw : u ≠ w) :
    ¬ A.rel u w :=
  fun huv => huw ((h.2 (A.rep_noncm h u) w).unique huv (A.rel_equivalence.refl _))

end

variable {S : Set (RealPlace K)}

/-- Reduce each shape to a monomial on representatives. -/
lemma shape_reduced (h : Representatives A.spec S) (w : RealPlace K) :
    Scaled Qbar (CShape A w) (∏ u : S, CShape A u ^ sign A.spec u w) := by
  by_cases hc : CM A.spec
  · have : IsEmpty S := ⟨fun u => A.rep_noncm h u hc⟩
    rw [Finset.univ_eq_empty,Finset.prod_empty]
    exact Scaled.of_algebraicReal (A.shape_pos w).ne' (A.cm_algebraic w hc)
  · obtain ⟨u,hr,hu⟩ := h.2 hc w
    rw [Finset.prod_eq_single u]
    · exact A.sign_scaled u w hr
    · intro v _ hv
      rw [A.sign_zero _ _ (fun h => hv (hu v h)), zpow_zero]
    · simp

def intRow (x : Sample A.spec) (S : Set (RealPlace K)) (u : S) : ℤ :=
  ∑ w : RealPlace K, sign A.spec u w * x.count w

lemma row (x : Sample A.spec) (S : Set (RealPlace K)) (u : S) :
    x.row S u = A.intRow x S u := by
  rw [Sample.row,finsum_eq_sum_of_fintype,intRow]
  push_cast
  rfl

lemma sum_pow {I : Type} (s : Finset I) (e : I → ℤ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (∑ i ∈ s, e i) = ∏ i ∈ s, z ^ e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add₀ hz,ih]

lemma relative_reduced (h : Representatives A.spec S) (x : Sample A.spec) :
    Scaled Qbar x.relative (∏ u : S, CShape A u ^ A.intRow x S u) := by
  refine (A.relative_scaled x).trans ?_
  refine (Scaled.prod Finset.univ (fun w _ => (A.shape_reduced h w).pow (x.count w))).trans ?_
  refine Scaled.of_eq ?_
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [intRow,sum_pow _ _ (A.shape_ne _)]
  simp_rw [zpow_mul,zpow_natCast]

end Curve
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio
