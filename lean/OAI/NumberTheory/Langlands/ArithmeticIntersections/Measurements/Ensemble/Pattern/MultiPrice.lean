module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiCarry

/-!
# Box price with several rows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Finite ι]
variable {b : Pack p ι X} {s : Finset Plane} {P Q : Pattern p ι} {t : ℝ}

open scoped Topology

namespace Pattern

def far (P : Pattern p ι) (b : Pack p ι X) (t : ℝ) (n : ℕ) : Pattern p ι :=
  let v := (n:ℝ) • b.u
  ⟨insert (v + axis t) (insert (-v + axis t) P.sites), P.rows⟩

omit [Finite ι] in
lemma le_far (n) : P ≤ P.far b t n :=
  ⟨(Finset.subset_insert ..).trans (Finset.subset_insert ..),fun _ hl => hl⟩

lemma Valid.far (h : P.Valid b t) (n) : (P.far b t n).Valid b t :=
  ⟨(le_far n).1 h.center, fun _ hl => (h.rows _ hl).mono (le_far n).1⟩

omit [Finite ι] in
lemma tendsto_g (P : Pattern p ι) (t) {q} (hq : q ∈ b.shell) :
    Tendsto (fun n => g (P.far b t n).sites t q) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const (b.ha.trans hq.1))
  intro n
  have h₁ := inner_le (s := (P.far b t n).sites) (Finset.mem_insert_self ..) t q
  have h₂ := inner_le (s := (P.far b t n).sites)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) t q
  rw [add_sub_cancel_right,real_inner_smul_left] at h₁
  rw [add_sub_cancel_right,inner_neg_left,real_inner_smul_left] at h₂
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul]
  exact max_le h₁ h₂

lemma Valid.tendsto_over (h : P.Valid b t) :
    Tendsto (fun n => ∫ q, (P.far b t n).over t q ∂b.μ) atTop (𝓝 0) := by
  rw [← integral_zero (μ := b.μ) Plane ℝ]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (h.far n).integrable_over.1) h.integrable_over (fun n => ae_of_all _ fun q => ?_) ?_
  · rw [Real.norm_of_nonneg ((h.far n).over_nonneg q)]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
      (sup_le_sup (sub_le_sub le_rfl (g_mono h.nonempty (le_far n).1 t q)) le_rfl)
      (h.rows _ l.2).allowed.1.weight_nonneg
  · filter_upwards [b.ae_shell] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_all.mpr fun l : P.rows =>
        (tendsto_g P t hq).eventually (eventually_ge_atTop (l.1.d t q))]
      with n hn
    exact (Finset.sum_eq_zero fun l _ => by
      rw [posPart_eq_zero.mpr (sub_nonpos.mpr (hn l)),mul_zero]).symm

lemma Valid.bill_nonneg (h : P.Valid b t) : 0 ≤ P.bill b t :=
  integral_nonneg fun q => add_nonneg (mul_nonneg b.η_nonneg (g_nonneg h.center q))
    ENNReal.toReal_nonneg

lemma Valid.bill_le [ProfileAPI] (h : P.Valid b t) :
    P.bill b t ≤ meanWidth P.sites * Real.log (Nat.card X) + ∫ q, P.over t q ∂b.μ := by
  have ig := b.integrable_g P.sites t
  have e : meanWidth P.sites * Real.log (Nat.card X) =
      ∫ q, (b.η+b.dm) * g P.sites t q ∂b.μ := by
    rw [integral_const_mul,b.integral_g,b.add_dm, ← mul_assoc,
      div_mul_cancel₀ _ Pack.log_pos.ne', mul_comm]
  rw [e, ← integral_add (ig.const_mul _) h.integrable_over]
  refine integral_mono ((ig.const_mul _).add h.integrable_L)
    ((ig.const_mul _).add h.integrable_over) ?_
  intro q
  simp only [add_mul,add_assoc]
  exact add_le_add le_rfl (h.L_le q)

variable {N : Type} [Nontrivial N] [VerticalSystem] [Finite X] [Nonempty X]
variable (c : LocalScene p N) (a : Apt N)
variable [TestAPI] [RectangleSave]

/-- Box price with several rows, using complete tests in the colength term. -/
theorem Valid.price (h : P.Valid b t) :
    (P.state b c a).val.price = P.bill b t := by
  apply le_antisymm
  · let S : Pattern p ι := ⟨{axis t}, ∅⟩
    have hs : S.Valid b t := ⟨by simp [S], by simp [S]⟩
    have hle : S ≤ P := ⟨Finset.singleton_subset_iff.mpr h.center, Finset.empty_subset _⟩
    have hp := Probe.price_mono (hs.increment c a h hle)
    have e : S.state b c a = c.D.record (a.site (axis t)) id := by simp [S,state,recs]
    rw [Probe.price_shift,e,c.D.price_record_id,zero_add] at hp
    exact hp.trans (EReal.coe_le_coe (sub_le_self _ hs.bill_nonneg))
  rw [← sub_zero (P.bill b t)]
  refine le_of_tendsto (EReal.tendsto_coe.mpr (tendsto_const_nhds.sub h.tendsto_over)) ?_
  refine Eventually.of_forall fun n => ?_
  have hp := Probe.price_mono (le_trans recs_le (h.increment c a (h.far n) (le_far n)))
  rw [Probe.price_shift,recs_price (h.far n).nonempty] at hp
  have hl := (EReal.sub_le_iff_le_add (by simp [-EReal.coe_sub]) (by simp [-EReal.coe_sub])).mpr hp
  rw [← EReal.coe_sub] at hl
  refine le_trans (EReal.coe_le_coe ?_) hl
  linarith only [(h.far n).bill_le]

include c a in
theorem Valid.bill_center (h : P.Valid b t) {t'} (ht' : axis t' ∈ P.sites) :
    P.bill b t = P.bill b t' :=
  have h' : P.Valid b t' := ⟨ht',h.rows⟩
  EReal.coe_eq_coe_iff.mp ((h.price c a).symm.trans (h'.price c a))

end Pattern

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
