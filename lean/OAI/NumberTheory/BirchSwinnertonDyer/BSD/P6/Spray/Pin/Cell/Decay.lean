module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Pin.Cell.Weights
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
public import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Decay at infinity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common AlgebraicGeometry CategoryTheory Limits

namespace BSD.P6.Spray.Pin

open BSD.Plate Filter Topology
open scoped Analytic

variable {k : Type} [Field k] {X Y Z B : QP k} {v : k →+* ℂ}

namespace Cell
open AlgebraicGeometry Sch QP

variable {S : Type} [CommRing S] {a : k →+* S} {j : Y ⟶ ga k}

lemma ga_topo (v : k →+* ℂ) :
    (ga k).space.pointTopology v = (inferInstance : TopologicalSpace ℂ) :=
  GS.Ga.pointTopology_eq v

lemma val_tends (v : k →+* ℂ) (fin : IsFinite j.hom.scheme.left) :
    Tendsto (fun x : Y.space.pt v => val j x) (cocompact _) (cocompact ℂ) := by
  have h := j.hom.isProperMap_app v
  rw [ga_topo v] at h
  exact (isProperMap_iff_tendsto_cocompact (Y := ℂ) |>.mp h).2

lemma inv_tends : Tendsto Inv.inv (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

lemma avoid (a : ℂ) : ∀ᶠ x in cocompact ℂ, x ≠ a :=
  cocompact_le_cofinite (by simp [Filter.mem_cofinite])

lemma poly_decay (v : k →+* ℂ) (p : Polynomial k) :
    ∀ᶠ n : ℕ in atTop, Tendsto (fun x => p.eval₂ v x / x^n) (cocompact ℂ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp,hq] with n h₁ h₂
    simpa [add_div] using h₁.add h₂
  | monomial m a =>
    filter_upwards [eventually_gt_atTop m] with n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h := (inv_tends.pow (t+1)).const_mul (v a)
    simp only [zero_pow (Nat.succ_ne_zero t), mul_zero] at h
    apply h.congr'
    filter_upwards [avoid 0] with x hx
    rw [Polynomial.eval₂_monomial, add_assoc, pow_add x, inv_pow]
    field_simp


lemma ga_poly (v : k →+* ℂ) (f : (ga k).space.Func) :
    ∃ p : Polynomial k, ∀ x : ℂ, (ga k).space.eval (f := v) x f = p.eval₂ v x := by
  let t : (ga k).space.pt Polynomial.C := Polynomial.X
  refine ⟨(ga k).space.eval t f, fun x => ?_⟩
  let i := Polynomial.eval₂RingHom v x
  have w : i.comp Polynomial.C = v := by ext; simp [i]
  have h := (ga k).space.eval_map_apply i w t f
  have : (ga k).space.map i w t = x := Polynomial.eval₂_X v x
  rwa [this] at h

lemma ga_decay (v : k →+* ℂ) (f : (ga k).space.Func) :
    ∀ᶠ n : ℕ in atTop, Tendsto (fun x : ℂ => (ga k).space.eval (f := v) x f / x^n)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨p,h⟩ := ga_poly v f
  simp_rw [h]
  exact poly_decay v p


open scoped NNReal in
lemma root_bound (p : Polynomial ℂ) (hm : p.Monic) (y : ℂ) (hy : p.eval y = 0) :
    ‖y‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖ := by
  suffices h : ‖y‖₊ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖p.coeff i‖₊ by
    simpa using NNReal.coe_le_coe.mpr h
  refine (Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero hy).le.trans ?_
  rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one,
    Finset.sum_range_succ, hm.coeff_natDegree, nnnorm_one]
  gcongr
  exact Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi

lemma func_poly (fin : IsFinite j.hom.scheme.left) (g : Y.space.Func) :
    ∃ p : Polynomial (ga k).space.Func, p.Monic ∧
      p.eval₂ j.hom.pullFun.toRingHom g = 0 := by
  have := aff fin
  have : (ga k).space.Aff := ⟨inferInstance⟩
  let := j.hom.pullFun.toRingHom.toAlgebra
  have : Module.Finite (ga k).space.Func Y.space.Func :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp
      ((prop_pullFun _ @IsFinite).mp fin))
  exact IsIntegral.of_finite _ g


lemma func_decay (v : k →+* ℂ) (fin : IsFinite j.hom.scheme.left) (g : Y.space.Func) :
    ∀ᶠ n : ℕ in atTop, Tendsto (fun x : Y.space.pt v => Y.space.eval x g / val j x ^ n)
      (cocompact _) (𝓝 0) := by
  obtain ⟨p,hm,hp⟩ := func_poly fin g
  let s := Finset.range (p.natDegree+1)
  filter_upwards [(eventually_all_finset s).mpr fun i _ => ga_decay v (p.coeff i)] with n hn
  have ht := tendsto_finsetSum s fun i hi => ((hn i hi).comp (val_tends v fin)).norm
  simp only [norm_zero, Finset.sum_const_zero, Function.comp_apply] at ht
  apply squeeze_zero_norm _ ht
  intro x
  simp only [norm_div, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  let e := (ga k).space.eval (f := v) (j.hom.app v x)
  have eq : (Y.space.eval x).comp j.hom.pullFun.toRingHom = e :=
    RingHom.ext (eval_pullFun j.hom x)
  have h := root_bound _ (hm.map e) (Y.space.eval x g) (by
    rw [Polynomial.eval_map, ← eq, ← Polynomial.hom_eval₂, hp, map_zero])
  simp only [hm.natDegree_map, Polynomial.coeff_map] at h
  exact h


def Decay (v : k →+* ℂ) (D : Kernel j) (n : ℕ) :=
  ∀ z, Tendsto (fun x : Y.space.pt v => Y.space.eval x (slot z D.H) / val j x ^ n)
    (cocompact _) (𝓝 0)

lemma decay (v : k →+* ℂ) (fin : IsFinite j.hom.scheme.left) (D : Kernel j) :
    ∃ n, Decay v D n := by
  have := aff fin
  obtain ⟨ι,_,l,r,dec⟩ := slot_decompose D.H
  obtain ⟨n,hn⟩ := (eventually_all.mpr fun i => func_decay v fin (l i)).exists
  refine ⟨n, fun z => ?_⟩
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    (hn i).mul_const (v (Y.space.eval z (r i)))
  simp only [zero_mul, Finset.sum_const_zero] at h
  apply h.congr
  intro x
  rw [dec,map_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_algebraMap, div_mul_eq_mul_div]


namespace Weights

variable {n : ℕ} {D : Kernel j} (W : Weights D n)

lemma scale {g} (hg : W.Vanish g) (m : ℕ) (hm : m ≤ n) :
    fn j ^ m * W.denom g =
      ∑ z ∈ W.F, algebraMap k _ (W.w z * val j z ^ m) * D.q z g := by
  induction m with
  | zero => simp [denom]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih (Nat.le_of_succ_le hm),
      ← sub_eq_zero, ← zero_mul g, ← W.moment m hm,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have e := D.pole z g
    rw [subAt_self z _ (hg z hz), subAt, eval_fn] at e
    rw [pow_succ, ← mul_assoc (W.w z), map_mul (algebraMap k _) (_ * _)]
    linear_combination algebraMap k Y.space.Func (W.w z * val j z ^ m) * e

def tail (x : Y.space.pt v) : ℂ :=
  ∑ z ∈ W.F, v (W.w z * val j z ^ n) *
    (Y.space.eval x (slot z D.H) / val j x ^ n) *
    (val j x - v (val j z))⁻¹


lemma eventually_tail (v : k →+* ℂ) (fin : IsFinite j.hom.scheme.left) :
    ∀ᶠ x : Y.space.pt v in cocompact _, ∀ g, W.Vanish g →
      Y.space.eval x (W.denom g) = W.tail x * Y.space.eval x g := by
  have t := val_tends v fin
  filter_upwards [t.eventually (avoid 0), (eventually_all_finset W.F).mpr
    (fun z _ => t.eventually (avoid (v (val j z))))] with x h h' g hg
  apply mul_left_cancel₀ (pow_ne_zero n h)
  have e := congrArg (Y.space.eval x) (W.scale hg n le_rfl)
  rw [map_mul, map_pow, eval_fn, map_sum] at e
  rw [e,tail,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [map_mul,eval_algebraMap]
  have ne := sub_ne_zero.mpr (h' z hz)
  have pole := congrArg (Y.space.eval x) (D.pole z g)
  rw [subAt_self z _ (hg z hz), map_mul,map_mul,eval_subAt,eval_fn,eval_fn] at pole
  field_simp
  linear_combination v (W.w z * val j z ^ n) * pole

lemma tail_decay (fin : IsFinite j.hom.scheme.left) (h : Decay v D n) :
    Tendsto (W.tail (v := v)) (cocompact _) (𝓝 0) := by
  have ht (a : ℂ) := inv_tends.comp ((show Tendsto (Homeomorph.subRight a)
    (cocompact _) (cocompact _) from (Homeomorph.map_cocompact _).le).comp (val_tends v fin))
  have hh := tendsto_finsetSum W.F fun z _ =>
    ((h z).const_mul (v (W.w z * val j z ^ n))).mul (ht (v (val j z)))
  unfold tail
  simpa only [Homeomorph.subRight_apply, Function.comp_apply,mul_zero, Finset.sum_const_zero] using hh

end Weights
end Cell
end BSD.P6.Spray.Pin

end OAI.NumberTheory.BirchSwinnertonDyer
