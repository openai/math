module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.MerUnits.Exponent
import OAI.NumberTheory.Langlands.LocalEulerFactors
import OAI.NumberTheory.Langlands.Place.WithInfinite

/-! Product of local epsilons and conductor. -/

public section

open Filter

namespace OAI.NumberTheory.Langlands

lemma eventually_off_finset {α : Type*} {p : α → Prop} (h : ∀ᶠ x in cofinite, p x) :
    ∀ᶠ S : Finset α in atTop, ∀ x ∉ S, p x := by
  have hf : {x | ¬p x}.Finite := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS x hx
  exact by_contra fun hn => hx (hS (hf.mem_toFinset.mpr hn))

namespace MerUnits

theorem HasExponent.norm_center {f : MerUnits} {C : ℝ} (hf : f.HasExponent (Real.log C))
    (h : ‖f (1/2)‖ = 1) (hc : 0 < C) (s : ℂ) :
    ‖f s‖ = C ^ ((1 : ℝ) / 2 - s.re) := by
  have hh : f s = _ := (congrArg f (add_sub_cancel _ _)).symm.trans
    (hf.apply_add (1/2) (s-1/2))
  rw [hh, norm_mul, h, Complex.norm_exp, Real.rpow_def_of_pos hc, one_mul]
  simp
  ring_nf

end MerUnits

namespace EulerData

variable {F : Type} [Field F] [NumberField F] {D : EulerData F}

theorem of_hasExponent {w : ℂˣ} {ε : MerUnits}
    (h : ε.HasExponent (Real.log D.conductor)) (hw : ε (1/2) = w) :
    ε = MerUnits.const w * (D.conductorFactor.reflect 1 / D.conductorFactor) := by
  ext s
  have h' := h.apply_add (1/2) (s-1/2)
  rw [add_sub_cancel, hw] at h'
  rw [h']
  simp [MerUnits.div_apply _ (D.conductorFactor_ne_zero _)]
  simp [conductorFactor, ← Complex.exp_sub]
  ring_nf

structure EpsilonProduct (D : EulerData F) (ε : Place F → MerUnits) (w : ℂˣ) : Prop where
  product : (∏ᶠ v, ε v) =
    MerUnits.const w * (D.conductorFactor.reflect 1 / D.conductorFactor)
  norm_rootNumber : ‖(w : ℂ)‖ = 1
  total (s) : (∏ᶠ v, ‖ε v s‖) = D.conductor ^ ((1 : ℝ) / 2 - s.re)

section

variable {ε : Place F → MerUnits} (w : Place F → ℂˣ)
  (hw : ∀ v, ε v (1/2) = w v) (hn : ∀ v, ‖ε v (1/2)‖ = 1)

include hw hn

theorem epsilonProduct_of_truncation (V : Finset (Place F)) (hv : ∀ v ∉ V, ε v = 1)
    (hr : ∀ v s, 0 ≤ (ε v).ord s)
    (h : (∏ v ∈ V, ε v).HasExponent (Real.log D.conductor)) :
    D.EpsilonProduct ε (∏ᶠ v, w v) := by
  classical
  have hc : (∏ v ∈ V, ε v) (1/2) = (∏ v ∈ V, w v : ℂˣ) := by
    rw [MerUnits.prod_apply (fun v _ => hr v _)]
    simp [hw, -one_div]
  have hc' : ‖(∏ v ∈ V, ε v) (1/2)‖ = 1 := by
    rw [MerUnits.prod_apply (fun v _ => hr v _), norm_prod]
    simp [hn, -one_div]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := V)]
  · refine ⟨?_, hc ▸ hc', fun s => ?_⟩
    · rw [finprod_eq_prod_of_mulSupport_subset _ (s := V)]
      · exact of_hasExponent h hc
      · exact fun v hh => by_contra fun h' => hh (hv v h')
    · rw [← h.norm_center hc' D.conductor_pos s, MerUnits.prod_apply (fun v _ => hr v _),
        norm_prod, finprod_eq_prod_of_mulSupport_subset _ (s := V)]
      exact fun v hh => by_contra fun h' => hh (by simp [hv v h'])
  · exact fun v hh => by_contra fun h' => hh (Units.ext (by rw [← hw]; simp [hv v h']))

end

/-- Logarithmic conductor identity when `a` is conductor exponent
and `d` is different exponent. -/
theorem eventually_log_conductor
    (a d : FinPlace F → ℤ) (r : ℕ)
    (ha : ∀ᶠ v in cofinite, a v = 0)
    (hd : ∀ᶠ v in cofinite, d v = 0)
    (hc : D.conductor =
      (∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (d v)) ^ r * ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (a v)) :
    ∀ᶠ S : Finset (FinPlace F) in atTop,
      Real.log D.conductor = ∑ v ∈ S, Real.log v.q * ((a v + d v * r : ℤ) : ℝ) := by
  filter_upwards [eventually_off_finset ha, eventually_off_finset hd] with S h1 h2
  have heq (b : FinPlace F → ℤ) (hb : ∀ v ∉ S, b v = 0) :
      (∏ᶠ v : FinPlace F, (v.q : ℝ) ^ b v) = ∏ v ∈ S, (v.q : ℝ) ^ b v :=
    finprod_eq_prod_of_mulSupport_subset _ (fun v h =>
      by_contra fun hn => h (by simp [hb v hn]))
  have hq (v : FinPlace F) : (v.q : ℝ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  have he : D.conductor = ∏ v ∈ S, (v.q : ℝ) ^ (a v + d v * r) := by
    rw [hc, heq a h1, heq d h2, mul_comm, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun v _ => by rw [zpow_add₀ (hq v), zpow_mul, zpow_natCast])
  rw [he, Real.log_prod (fun v _ => zpow_ne_zero _ (hq v))]
  exact Finset.sum_congr rfl (fun v _ => by rw [Real.log_zpow, mul_comm])

theorem epsilonProduct {ε : Place F → MerUnits} (w : Place F → ℂˣ)
    (hw : ∀ v, ε v (1/2) = w v) (hn : ∀ v, ‖ε v (1/2)‖ = 1)
    (he : ∀ᶠ v in cofinite, ε v = 1)
    (b : FinPlace F → ℤ)
    (hc : ∀ᶠ S : Finset (FinPlace F) in atTop,
      Real.log D.conductor = ∑ v ∈ S, Real.log v.q * b v)
    (hf : ∀ v, (ε (.finite v)).HasDegree v.q (b v))
    (hi : ∀ v, (ε (.infinite v)).HasExponent 0) :
    D.EpsilonProduct ε (∏ᶠ v, w v) := by
  obtain ⟨S, hS, hS'⟩ := (hc.and (Place.tendsto_withInfinite.eventually
    (eventually_off_finset he))).exists
  apply epsilonProduct_of_truncation w hw hn (Place.withInfinite S) hS'
  · rintro (v|v) s
    · exact ((hf v).ord s).ge
    · exact ((hi v).ord s).ge
  · rw [Place.prod_withInfinite]
    have hs : (∏ v ∈ S, ε (.finite v)).HasExponent (Real.log D.conductor) := by
      rw [hS]
      exact MerUnits.hasExponent_prod (fun v _ => hf v)
    simpa using hs.mul (MerUnits.hasExponent_prod (s := Finset.univ) (fun v _ => hi v))

end EulerData
end OAI.NumberTheory.Langlands
