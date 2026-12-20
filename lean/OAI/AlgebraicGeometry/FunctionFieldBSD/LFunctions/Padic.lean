module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Lead
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed

/-! # p-adic estimates at the edge -/

@[expose] public section
noncomputable section

open Polynomial Filter
open scoped Topology

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
variable {ℓ : ℕ} [Fact ℓ.Prime]

private lemma val_eq_of_norm {x y : ℚ_[ℓ]} (h : ‖x‖ = ‖y‖) :
    x.valuation = y.valuation := by
  by_cases hx : x=0
  · subst x
    simp at h
    rw [show y = 0 from norm_eq_zero.mp h.symm]
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (h ▸ norm_ne_zero_iff.mpr hx)
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy] at h
  exact neg_injective
    ((zpow_right_strictMono₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)).injective h)

lemma eventually_val {x : ℕ → ℚ_[ℓ]} {c : ℚ_[ℓ]} (hc : c ≠ 0) (hx : Tendsto x atTop (𝓝 c)) :
    ∀ᶠ m in atTop, x m ≠ 0 ∧ (x m).valuation = c.valuation := by
  filter_upwards [Metric.tendsto_nhds.mp hx ‖c‖ (norm_pos_iff.mpr hc),
    hx.eventually_ne hc] with m h h'
  rw [dist_eq_norm] at h
  exact ⟨h', val_eq_of_norm (Padic.norm_eq_of_norm_sub_lt_right h)⟩

private lemma near_one :
    Tendsto (fun m : ℕ => (1 + ℓ^m : ℚ_[ℓ])) atTop (𝓝 1) := by
  simpa using Tendsto.add (tendsto_const_nhds (x := (1 : ℚ_[ℓ])))
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one)

private lemma val_factor (P : Polynomial ℚ_[ℓ]) (h : P.eval 1 ≠ 0) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, ((1-X)^n * P).eval (1+ℓ^m : ℚ_[ℓ]) ≠ 0 ∧
      (((1-X)^n * P).eval (1+ℓ^m : ℚ_[ℓ])).valuation =
        (P.eval 1).valuation + n*m := by
  have ht : Tendsto (fun m : ℕ => P.eval (1+ℓ^m : ℚ_[ℓ])) atTop (𝓝 (P.eval 1)) :=
    (P.continuous.tendsto _).comp near_one
  filter_upwards [eventually_val h ht] with m ⟨h1,h2⟩
  have ne : -(ℓ^m : ℚ_[ℓ]) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
  have v : (-(ℓ^m : ℚ_[ℓ])).valuation = m := by
    rw [val_eq_of_norm (norm_neg _), Padic.valuation_pow, Padic.valuation_p, mul_one]
  rw [eval_mul, eval_pow, eval_sub, eval_one, eval_X, ← sub_sub, sub_self, zero_sub,
    Padic.valuation_mul (pow_ne_zero _ ne) h1, Padic.valuation_pow,v,h2]
  exact ⟨mul_ne_zero (pow_ne_zero _ ne) h1,add_comm ..⟩

private lemma val_div {x y : ℚ_[ℓ]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x/y).valuation = x.valuation - y.valuation := by
  rw [div_eq_mul_inv,Padic.valuation_mul hx (inv_ne_zero hy),Padic.valuation_inv,sub_eq_add_neg]

lemma IsLead.padic {L : PolyFrac ℚ_[ℓ]} {a : ℚ_[ℓ]} {r : ℤ} (h : L.IsLead r a) :
    ∀ᶠ m : ℕ in atTop,
      L.eval (1+ℓ^m : ℚ_[ℓ]) ≠ 0 ∧ (L.eval (1+ℓ^m : ℚ_[ℓ])).valuation = a.valuation + r*m := by
  obtain ⟨s,t,P,Q,e,f,h,k,rfl,rfl⟩ := h
  filter_upwards [val_factor P h s, val_factor Q k t] with m ⟨h1,h2⟩ ⟨k1,k2⟩
  rw [eval,e,f,val_div h k,val_div h1 k1,h2,k2]
  exact ⟨div_ne_zero h1 k1, by ring⟩


variable (ℓ) in
lemma IsLead.padic_rat {L : PolyFrac ℚ} {a : ℚ} {r : ℤ} (h : L.IsLead r a) :
    ∀ᶠ m : ℕ in atTop,
      L.eval (1+ℓ^m) ≠ 0 ∧ padicValRat ℓ (L.eval (1+ℓ^m)) = padicValRat ℓ a + r*m := by
  let i := Rat.castHom ℚ_[ℓ]
  filter_upwards [(h.map i).padic] with m hm
  rw [show (1+ℓ^m : ℚ_[ℓ]) = i (1+ℓ^m) by rw [map_add,map_one,map_pow,map_natCast],
    eval_map_apply] at hm
  refine ⟨(map_ne_zero i).mp hm.1,?_⟩
  rw [← Padic.valuation_ratCast, ← Padic.valuation_ratCast (p := ℓ) a]
  exact hm.2

lemma padic_poly (P : Polynomial ℚ_[ℓ]) (hP : P ≠ 0) (c : ℚ_[ℓ]) (hc : c ≠ 0) :
    ∃ C : ℕ, ∀ᶠ m : ℕ in atTop,
      P.eval (c * (1+ℓ^m)) ≠ 0 ∧ (P.eval (c * (1+ℓ^m))).valuation ≤ (C : ℤ) * m := by
  obtain ⟨Q,e,hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP c
  rw [dvd_iff_isRoot] at hQ

  generalize rootMultiplicity c P = d at e
  have ht : Tendsto (fun m : ℕ => Q.eval (c * (1+ℓ^m))) atTop (𝓝 (Q.eval c)) := by
    apply (Q.continuous.tendsto _).comp
      (f := fun m : ℕ => c * (1+ℓ^m))
    simpa using near_one.const_mul c
  refine ⟨d+1, ?_⟩
  filter_upwards [eventually_val hQ ht,
    eventually_ge_atTop ((d : ℤ)*c.valuation + (Q.eval c).valuation).toNat] with m ⟨h1,h2⟩ hm
  have hc' : c*ℓ^m ≠ 0 := mul_ne_zero hc (pow_ne_zero _ (NeZero.ne _))
  rw [e,eval_mul,eval_pow,eval_sub,eval_X,eval_C,
    show c * (1+ℓ^m) - c = c*ℓ^m by ring]
  refine ⟨mul_ne_zero (pow_ne_zero _ hc') h1,?_⟩
  rw [Padic.valuation_mul (pow_ne_zero _ hc') h1,Padic.valuation_pow,
    Padic.valuation_mul hc (pow_ne_zero _ (NeZero.ne _)), Padic.valuation_pow,
    Padic.valuation_p, h2, Nat.cast_add,Nat.cast_one, mul_one,
    add_mul,one_mul,mul_add]
  omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
