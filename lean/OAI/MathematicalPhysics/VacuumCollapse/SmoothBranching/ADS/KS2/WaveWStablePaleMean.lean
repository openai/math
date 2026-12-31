module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveChi

/-!
# A mean-value estimate on the zoom sphere

A price bound for the spherical gradient of a smooth function gives
Lipschitz control, even across narrower discs than the step length.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2

set_option autoImplicit false

public section

open ZoomCalc

variable [Zoom] [ArcTheory] [IntegrationTheory] [KGeom] [KSphCalc]

/-- Mean value bound at two nearby points via a projected segment. -/
theorem price_sub_of_grad {f : KS2 → K} {p q : ℝ} {x y : KS2}
    (hf : SmoothZ f Set.univ) (hg : Price p (grad f)) (hq : 0 < q)
    (he : Price q (x.val - y.val)) :
    Price (p+q) (f x - f y) := by
  let v := x.val - y.val
  let z := fun t : K => y.val + t • v
  let n := fun t => KSph.toSph (z t)
  let N := fun a : Fin 3 → K => (KSph.toSph a).val
  have here t (ht : t ∈ Set.Icc 0 1) : z t ∈ disc 0 y.val := by
    have h : Price 0 t := Price.one.of_abs_le (by simpa [abs_of_nonneg ht.1] using ht.2)
    apply add_mem_disc
    simpa only [zero_add] using h.smul_high (he.high hq)
  have ok {a} (ha : a ∈ disc 0 y.val) : ExactPrice 0 a := by
    simpa only [add_sub_cancel] using (exactPrice_ksph_val y).add (mem_disc.mp ha)
  have H : Hol N (disc 0 y.val) := (hol_toSph 2 0).mono fun _ => ok

  have l : LiftsOn n (Set.Icc 0 1) :=
    liftsOn_toSph.comp (.add (.const _) (.smul .id (.const _)))
      (fun _ ht => (ok (here _ ht)).low.ne_zero)
  let vel t := difZ N (z t) v
  have lf : Lifts f := by obtain ⟨_, h⟩ := hf; simpa using h.lifts
  obtain ⟨t,ht,e⟩ := mean_valueZ zero_lt_one (f' := fun t => grad f (n t) ⬝ᵥ vel t)
    (l.post lf) (by
      intro t ht
      have d : HasDifZ z t 1 v := by
        simpa using (HasDifZ.const (x := t) (v := 1) y.val).add (HasDifZ.id.smul (.const v))
      have k : HasDifZ (fun t => (n t).val) t 1 (vel t) :=
        d.comp (H.at_disc (here _ (Set.Ioo_subset_Icc_self ht)))
      rw [grad, kcross3_dot, dotProduct_comm]
      obtain ⟨_, h⟩ := hf
      exact (h.hol _ trivial).hasDifZ_comp_ks2 k)
  have h := here _ (Set.Ioo_subset_Icc_self ht)
  have p : Price q (vel t) := by
    simpa using H.price_difZ_disc (fun a _ => (exactPrice_ksph_val (KSph.toSph a)).price) h he
  have e₁ : n 1 = x := by simp [n, z, v, KSph.toSph_val_self]
  have e₀ : n 0 = y := by simp [n, z, KSph.toSph_val_self]
  rw [e₁, e₀, sub_zero, mul_one] at e
  rw [e]
  exact (hg (n t)).kdot p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KS2
