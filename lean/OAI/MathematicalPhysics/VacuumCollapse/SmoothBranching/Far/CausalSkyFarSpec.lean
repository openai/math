module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Hypotheses for attaching the sky

Bounds on a conformal far metric in the two stereo charts. See CLK W3a, V Q7.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix Matrix.Norms.Elementwise

/-- Lie derivative of the screen along the shifted time derivative,
at fixed Y, in local coordinates, evaluated on two angular vectors. -/
def lie (K : V 4 → Mat 4 4) (z : V 4) (v w : V 2) : ℝ :=
  bil (fderiv ℝ (σ ∘ K) z (tx 0 (tx 1 (bsh (K z))))) v w +
    bil (σ (K z)) (fderiv ℝ (bsh ∘ K) z (tx 0 (tx 0 v))) w +
    bil (σ (K z)) v (fderiv ℝ (bsh ∘ K) z (tx 0 (tx 0 w)))

/-- Bounds on local coefficients at an interior point `z = (Y,t,a)`. -/
structure SkyEstAt (k : ℕ) (K : V 4 → Mat 4 4) (z : V 4) (C : ℝ) : Prop where
  jet : jnorm k (K ∘ tx (z 0)) (sp z) ≤ C
  normal : √(z 0) * ‖pd 0 K z‖ ≤ C
  shift : jnorm k (bsh ∘ K ∘ tx (z 0)) (sp z) ≤ C * (√(z 0) + Real.exp (z 1 / 2))
  normal_shift : ‖pd 0 (bsh ∘ K) z‖ ≤ C
  det : C⁻¹ ≤ (σ (K z)).det
  lapse : C⁻¹ ≤ f (K z)
  round : ‖σ (K z) - sph.factor (sp (sp z)) ^ 2 • (1 : Mat 2 2)‖ ≤
    C * (√(z 0) + Real.exp (z 1 / 2))

/--
Hypotheses for attaching the sky. The `lie` limit controls null evolution *on* Scri.
Retaining `k ≥ 3` tangential derivatives will suffice for constructing adapted C² charts.
-/
structure SkyEst (k : ℕ) (h : V 4 → Mat 4 4) (G T C : ℝ) : Prop where
  G_pos : 0 < G
  C_pos : 0 < C
  dn : ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioo 0 G → t x < T → DN (h x) x
  cd : ∀ x : V 4, sp x ≠ 0 → x 0 ∈ Ioo 0 G → t x < T → ContDiffAt ℝ k h x
  bounds : ∀ b (z : V 4), z 0 ∈ Ioo 0 G → z 1 < T → ‖sp (sp z)‖ < 2 →
    SkyEstAt k (localMetric b h) z C
  tendsto_lie : ∀ b (s : ℝ) (a : V 2), s < T → ‖a‖ < 2 → ∀ v w,
    Tendsto (fun Y => lie (localMetric b h) (tx Y (tx s a)) v w) (𝓝[>] 0) (𝓝 0)

lemma SkyEstAt.mono {k k' : ℕ} {K : V 4 → Mat 4 4} {z : V 4} {C C' : ℝ}
    (h : SkyEstAt k K z C) (hk : k' ≤ k) (hc : 0 < C) (hC : C ≤ C') :
    SkyEstAt k' K z C' where
  jet := (jnorm_mono hk).trans (h.jet.trans hC)
  normal := h.normal.trans hC
  shift := (jnorm_mono hk).trans (h.shift.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
  normal_shift := h.normal_shift.trans hC
  det := (inv_anti₀ hc hC).trans h.det
  lapse := (inv_anti₀ hc hC).trans h.lapse
  round := h.round.trans (mul_le_mul_of_nonneg_right hC (by positivity))

lemma SkyEst.mono {k k' : ℕ} {h : V 4 → Mat 4 4} {G T C G' T' C' : ℝ}
    (h₀ : SkyEst k h G T C) (hk : k' ≤ k)
    (hG : 0 < G') (hG' : G' ≤ G) (hT : T' ≤ T) (hC : C ≤ C') :
    SkyEst k' h G' T' C' where
  G_pos := hG
  C_pos := h₀.C_pos.trans_le hC
  dn x hx hy ht := h₀.dn x hx ⟨hy.1, hy.2.trans_le hG'⟩ (ht.trans_le hT)
  cd x hx hy ht := (h₀.cd x hx ⟨hy.1, hy.2.trans_le hG'⟩ (ht.trans_le hT)).of_le (by exact_mod_cast hk)
  bounds b z hy ht ha :=
    (h₀.bounds b z ⟨hy.1, hy.2.trans_le hG'⟩ (ht.trans_le hT) ha).mono hk h₀.C_pos hC
  tendsto_lie b s a ht ha := h₀.tendsto_lie b s a (ht.trans_le hT) ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
