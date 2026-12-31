module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Run
public import OAI.NumberTheory.Langlands.BlochKato.Pump.Scale

/-!
# Yardsticks for pressure estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Filter Topology

lemma one_le_EE (a k) : 1 ≤ EE a k :=
  Real.one_le_exp_iff.mpr (by positivity)

/-- Always-big version of EE. -/
def yard (a : ℝ) (k : ℕ) : Pump.Scale :=
  ⟨100 * EE a k, le_mul_of_one_le_right (by norm_num) (one_le_EE ..)⟩

lemma EE_yard (a k) : EE a k ≤ yard a k 1 := by
  rw [Pump.Scale.one]
  exact le_mul_of_one_le_left (EE_pos ..).le (by norm_num)

namespace Run

variable {I : Type} {p : Run I} {a b : ℝ} {x y : I → ℝ}

lemma M.yardstick (n : ℤ) : p.M a (fun i => yard a (p.k i) n) := by
  apply (((M.const 100).mul M.self).pow n.toNat).lower
  refine .of_forall fun i => ⟨(yard _ _).nn _, ?_⟩
  simpa only [Pump.Scale.pow,zpow_natCast] using!
    (yard a (p.k i)).mono (show n ≤ ↑n.toNat by omega)

lemma N.yardstick (ha : 0 < a) (h : a < b) (n : ℤ) (hn : n < 0 := by decide) :
    p.N a (fun i => yard b (p.k i) n) :=
  (N.inv ha h).lower (.of_forall fun i => by
    refine ⟨(yard _ _).nn _, le_trans ((yard _ _).mono (show n ≤ -1 by omega)) ?_⟩
    rw [←Pump.Scale.inv]
    exact inv_anti₀ (EE_pos ..) (EE_yard ..))

lemma N.fits (hx : p.N a x) (hy : p.M a (fun i => (y i)⁻¹)) (h : ∀ᶠ i in p.f, 0 < y i) :
    ∀ᶠ i in p.f, x i ≤ y i := by
  filter_upwards [h,(hx.nm hy).limit.eventually (ge_mem_nhds zero_lt_one)] with i hp hi
  rwa [←div_le_one hp,div_eq_mul_inv]

lemma N.fits_yard (hx : p.N a x) (n : ℤ) : ∀ᶠ i in p.f, x i ≤ yard a (p.k i) n :=
  hx.fits (by simpa only [Pump.Scale.inv] using (M.yardstick _))
    (.of_forall fun _ => (yard _ _).pos _)

lemma M.fits_yard (hx : p.M a x) (ha : 0 < a) (h : a < b) :
    ∀ᶠ i in p.f, x i ≤ yard b (p.k i) 1 :=
  (hx.ev ha h).mono fun _ hx => (le_abs_self _).trans (hx.trans (EE_yard ..))

lemma M.covers (hy : p.M a y) (hx : p.N a (fun i => (x i)⁻¹))
    (h : ∀ᶠ i in p.f, 0 < x i) : ∀ᶠ i in p.f, y i ≤ x i := by
  filter_upwards [h,(hy.mn hx).limit.eventually (ge_mem_nhds zero_lt_one)] with i hp hi
  rwa [←div_le_one hp,div_eq_mul_inv]

lemma N.below (hx : p.N a x) {b} (hb : 0 < b) : ∀ᶠ i in p.f, x i ≤ b :=
  hx.limit.eventually (ge_mem_nhds hb)
end Run

end OAI.NumberTheory.Langlands.BlochKato.Cal
