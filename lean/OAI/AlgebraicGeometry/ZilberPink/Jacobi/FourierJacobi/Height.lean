module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.BoundaryConditions
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PureDomainLaws
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Slit

/-!
# High z filter
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Analytic PurePeriod
open Set Filter _root_.Topology

def e (z : ℂ) := Complex.exp (tatePeriod * z)

def high := comap Complex.im atTop

lemma high_iff {P : ℂ → Prop} :
    (∀ᶠ z in high, P z) ↔ ∃ t : ℝ, ∀ z : ℂ, t < z.im → P z := by
  simp [high,(atTop_basis_Ioi.comap _).eventually_iff]

lemma e_ne (z) : e z ≠ 0 := Complex.exp_ne_zero _

lemma e_add (z w) : e (z+w) = e z * e w := by
  simp [e,mul_add,Complex.exp_add]

lemma e_nat (n : ℕ) (z) : e (n*z) = e z ^ n := by
  simp [e,mul_left_comm tatePeriod (n:ℂ),Complex.exp_nat_mul]

lemma e_fiber {z w} (h : e z = e w) : ∃ k : ℤ, z = w + k :=
  (OAI.NumberTheory.Transcendence.MumfordTate.Spec.qexp_eq_iff (z:=fun _ => z) (w:=fun _ => w)).mp (funext fun _ => h) ()

lemma norm_e (z) : ‖e z‖ = Real.exp (-(2*Real.pi*z.im)) :=
  OAI.NumberTheory.Transcendence.MumfordTate.Spec.norm_qexp (fun _ => z) ()

lemma e_slit (b) {q} (hne : q ≠ 0) : e (slitLog b q) = q := exp_slitLog _ hne

lemma im_slit (b) {q} (hne : q ≠ 0) :
    (slitLog b q).im = (2*Real.pi)⁻¹ * -Real.log ‖q‖ := by
  conv_rhs => rw [← e_slit b hne,norm_e, Real.log_exp, neg_neg,
    inv_mul_cancel_left₀ (by positivity)]

lemma high_slit (b) : Tendsto (slitLog b) (𝓝[≠] 0) high :=
  tendsto_comap_iff.mpr
    (((tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      tendsto_norm_nhdsNE_zero)).const_mul_atTop
          (by positivity : 0 < (2*Real.pi)⁻¹)).congr'
        (eventually_mem_nhdsWithin.mono fun _ h => (im_slit _ h).symm))

instance : NeBot high := (high_slit false).neBot

lemma high_gt (t) : ∀ᶠ z in high, t < z.im := high_iff.mpr ⟨t,fun _ h => h⟩

lemma high_e : Tendsto e high (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall e_ne⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_e]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_comap.const_mul_atTop (by positivity))

lemma map_high : map e high = 𝓝[≠] 0 := by
  refine le_antisymm high_e ?_
  intro s hs
  change ∀ᶠ q in _, q ∈ s
  change ∀ᶠ z in high, e z ∈ s at hs
  filter_upwards [(high_slit false).eventually hs, self_mem_nhdsWithin] with q h ne
  exact (e_slit false ne) ▸ h

lemma soft_slit (b) : Soft (𝓝[≠] 0) (fun q => -Real.log ‖q‖) (slitLog b) := by
  refine ((Soft.const (1:ℝ)).add
    ((Soft.const (2*Real.pi)⁻¹).mul Soft.self).norm).of_le ?_
  filter_upwards [self_mem_nhdsWithin] with q ne
  rw [← im_slit b ne]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add_left (re_slitLog _ _) _)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
