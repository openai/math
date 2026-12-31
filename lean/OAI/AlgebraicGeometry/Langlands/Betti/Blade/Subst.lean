module

public import OAI.AlgebraicGeometry.Langlands.Betti.Delta

/-!
Substitution of flat forms along smooth coordinate maps; naturality
of the exterior derivative.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

namespace Blade

open Filter Topology
open scoped ContDiff
variable {l m n : ℕ}

/-- Substitute a map of coordinate spaces. As usual this is only
meaningful where the map is smooth. -/
def subst (f : V m → V n) (a : V n → Blade n) (x) :=
  pull (fderiv ℝ f x) (a (f x))

lemma subst_id (a : V n → Blade n) (x) :
    subst id a x = a x := by rw [subst, fderiv_id, pull_id, id_eq]

lemma subst_comp {f : V m → V n} {g : V l → V m} {x}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x)
    (a : V n → Blade n) :
    subst (f ∘ g) a x = subst g (subst f a) x := by
  rw [subst, fderiv_comp x hf hg, pull_comp]
  rfl

variable {f : V m → V n} {x : V m} {a : V n → Blade n}

lemma subst_congr {g : V m → V n} (h : f =ᶠ[𝓝 x] g) (a : V n → Blade n) :
    subst f a x = subst g a x := by
  rw [subst, h.fderiv_eq, h.self_of_nhds]
  rfl

lemma subst_cd (hf : ContDiffAt ℝ ∞ f x) (ha : ContDiffAt ℝ ∞ a (f x)) :
    ContDiffAt ℝ ∞ (subst f a) x :=
  cdPull (cdDeriv hf) (ha.comp x hf)

private lemma d_pull_cov (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (u : Cot n) :
    δ .id (fun y => pull (fderiv ℝ f y) (cov u)) x = 0 := by
  let b := fun y => (u ∘ f) y • (1 : Blade m)
  have hb : ContDiffAt ℝ ∞ b x :=
    (u.contDiff.contDiffAt.comp x hf.self_of_nhds).smul (contDiffAt_const (c := (1 : Blade m)))
  refine (δ_congr _ (b := δ .id b) ?_).trans (δ_δ _ hb)
  filter_upwards [hf] with y hy
  unfold b
  rw [pull_cov, δ_smul_const _ (u.contDiff.contDiffAt.comp y hy), mul_one,
      LinearMap.id_apply, (u.hasFDerivAt.comp y (cdDiff hy).hasFDerivAt).fderiv]

lemma d_pull_const (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (b : Blade n) :
    δ .id (fun y => pull (fderiv ℝ f y) b) x = 0 := by
  have hc (b : Blade n) : ContDiffAt ℝ ∞ (fun y => pull (fderiv ℝ f y) b) x :=
    cdPull (cdDeriv hf.self_of_nhds) contDiffAt_const
  induction b using induction with
  | one =>
    simp only [map_one]
    exact δ_const ..
  | add u v h g =>
    simp only [map_add]
    rw [δ_add _ (hc u) (hc v), h, g, add_zero]
  | smul r u h =>
    simp only [map_smul]
    rw [δ_const_smul _ r (hc u), h, smul_zero]
  | cov u b h =>
    simp only [map_mul]
    rw [δ_mul _ (hc _) (hc _), d_pull_cov hf u, h, mul_zero, zero_mul, add_zero]

private lemma d_subst_simple (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    {g : V n → ℂ} (hg : ContDiffAt ℝ ∞ g (f x)) (b : Blade n) :
    δ .id (subst f (fun y => g y • b)) x = subst f (δ .id (fun y => g y • b)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y => pull (fderiv ℝ f y) b) x :=
    cdPull (cdDeriv hf.self_of_nhds) contDiffAt_const
  unfold subst
  simp only [map_smul]
  change δ LinearMap.id (fun y => (g ∘ f) y • _) x = _
  rw [δ_smul _ (hg.comp x hf.self_of_nhds) hc, d_pull_const hf b,
    smul_zero, add_zero, δ_smul_const _ hg, map_mul,
    LinearMap.id_apply, LinearMap.id_apply, pull_cov,
    fderiv_comp x (cdDiff hg) (cdDiff hf.self_of_nhds)]

lemma d_subst (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y)
    (ha : ContDiffAt ℝ ∞ a (f x)) :
    δ .id (subst f a) x = subst f (δ .id a) x := by
  let b (w : Word n) := fun y => coeff w (a y) • word w
  have e : a = fun y => ∑ w, b w y := funext fun y => (sum_word (a y)).symm
  have hc (w : Word n) := cdLinC (coeff w) ha
  have hb (w) : ContDiffAt ℝ ∞ (b w) (f x) := (hc w).smul contDiffAt_const
  have es : subst f a = fun y => ∑ w, subst f (b w) y := by
    funext y
    unfold subst
    rw [e, map_sum]
  rw [es, δ_sum _ (fun w _ => subst_cd hf.self_of_nhds (hb w)), e, subst,
    δ_sum _ (fun w _ => hb w), map_sum]
  exact Finset.sum_congr rfl fun w _ => d_subst_simple hf (hc w) _

end Blade
end OAI.AlgebraicGeometry.Langlands.Betti
