module

public import OAI.NumberTheory.BSD.C06.Pair.Normalize
import OAI.NumberTheory.BSD.C06.Pair.Row
import OAI.NumberTheory.BSD.C06.Poly.Change
import OAI.NumberTheory.BSD.AG.Widths.Pull
import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Normalized pair polynomials

Effect of the normalization on evaluations (including the unit of length),
support, positivity and derivatives. In particular mixed dual directions
that vanish before still vanish afterward.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Pair
open scoped ComplexOrder
open EP FMat

public section
variable {δ s : ℚ} {c : Color} {ι : Type} (S : Span c ι) (x : Single δ s)

lemma star_normalizer : star (normalizer S x) = normalizer S x :=
  (S.diag_good _ _).herm

private lemma real : RealSubst (normalizer S x) :=
  (normalizer_good S x).toRealSubst

private lemma star_real : RealSubst (star (normalizer S x)) := by
  rw [star_normalizer]
  exact real S x

variable [Fintype ι]

lemma normalize_on (P : Poly) : (normalize S x P).On S.scope := by
  rw [normalize_eq]
  exact (pre_on (real S x) (normalizer_in S x).1 P).smul _

lemma normalize_eval (P : Poly) (W : Width) :
    normalize S x P W =
      (x.unit (Fintype.card ι))⁻¹ * P (pullW (normalizer S x) W) := by
  rw [normalize_eq, Poly.smul_apply, pre_star (real S x) (star_real S x)]

lemma unit_mul_normalize (P : Poly) (W : Width) :
    x.unit (Fintype.card ι) * normalize S x P W = P (pullW (normalizer S x) W) := by
  rw [normalize_eval, mul_inv_cancel_left₀ (x.unit_pos _).ne']

lemma unit_mul_normalize_diag (P : Poly) (a b) :
    x.unit (Fintype.card ι) * normalize S x P (S.diag a b) =
      P (S.diag (s • a) ((x.r * s) • b)) := by
  rw [unit_mul_normalize, pullW_diag]

lemma normalize_nonneg {P : Poly} {W : Width}
    (h : P.Nonneg (pullW (normalizer S x) W)) :
    (normalize S x P).Nonneg W := by
  intro V hv hv0
  rw [normalize_eval, pullW_add]
  exact mul_nonneg (inv_nonneg.mpr (x.unit_pos _).le)
    (h (hv.pullW (real S x)) (conj_nonneg hv0 _))

lemma normalize_nonneg_diag {P : Poly} {a b}
    (h : P.Nonneg (S.diag (s • a) ((x.r * s) • b))) :
    (normalize S x P).Nonneg (S.diag a b) := by
  apply normalize_nonneg
  rwa [pullW_diag]

lemma D_normalize (P : Poly) (W : Width) :
    D W • normalize S x P =
      normalize S x (D (pullW (normalizer S x) W) • P) := by
  rw [normalize_eq, normalize_eq,
    smul_comm (D W), D_pre_star (real S x) (star_real S x)]

lemma u_normalize_y (P : Poly) {v : MarkRow} (hv : v.support ⊆ S.y.scope) :
    u v • normalize S x P = (s : ℝ) • normalize S x (u v • P) := by
  rw [u, D_normalize, pullW_y S x (In.outer hv), map_smul D,
    smul_assoc, map_smul]

lemma u_normalize_z (P : Poly) {v : MarkRow} (hv : v.support ⊆ S.z.scope) :
    u v • normalize S x P = ((x.r : ℝ) * s) • normalize S x (u v • P) := by
  rw [u, D_normalize, pullW_z S x (In.outer hv), map_smul D,
    smul_assoc, map_smul]

lemma normalize_mixed_zero {P : Poly} {v w : MarkRow}
    (hv : v.support ⊆ S.y.scope) (hw : w.support ⊆ S.z.scope)
    (h : (u v * u w) • P = 0) :
    (u v * u w) • normalize S x P = 0 := by
  rw [mul_smul, u_normalize_z _ _ _ hw, smul_comm (u v),
    u_normalize_y _ _ _ hv, ← mul_smul (u v), h, map_zero, smul_zero, smul_zero]

end
end OAI.NumberTheory.BSD.C06.Pair
