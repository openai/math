module

public import OAI.AlgebraicGeometry.Langlands.Betti.L.Tang.Angular

/-! # Curvature calculation -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L
open Form
open scoped ComplexConjugate ComplexOrder ContDiff

variable {X Y : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  {k n : ℕ}

/-- Curvature of a potential form. -/
def curl (a : Form X) : Form X := Complex.I • d a

lemma pull_curl {f : Y → X} (hf : Holo f) (a : Form X) :
    pull hf (curl a) = curl (pull hf a) := by
  rw [curl, curl, map_smul, pull_d]

namespace Beam

variable (b : Beam X k) {p : V n → X} {x : V n}

def tang (p : V n → X) (x : V n) : Tang n k :=
  ⟨b.z (p x), b.ne _, fderiv ℂ (b.z ∘ p) x⟩

lemma d_coord (hp : Plot p x) (i) :
    (b.tang p x).dz i = fderiv ℂ (fun v => b.z (p v) i) x := by
  have h1 := (b.holo_z.plot hp).analyticAt.differentiableAt.hasFDerivAt
  exact (((ContinuousLinearMap.proj i : V k →L[ℂ] ℂ).hasFDerivAt).comp x h1).fderiv.symm

lemma ev_dZ (hp : Plot p x) (i) :
    (d (b.Z i)).ev p x = Tang.cv ((b.tang p x).dz i) := by
  rw [Z, ev_d_c _ hp, d_coord _ hp,
    ((b.holo i).plot hp).analyticAtC.differentiableAt.fderiv_restrictScalars ℝ]
  rfl

lemma ev_ccZ (p : V n → X) (x : V n) (i) :
    (cc (b.Z i)).ev p x = conj ((b.tang p x).z i) • 1 := by
  rw [Z, ev_cc, ev_c, Blade.cc_smul, map_one]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma ev_alpha (hp : Plot p x) :
    b.alpha.ev p x = Tang.cv (b.tang p x).a := by
  rw [alpha, ev_c_mul, Tang.a]
  simp only [ev_sum, ev_mul, ev_dZ _ hp, ev_ccZ, smul_mul_assoc, one_mul,
    map_smul, map_sum]
  rfl

lemma ev_dT (hp : Plot p x) :
    (d b.T).ev p x = (b.tang p x).r •
      (Blade.cc (Tang.cv (b.tang p x).a) + Tang.cv (b.tang p x).a) := by
  rw [dT, T, ev_c_mul, ev_add, ev_cc, ev_alpha _ hp]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma swap (a : V n →L[ℂ] ℂ) :
    Blade.cc (Tang.cv a) * Tang.cv a = -(Tang.cv a * Blade.cc (Tang.cv a)) := by
  simp only [Tang.cv, LinearMap.coe_mk, AddHom.coe_mk, Blade.cc_cov]
  exact Blade.cov_swap _ _

lemma beta (hp : Plot p x) :
    -Complex.I • ((d b.T).ev p x * b.alpha.ev p x) =
      (b.tang p x).r • (b.tang p x).beta := by
  rw [ev_dT _ hp, ev_alpha _ hp, smul_mul_assoc, add_mul, swap,
    show Tang.cv (b.tang p x).a * Tang.cv (b.tang p x).a = 0 from Blade.cov_sq _,
    add_zero, neg_smul, smul_comm Complex.I]
  simp [Tang.beta]

set_option backward.isDefEq.respectTransparency.types false in
lemma curvature (hp : Plot p x) :
    (curl (-b.alpha)).ev p x = (b.tang p x).angular := by
  rw [Tang.decomp, eq_sub_iff_add_eq, Tang.std,
    ← smul_right_inj (b.tang p x).pos.ne',
    smul_smul, mul_inv_cancel₀ (b.tang p x).pos.ne', one_smul, add_comm, smul_add,
    ← beta _ hp, curl, ev_smul, map_neg, ev_neg, smul_neg, ← neg_smul,
    smul_comm (b.tang p x).r, ← smul_add]
  change _ • ((d b.T).ev p x * _ + b.t (p x) • _) = _
  rw [← ev_c_mul b.sm, ← ev_mul, ← ev_add, ← T, dalpha, Tang.euclidean]
  simp only [ev_sum, ev_mul, ev_cc, ev_dZ _ hp, swap, Finset.sum_neg_distrib, neg_smul,
    smul_neg, neg_neg]
  rfl

lemma blend {f : X → ℂ} (hf : PSmooth f) (hp : Plot p x) {a : ℂ}
    (hd : (d (c hf)).ev p x = a • (d b.T).ev p x) :
    (curl (c hf * -b.alpha)).ev p x =
    f (p x) • (b.tang p x).angular + (a * (b.tang p x).r) • (b.tang p x).beta := by
  rw [curl, d_c_mul, smul_add, ev_add, ev_smul, ev_mul, ev_neg, hd, mul_neg, smul_mul_assoc,
    ev_smul, ev_c_mul, smul_neg, ← neg_smul, smul_comm (-Complex.I), beta _ hp, smul_smul,
    smul_comm Complex.I, ← curvature _ hp, curl, ev_smul, add_comm]

lemma angular_top (b : Beam X n) (hp : Plot p x) :
    Blade.top (((curl (-b.alpha)) ^ n).ev p x) = 0 := by
  rw [ev_pow, curvature _ hp, Tang.angular_top]

lemma blend_top (b : Beam X n) {f : X → ℂ} (hf : PSmooth f)
    (hp : Plot p x) {a : ℂ} (hd : (d (c hf)).ev p x = a • (d b.T).ev p x) :
    Blade.top (((curl (c hf * -b.alpha)) ^ n).ev p x) =
    f (p x) ^ (n - 1) * (a * (b.tang p x).r) * Blade.top ((b.tang p x).std ^ n) := by
  rw [ev_pow, blend _ _ hp hd, Tang.blend]

lemma kaehler {i : Fin k} (hone : ∀ y, b.z y i = 1)
    (hi : ∀ n, ∀ e : Patch X n, ∀ x ∈ e.source,
      Function.Injective (fderiv ℂ (b.z ∘ e) x)) :
    Kaehler (curl (-b.alpha)) where
  closed := by rw [curl, map_smul, d_d, smul_zero]
  real := ext fun _ _ _ hp => by rw [ev_cc, curvature _ hp, Tang.real]
  mixed _ _ _ hp := by rw [curvature _ hp]; exact Tang.mixed' _
  pos e x hx := by
    rw [curvature _ (e.plot hx)]
    apply (Tang.positive _ _).pos
    apply (b.tang e x).faithful (i := i) (hi _ e x hx)
    · change b.z (e x) i ≠ 0
      simp [hone]
    · rw [d_coord _ (e.plot hx)]
      simp [hone]

end Beam
end OAI.AlgebraicGeometry.Langlands.Betti.L
