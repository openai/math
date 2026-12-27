module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral changes of Weierstrass equation

Let $R$ be integrally closed in $K$. For a change of coordinates over $K$
between two Weierstrass equations over $R$, if $u$ belongs to $R$ then so
do $r,s,t$. Thus when $u$ is a unit of $R$, the whole change of coordinates
descends to $R$. In particular this applies when both equations have unit
discriminant.

The proof uses a monic quartic for $r$ and monic quadratics for $s$ and $t$.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation

open _root_.WeierstrassCurve Polynomial

variable {R : Type*} {K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsIntegrallyClosedIn R K]

private lemma quartic (a b c : R) (x : K)
    (hx : x ^ 4 = algebraMap R K a * x ^ 2 + algebraMap R K b * x + algebraMap R K c) :
    ∃ r, algebraMap R K r = x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

private lemma quadratic (a b : R) (x : K)
    (hx : x ^ 2 = algebraMap R K a * x + algebraMap R K b) :
    ∃ r, algebraMap R K r = x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X ^ 2 - (C a * X + C b), ?_, ?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

variable {W W' : WeierstrassCurve R} {v : VariableChange K}

private lemma clear_pow (u : Kˣ) (n : ℕ) (x : K) :
    (u : K) ^ n * ((u⁻¹ : Kˣ).val ^ n * x) = x :=
  (u ^ n).mul_inv_cancel_left x

theorem exists_rst_of_scale_mem
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a, algebraMap R K a = v.u) :
    (∃ r, algebraMap R K r = v.r) ∧
    (∃ s, algebraMap R K s = v.s) ∧
    (∃ t, algebraMap R K t = v.t) := by
  obtain ⟨a, ha⟩ := hu
  have hex : ∃ r, algebraMap R K r = v.r := by
    apply quartic W.b₄ (2 * W.b₆ + a ^ 6 * W'.b₆) (W.b₈ - a ^ 8 * W'.b₈)
    simp only [map_add, map_mul, map_ofNat, map_pow, map_sub, ha]
    rw [← map_b₄, ← map_b₆, ← map_b₆, ← map_b₈, ← map_b₈, ← h,
      variableChange_b₆, clear_pow, variableChange_b₈, clear_pow]
    ring
  refine ⟨hex, ?_⟩
  obtain ⟨r, hr⟩ := hex
  constructor
  · apply quadratic (-W.a₁) (W.a₂ + 3 * r - a ^ 2 * W'.a₂)
    simp only [map_add, map_mul, map_ofNat, map_pow, map_sub, map_neg, ha, hr]
    rw [← map_a₁, ← map_a₂, ← map_a₂, ← h, variableChange_a₂, clear_pow]
    ring
  · apply quadratic (-W.a₃ - r * W.a₁) (W.a₆ + r * W.a₄ + r ^ 2 * W.a₂ + r ^ 3 - a ^ 6 * W'.a₆)
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, ha, hr]
    rw [← map_a₃, ← map_a₁, ← map_a₆, ← map_a₄, ← map_a₂, ← map_a₆,
      ← h, variableChange_a₆, clear_pow]
    ring

theorem exists_lift_of_scale_mem_units
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hu : ∃ a : Rˣ, algebraMap R K a = v.u) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨t, ht⟩⟩ := exists_rst_of_scale_mem h ⟨a, ha⟩
  let w : VariableChange R := ⟨a, r, s, t⟩
  have e : w.map (algebraMap R K) = v := VariableChange.ext (Units.ext ha) hr hs ht
  refine ⟨w, e, WeierstrassCurve.map_injective (IsIntegralClosure.algebraMap_injective R R K) ?_⟩
  beta_reduce
  rw [← map_variableChange, e, h]

private lemma integral_of_ratio {a b : R} (ha : IsUnit a) {u : Kˣ} {n : ℕ} (hn : 0 < n)
    (h : algebraMap R K a = ((u⁻¹ : Kˣ).val) ^ n * algebraMap R K b) :
    ∃ c, algebraMap R K c = u := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  apply IsIntegral.of_pow hn
  apply IsIntegrallyClosedIn.isIntegral_iff.mpr
  refine ⟨b * (ha.unit⁻¹ : Rˣ), ?_⟩
  have : (u : K) ^ n * algebraMap R K a = algebraMap R K b := by rw [h, clear_pow]
  rw [map_mul, ← this, mul_assoc, ← map_mul,
    show a * (ha.unit⁻¹ : Rˣ) = 1 from ha.unit.mul_inv, map_one, mul_one]

lemma scale_mem_of_semistable
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (h' : IsUnit W'.Δ ∨ IsUnit W'.c₄) :
    ∃ a, algebraMap R K a = v.u := by
  rcases h' with h' | h'
  · apply integral_of_ratio (b := W.Δ) h' (show 0 < 12 by decide)
    rw [← map_Δ, ← h, variableChange_Δ, map_Δ]
  · apply integral_of_ratio (b := W.c₄) h' (show 0 < 4 by decide)
    rw [← map_c₄, ← h, variableChange_c₄, map_c₄]

theorem exists_lift_of_semistable
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K))
    (hW : IsUnit W.Δ ∨ IsUnit W.c₄) (hW' : IsUnit W'.Δ ∨ IsUnit W'.c₄) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' := by
  apply exists_lift_of_scale_mem_units h
  obtain ⟨a, ha⟩ := scale_mem_of_semistable h hW'
  have hi : v⁻¹ • W'.map (algebraMap R K) = W.map (algebraMap R K) := by
    rw [← h, inv_smul_smul]
  obtain ⟨b, hb⟩ := scale_mem_of_semistable hi hW
  have he : a * b = 1 := by
    apply IsIntegralClosure.algebraMap_injective R R K
    rw [map_mul, map_one, ha, hb]
    exact v.u.mul_inv
  exact ⟨⟨a, b, he, (mul_comm _ _).trans he⟩, ha⟩

theorem exists_lift_of_isElliptic [W.IsElliptic] [W'.IsElliptic]
    (h : v • W.map (algebraMap R K) = W'.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • W = W' :=
  exists_lift_of_semistable h (.inl W.isUnit_Δ) (.inl W'.isUnit_Δ)

end OAI.ArithmeticGeometry.WeierstrassCurve.IntegralEquation
