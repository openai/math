module

public import OAI.NumberTheory.Langlands.Arch.Spherical.Iwasawa
public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.MGL.Ratios
import OAI.NumberTheory.Langlands.Arch.Spherical.Lp
import OAI.NumberTheory.Langlands.WhittakerScale

/-!
# Sharp estimate for the spherical function

Its Harish-Chandra integral also has an open-cell expression. There,
for the two weights P(u), P(ua), we have strong integrability of the
first and a uniform bound on the second. Interpolation with its L² norm
yields the sharp bound, up to epsilon-power loss.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MeasureTheory.Langlands

open MGL Blocks Real _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ} [MeasurableSpace K] [BorelSpace K]

/-- Harish-Chandra's spherical function. -/
def Xi (g : MGL n K) := ∫ k : maxK n K, P (k.val * g) ∂haarProb _

lemma Xi_nonneg (g : MGL n K) : 0 ≤ Xi g :=
  integral_nonneg fun _ => (P_pos _).le

lemma Xi_one : Xi (1 : MGL n K) = 1 := by simp [Xi, P_k]

lemma mean_ratio (g z : MGL n K) :
    ∫ k : maxK n K, P (z * k.val * g) / P z ∂haarProb _ = Xi g := by
  obtain ⟨p,l,rfl⟩ := (ones n).iwasawa_lower z
  rw [Xi]
  conv_rhs => rw [← integral_mul_left_eq_self _ l]
  refine integral_congr_ae (.of_forall fun k => ?_)
  dsimp only
  rw [P_right, mul_assoc p.val, mul_assoc p.val, P_mul,
    mul_div_cancel_left₀ _ (P_pos _).ne', Subgroup.coe_mul]

variable [IsArch K] [HasArchCell]

private lemma pairing :
    ∃ μ : Measure (unip n K), μ.IsHaarMeasure ∧ ∀ g h : MGL n K,
      Integrable (fun u : unip n K => P (u.val * g) * P (u.val * h)) μ ∧
      ∫ u : unip n K, P (u.val * g) * P (u.val * h) ∂μ = Xi (g⁻¹ * h) := by
  obtain ⟨μ,hμ,H⟩ := (cellProps (ones n) K).measure
  refine ⟨μ,hμ,fun g h => ?_⟩
  let s := (ones n).lowerSpec K
  let f (x : MGL n K) : ℂ := ↑(P (x * g) * P (x * h))
  have c : Continuous f := by unfold f; fun_prop
  have e p x : f (s.emb p * x) = (s.half p : ℂ)^2 * f x := by
    change f (p.val * x) = _
    unfold f
    rw [mul_assoc,mul_assoc,P_mul,P_mul,P_b]
    push_cast
    dsimp [s]
    ring
  obtain ⟨i,d⟩ := H f c e
  constructor
  · exact i.re
  · apply Complex.ofReal_injective
    rw [Xi, ← integral_complex_ofReal, ← integral_complex_ofReal]
    change (∫ u, f u.val ∂μ) = _
    have : CompactSpace s.K := s.compact
    rw [← d, ← s.kMean_shift c e g⁻¹, s.kMean_eq]
    refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp [f]
    erw [inv_mul_cancel_right, mul_assoc, P_k, one_mul]

lemma Xi_inv (g : MGL n K) : Xi g⁻¹ = Xi g := by
  obtain ⟨μ,-,h⟩ := pairing (n:=n) (K:=K)
  have i := (h g 1).2
  have j := (h 1 g).2
  rw [mul_one] at i
  rw [inv_one, one_mul] at j
  rw [← i, ← j]
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

omit [HasArchCell] in
private lemma interpolate {x y A θ : ℝ} (xp : 0 < x) (yp : 0 < y)
    (ya : y ≤ A) (θp : 0 < θ) (θ1 : θ ≤ 1) :
    x * y ≤ A^(1 - θ) * (x ^ (1/(1 - θ/2)) + y * y) := by
  let p := 1/(1 - θ/2)
  have t : 0 < 1 - θ/2 := by linarith
  have e : p * (1 - θ/2) = 1 := div_mul_cancel₀ _ t.ne'
  have b := Real.geom_mean_le_arith_mean2_weighted t.le (show 0 ≤ θ/2 by positivity)
    (show 0 ≤ x ^ p by positivity) (show 0 ≤ y ^ (2:ℝ) by positivity) (by ring)
  rw [← Real.rpow_mul xp.le, e, Real.rpow_one, ← Real.rpow_mul yp.le,
    show 2 * (θ / 2) = θ by ring, Real.rpow_two, pow_two] at b
  calc
    _ = y ^ (1 - θ) * (x * y ^ θ) := by
      rw [mul_left_comm _ x, ← Real.rpow_add yp, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := by
      apply mul_le_mul (Real.rpow_le_rpow yp.le ya (sub_nonneg.mpr θ1)) _ (by positivity)
        (Real.rpow_nonneg (yp.le.trans ya) _)
      refine b.trans (add_le_add ?_ ?_)
      all_goals exact mul_le_of_le_one_left (by positivity) (by linarith)

omit [IsArch K] [HasArchCell] in
private lemma bound_arg (a : Fin n → Kˣ) (u : unip n K) :
    P (u.val * (diag a)⁻¹) ≤ √(borelDelta a) := by
  let p : (ones n).lower K := ⟨_,diagonal_lower a⁻¹⟩
  have v := P_unip (K:=K) ⟨_,diag_conj_unip a u.property⟩
  rw [show u.val * (diag a)⁻¹ = p.val * (diag a * u.val * (diag a)⁻¹) by
    simp [p,mul_assoc], P_mul]
  refine (mul_le_of_le_one_right (P_pos _).le v).trans ?_
  change P (diag _) ≤ _
  rw [P_diag, map_inv, Real.sqrt_inv, inv_inv]

omit [MeasurableSpace K] [BorelSpace K] [IsArch K] [HasArchCell] in
private lemma gain (a : Fin n → Kˣ) {θ ε : ℝ} (θp : 0 < θ) (loss : n*θ ≤ ε) :
    √(borelDelta a) ^ (1 - θ) ≤ √(borelDelta a) * diagWeight a ^ ε := by
  have b := sqrt_borelDelta_le a⁻¹
  rw [map_inv, Real.sqrt_inv, diagWeight_inv] at b
  have s := Real.sqrt_pos.mpr (borelDelta_pos a)
  rw [sub_eq_add_neg, Real.rpow_add s, Real.rpow_one, Real.rpow_neg s.le,
    ← Real.inv_rpow s.le]
  gcongr
  refine (Real.rpow_le_rpow (by positivity) b θp.le).trans ?_
  rw [← Real.rpow_natCast_mul (diagWeight_pos _).le]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_diagWeight _) loss

theorem Xi_estimate {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ a : Fin n → Kˣ,
      Xi (diag a) ≤ C * (√(borelDelta a) * diagWeight a ^ ε) := by
  let θ := min 1 (ε / (n+1))
  have θp : 0 < θ := by unfold θ; positivity
  have θ1 : θ ≤ 1 := min_le_left ..
  have loss : n*θ ≤ ε := by
    have : θ * (n+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    linarith
  let p := 1 / (1 - θ/2)
  have hp : 1 < p := by unfold p; rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨μ,hμ,h⟩ := pairing (K:=K) (n:=n)
  let C := (∫ u, P u.val ^ p ∂μ) + 1
  have c : 0 ≤ C := add_nonneg (integral_nonneg fun u => Real.rpow_nonneg (P_pos _).le _) zero_le_one
  refine ⟨C,c, fun a => ?_⟩
  let g := (diag a)⁻¹
  obtain ⟨i,e⟩ := h 1 g
  simp only [mul_one,inv_one,one_mul] at i e
  rw [← Xi_inv, ← e, mul_comm C]
  obtain ⟨j,d⟩ := h g g
  rw [inv_mul_cancel,Xi_one] at d
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (gain a θp loss) c)
  unfold C
  have l := integrable_unip μ hp
  conv_rhs => enter [2,2]; rw [← d]
  rw [← integral_add l j, ← integral_const_mul]
  exact integral_mono i ((l.add j).const_mul _) fun u =>
    interpolate (P_pos _) (P_pos _) (bound_arg a u) θp θ1

end OAI.NumberTheory.Langlands.Arch.Spherical
