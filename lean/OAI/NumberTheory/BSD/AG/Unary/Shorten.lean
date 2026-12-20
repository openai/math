module
public import OAI.NumberTheory.BSD.AG.Unary.Monomial
public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs
import OAI.NumberTheory.BSD.AG.Metric.Unary

/-!
# A splitting of the inclusion by sigma

Truncation in Weierstrass monomials.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness Module

variable (E : Geo) (n k : ℕ)

private def widen : Weight n ↪ Weight (n+k) where
  toFun i := ⟨i, by
    obtain ⟨h,h'⟩ := mem_weights.mp i.property
    exact mem_weights.mpr ⟨h.trans (Nat.le_add_right _ _), h'⟩⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z : Weight (n+k) => z.val) h)

private def shortenAux : Sects E 1 (n+k) →ₗ[ℂ] Sects E 1 n :=
  (basisS E n).equivFun.symm.toLinearMap.comp <|
    LinearMap.pi (fun i => (basisS E (n+k)).coord (widen n k i))

private theorem repr_aux (f : Sects E 1 (n+k)) (i) :
    (basisS E n).repr (shortenAux E n k f) i =
      (basisS E (n+k)).repr f (widen n k i) := by
  rw [← Basis.equivFun_apply]
  rw [shortenAux, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

/-- Truncate Weierstrass coefficients to degree n. Linearly extended on
all functions; only use on sections. -/
public def shortenS : (Pt → ℂ) →ₗ[ℂ] (Pt → ℂ) :=
  ((Sects E 1 n).subtype.comp (shortenAux E n k)).exists_extend.choose

private theorem aux (f : Sects E 1 (n+k)) :
    shortenS E n k f = shortenAux E n k f :=
  LinearMap.congr_fun ((Sects E 1 n).subtype.comp (shortenAux E n k)).exists_extend.choose_spec f

variable {E n k} {f : Pt → ℂ}

public theorem shortenS_mem (hf : f ∈ Sects E 1 (n+k)) :
    shortenS E n k f ∈ Sects E 1 n :=
  (aux E n k ⟨_,hf⟩).symm ▸ (shortenAux E n k ⟨_,hf⟩).property

public theorem shortenS_covariant {F} (hf : f ∈ Sects E 1 (n+k))
    (hc : Covariant (fun g => E.auto g) F f) :
    Covariant (fun g => E.auto g) F (shortenS E n k f) := by
  lift f to Sects E 1 (n+k) using hf
  rw [aux, basisS_covariant_iff]
  intro i
  rw [repr_aux]
  exact (basisS_covariant_iff ..).mp hc _

public theorem shortenS_mul (k) (hf : f ∈ Sects E 1 n) :
    shortenS E n k (sigmaS ^ k * f) = f := by
  let incl := (Sects E 1 n).subtype
  let L := (shortenS E n k).comp ((LinearMap.mulLeft ℂ (sigmaS ^ k)).comp incl)
  suffices L = incl from LinearMap.congr_fun this ⟨_,hf⟩
  apply (basisS E n).ext
  intro i
  change shortenS E n k (sigmaS ^ k * (basisS E n i).val) = (basisS E n i).val
  have he : sigmaS ^ k * (basisS E n i).val = (basisS E (n+k) (widen n k i)).val := by
    rw [basisS_apply, basisS_apply]
    have hp := (mem_weights.mp i.property).1
    rw [show n+k - (widen n k i).val = k + (n - i.val) by change n+k - i.val = _; omega,
      pow_add, ← mul_assoc, ← mul_assoc]
    rfl
  rw [he, aux]
  refine congrArg Subtype.val ((basisS E n).repr.injective (Finsupp.ext (fun j => ?_)))
  rw [repr_aux]
  simp [Finsupp.single_apply]

private theorem loss_weights (E : Geo) (n : ℕ) (w : World) :
    w.loss (Fintype.card (Weight n)) ≤ E.slack w ^ n := by
  cases w with
  | fin => exact one_le_pow₀ (E.one_le_slack _)
  | inf =>
    rw [World.loss_inf, Fintype.card_coe, E.slack_inf]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [weights]
    rw [card_weights hn]
    exact (show (n : ℝ) ≤ (2:ℝ)^n by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le).trans
      (pow_le_pow_left₀ (by norm_num) (le_max_left ..) _)

public theorem supS_shortenS (w : World) (hf : f ∈ Sects E 1 (n+k)) :
    supS E n w (shortenS E n k f) ≤ E.slack w ^ (10*(n+k)) * supS E (n+k) w f := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.add_zero] at *
    rw [show shortenS E n 0 f = f by simpa using shortenS_mul 0 hf]
    exact le_mul_of_one_le_left (supS_nonneg ..) (one_le_pow₀ (E.one_le_slack w))
  lift f to Sects E 1 (n+k) using hf
  let B := E.slack w ^ (4*(n+k)+2) * supS E (n+k) w f
  have hs := zero_le_one.trans (E.one_le_slack w)
  have hb : 0 ≤ B := mul_nonneg (pow_nonneg hs _) (supS_nonneg ..)
  have hb' : 0 ≤ B * E.slack w ^ (2*n) := mul_nonneg hb (pow_nonneg hs _)
  rw [aux]
  refine (supS_basis_le w (basisS E n) _ hb' (fun i => ?_)).trans ?_
  · rw [repr_aux]
    exact mul_le_mul
      (basisS_coeff_bound _ _ _ _ (feeS_le_supS w f.property) _)
      (supS_le (basisS_feeS E n w i)) (supS_nonneg ..) hb
  · refine (mul_le_mul_of_nonneg_right (loss_weights E n w) hb').trans ?_
    dsimp [B]
    rw [mul_right_comm _ (supS ..), ← pow_add, ← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (E.one_le_slack w) (by omega))
      (supS_nonneg ..)

end OAI.NumberTheory.BSD.AG
