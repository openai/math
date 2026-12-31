module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SitePrimitive
public import OAI.NumberTheory.Langlands.LFieldGroup
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.DiscriminantBound
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.Langlands.GFieldUnram
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Dyadic site fields

For `toric:packets`, `toric:search`: 2-power cyclotomic fields,
separation and unramifiedness at odd primes, degree and discriminant bounds.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot
open IntermediateField
variable {m n : ℕ} {ζ : DyadRoot}

def base (n : ℕ) : LField where
  subfield := adjoin ℚ (Set.range (fun z : grid n => eval z.1))
  finite := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

lemma mem_U_base {σ : AbsGal ℚ} :
    σ ∈ (base n).U ↔ ∀ ζ ∈ grid n, σ (eval ζ) = eval ζ := by
  rw [LField.mem_U]
  constructor
  · intro h ζ hζ
    have hm : eval ζ ∈ (base n).subfield :=
      subset_adjoin _ _ ⟨⟨ζ, hζ⟩, rfl⟩
    obtain ⟨x, hx⟩ := LField.mem_subfield.mp hm
    rw [← hx]; exact h x
  · intro h x
    suffices ∀ y ∈ (base n).subfield, σ y = y from this _ ((base n).emb_mem_subfield x)
    intro y hy
    induction hy using adjoin_induction with
    | mem y hy => obtain ⟨⟨z, hz⟩, rfl⟩ := hy; exact h _ hz
    | _ => simp_all

lemma base_normal (n : ℕ) : IsGalois ℚ (base n) := by
  apply (LField.normal_U_iff _).mp
  constructor
  intro σ hσ τ
  apply mem_U_base.mpr
  intro ζ hζ
  have e := mem_U_base.mp hσ _ ((galois_mem_grid τ⁻¹).mpr hζ)
  rw [eval_galois] at e
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e]
  exact τ.apply_symm_apply _

public section

def cyclo (n : ℕ) : GField := ⟨base n, base_normal n⟩

lemma over_cyclo (hζ : ζ ∈ grid n) : Over ζ (cyclo n).toLField :=
  subset_adjoin _ _ ⟨⟨ζ, hζ⟩, rfl⟩

lemma cyclo_le {F : LField} :
    (cyclo n).toLField ≤ F ↔ ∀ ζ ∈ grid n, Over ζ F :=
  ⟨fun h _ hz => h (over_cyclo hz),
    fun h => adjoin_le_iff.mpr (by rintro _ ⟨⟨z, hz⟩, rfl⟩; exact h _ hz)⟩

lemma cyclo_mono : Monotone cyclo := fun _ _ h =>
  cyclo_le.mpr (fun _ hz => over_cyclo (grid_mono h hz))

lemma mem_U_cyclo {σ : AbsGal ℚ} :
    σ ∈ (cyclo n).U ↔ ∀ ζ ∈ grid n, σ (eval ζ) = eval ζ := mem_U_base

lemma site_cyclo (P : Site) : ∃ n, P.Over (cyclo n).toLField := by
  cases P with
  | unit q ζ =>
    obtain ⟨n, h⟩ := exists_mem_grid ζ
    exact ⟨n, Site.over_unit.mpr (over_cyclo h)⟩
  | _ => exact ⟨0, by simp⟩

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open _root_.NumberField

lemma odd_eq_of_pow_two_pow {K : Type} [Field K] [NumberField K] (v : FinPlace K)
    (hp : v.p.val ≠ 2) {n : ℕ} {x y : 𝓞 K} (hu : IsUnit x)
    (hpow : x ^ (2 ^ n : ℕ) = y ^ (2 ^ n : ℕ)) (h : x - y ∈ v.asIdeal) : x = y := by
  induction n generalizing x y with
  | zero => simpa using hpow
  | succ n ih =>
    rw [pow_succ', pow_mul, pow_mul] at hpow
    have h2 : x ^ 2 = y ^ 2 := by
      apply ih (hu.pow _) hpow
      rw [sq_sub_sq]
      exact v.asIdeal.mul_mem_left _ h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2 | h2
    · exact h2
    rw [show y = -x by simp [h2], sub_neg_eq_add, ← two_mul] at h
    obtain ⟨u, rfl⟩ := hu
    have ha : (↑(2 : ℕ) : 𝓞 K) ∈ v.asIdeal := by
      simpa [mul_assoc] using v.asIdeal.mul_mem_right (↑u⁻¹ : 𝓞 K) h
    exact absurd ((Nat.prime_dvd_prime_iff_eq v.p.property Nat.prime_two).mp
      ((v.natCast_mem _).mp ha)) hp

variable {F : LField} {ζ η : DyadRoot}

namespace Site
open DyadRoot

lemma dist_dyad (v : FinPlace F) (hp : v.p.val ≠ 2)
    (hζ : DyadRoot.Over ζ F) (hη : DyadRoot.Over η F) (hne : ζ ≠ η) :
    dist v (ofDyad ζ) (ofDyad η) = 1 := by
  apply (dist_le_one ..).eq_or_lt.resolve_right
  intro hlt
  rw [dist, v.abv_int_lt_one_iff] at hlt
  simp only [det', num'_ofDyad, den'_ofDyad, mul_one] at hlt
  obtain ⟨m, hm⟩ := exists_mem_grid ζ
  obtain ⟨n, hn⟩ := exists_mem_grid η
  have e := odd_eq_of_pow_two_pow v hp hζ.isUnit
    ((hζ.pow_eq_one (grid_mono (le_max_left m n) hm)).trans
      (hη.pow_eq_one (grid_mono (le_max_right m n) hn)).symm) hlt
  exact hne (eval_injective (by rw [← hζ.emb_eval', ← hη.emb_eval', e]))

lemma contact_dyad (v : FinPlace F) (hp : v.p.val ≠ 2)
    (hζ : DyadRoot.Over ζ F) (hη : DyadRoot.Over η F) :
    contact v (ofDyad ζ) (ofDyad η) = 0 := by
  by_cases h : ζ = η
  · rw [h, contact_self]
  simp [contact, dist_dyad v hp hζ hη h]

end Site
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot

open _root_.NumberField

lemma Over.inertia {F : LField} {ζ} (h : Over ζ F) (v : FinPlace F) (hp : v.p.val ≠ 2)
    {σ : Gal(F/ℚ)} (hs : σ ∈ v.inertia ℚ) : σ (eval' F ζ) = eval' F ζ := by
  let x := eval' F ζ
  suffices x = σ • x from congrArg (fun y : 𝓞 F => (y : F)) this.symm
  obtain ⟨n, hn⟩ := exists_mem_grid ζ
  apply odd_eq_of_pow_two_pow v hp (n := n) h.isUnit
  · rw [← smul_pow', h.pow_eq_one hn, smul_one]
  · simpa using v.asIdeal.neg_mem (hs x)

lemma ramIdx_cyclo {n} (v : FinPlace (cyclo n)) (hp : v.p.val ≠ 2) : v.ramIdx ℚ = 1 := by
  rw [← v.card_inertia ℚ, Subgroup.card_eq_one]
  refine le_bot_iff.mp (fun σ hs => ?_)
  obtain ⟨σ, rfl⟩ := (cyclo n).surjective_proj σ
  rw [Subgroup.mem_bot, GField.proj_eq_one, mem_U_cyclo]
  intro ζ hζ
  rw [← (over_cyclo hζ).emb_eval', ← GField.emb_proj, (over_cyclo hζ).inertia v hp hs]

lemma absRamIdx_cyclo {n} (v : FinPlace (cyclo n)) (hp : v.p.val ≠ 2) :
    v.absRamIdx = 1 := by
  symm
  simpa [ramIdx_cyclo v hp] using FinPlace.absRamIdx_mul (K := ℚ) (w := v) rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot

lemma d_cyclo_le (n : ℕ) : (cyclo n).d ≤ 2 ^ n := by
  let e := eval.comp (grid n).subtype
  have : IsCyclic (grid n) :=
    isCyclic_of_injective_ringHom e (eval_injective.comp (grid n).subtype_injective)
  obtain ⟨ζ, h⟩ := IsCyclic.exists_monoid_generator (α := grid n)
  choose σ hσ using (cyclo n).surjective_proj
  rw [← (cyclo n).card_G, ← card_grid n]
  apply Nat.card_le_card_of_injective
    (fun g => ⟨galois (σ g) ζ.1, (galois_mem_grid _).mpr ζ.2⟩)
  intro g₁ g₂ he
  rw [← inv_mul_eq_one, ← hσ g₁, ← hσ g₂, ← map_inv, ← map_mul,
    GField.proj_eq_one, mem_U_cyclo]
  intro η hη
  rw [AlgEquiv.mul_apply]
  apply (σ g₁).injective
  refine ((σ g₁).apply_symm_apply _).trans ?_
  rw [← eval_galois, ← eval_galois]
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp (h ⟨η, hη⟩)
  have he' : galois (σ g₁) ζ.1 = galois (σ g₂) ζ.1 := congrArg Subtype.val he
  have hk' : ζ.1 ^ k = η := congrArg Subtype.val hk
  rw [← hk', map_pow, map_pow (galois _), he']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot

open _root_.NumberField Real

lemma unram_cyclo (n : ℕ) {v : FinPlace ℚ} (hp : v.p.val ≠ 2) : v.Unram (cyclo n) := by
  intro w hw
  apply ramIdx_cyclo
  rwa [← hw, w.p_restrict] at hp

variable [PNT.DiscBound]

omit [PNT.DiscBound] in
private lemma log_rd (F : GField) : log (rootDiscr F) = PNT.logRD F := by
  unfold PNT.logRD
  have : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [rootDiscr_def, Int.cast_abs, log_rpow this, div_eq_inv_mul]

set_option backward.isDefEq.respectTransparency.types false in
lemma rootDiscr_cyclo_le (n : ℕ) :
    log (rootDiscr (cyclo n)) ≤ log ((2 : ℝ) * 2 ^ n) := by
  rw [log_rd, mul_comm, log_mul (by positivity) (by norm_num)]
  have hu : UnramifiedOutside (cyclo n) {⟨2, Nat.prime_two⟩} :=
    fun _ hv => unram_cyclo n (fun he => hv (Finset.mem_singleton.mpr (Subtype.ext he)))
  refine (PNT.DiscBound.upper hu).trans (add_le_add ?_ (by simp))
  apply Real.log_le_log (by exact_mod_cast (cyclo n).d_pos)
  exact_mod_cast d_cyclo_le n

lemma rootDiscr_sup_cyclo_le_of_unram (F : GField) {S} (hF : UnramifiedOutside F S) :
    ∃ C, ∀ n, log (rootDiscr ↥(F ⊔ cyclo n)) ≤ log ((2 : ℝ) ^ n) + C := by
  classical
  let S' := insert (⟨2, Nat.prime_two⟩ : Nat.Primes) S
  refine ⟨log F.d + ∑ p ∈ S', log (p.val : ℝ), fun n => ?_⟩
  have hu : UnramifiedOutside ↥(F ⊔ cyclo n) S' := by
    intro v hv
    apply FinPlace.Unram.sup
    · exact hF v (fun he => hv (Finset.mem_insert_of_mem he))
    · exact unram_cyclo n (fun he => hv (Finset.mem_insert.mpr (Or.inl (Subtype.ext he))))
  rw [log_rd, ← add_assoc]
  refine (PNT.DiscBound.upper hu).trans (add_le_add ?_ le_rfl)
  rw [add_comm, ← log_mul (by exact_mod_cast F.d_pos.ne') (by positivity)]
  apply log_le_log (by exact_mod_cast (F ⊔ cyclo n).d_pos)
  exact_mod_cast (show (F ⊔ cyclo n).d ≤ F.d * 2 ^ n from
    (LField.d_sup_le _ _).trans (Nat.mul_le_mul_left _ (d_cyclo_le _)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.DyadRoot
