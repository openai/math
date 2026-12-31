module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.FieldTheory.Langlands.Fixed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From alternating trace to individual traces via weights

Cayley–Hamilton separates the twisted power traces in distinct cohomological
degrees. This doesn't require semisimplicity, finite order of the twisting
operators, or even that they commute with Frobenius. We also descend from
coefficient-field comparisons to rational compatibility.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open FieldTheory.Langlands NumberTheory.Langlands

open Polynomial

/-! ## Linear algebra of power traces -/

namespace TraceSeparation

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (ι : K ≃+* ℂ) (φ g : Module.End K V)

private def func : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ι (LinearMap.trace K V (g * aeval φ (p.map ι.symm.toRingHom)))
  map_add' := by intros; simp [mul_add]
  map_smul' := by
    intro c p
    simp [smul_eq_C_mul, ← Algebra.smul_def]

omit [FiniteDimensional K V] in
private lemma func_X_pow (n : ℕ) :
    func ι φ g (X ^ n) = ι (LinearMap.trace K V (g * φ ^ n)) := by
  simp [func]

private lemma func_dvd (p : ℂ[X]) (h : φ.charpoly.map ι.toRingHom ∣ p) :
    func ι φ g p = 0 := by
  obtain ⟨p, rfl⟩ := h
  simp [func, map_map, LinearMap.aeval_self_charpoly]

private theorem isolate (s : Finset ℕ) (f : ℕ → ℂ[X] →ₗ[ℂ] ℂ) (p : ℕ → ℂ[X])
    (hkill : ∀ i ∈ s, ∀ q, p i ∣ q → f i q = 0)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (p i) (p j))
    (hsum : ∀ n : ℕ, 0 < n → ∑ i ∈ s, f i (X ^ n) = 0)
    (i : ℕ) (hi : i ∈ s) (n : ℕ) (hn : 0 < n) :
    f i (X ^ n) = 0 := by
  have all (q : ℂ[X]) : (∑ i ∈ s, f i) (q * X ^ n) = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul,
        LinearMap.sum_apply, hsum _ (Nat.add_pos_right k hn), smul_zero]
  let P := ∏ j ∈ s.erase i, p j
  have hcop : IsCoprime (p i) P := by
    apply IsCoprime.prod_right
    intro j hj
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact hsep i hi j hj hne.symm
  obtain ⟨a, b, hab⟩ := hcop
  rw [← one_mul (X ^ n), ← hab, add_mul, map_add, show f i (a * p i * X ^ n) = 0 from
    hkill i hi _ (dvd_mul_of_dvd_left (dvd_mul_left ..) _), zero_add]
  have h := all (b * P)
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem i hi] at h
  · exact h
  · intro j hj hne
    have : p j ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨hne, hj⟩)
    exact hkill j hj _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right this _) _)

private lemma norm_of_aeval (b : ℝ) (h : ∀ z ∈ φ.charpoly.roots, ‖ι z‖ = b)
    (z : ℂ) (hz : aeval z (φ.charpoly.map ι.toRingHom) = 0) :
    ‖z‖ = b := by
  obtain ⟨z, rfl⟩ := ι.surjective z
  exact h z <| (mem_roots φ.charpoly_monic.ne_zero).mpr <|
    (isRoot_map_iff ι.toRingHom.injective).mp (by simpa [IsRoot] using hz)

end TraceSeparation

open TraceSeparation

/-- Recover equality of individual twisted power traces from equality of
alternating traces when eigenvalues in distinct degrees have distinct sizes. -/
public theorem twistedPowerTrace_eq
    {K K' : Type} [Field K] [Field K'] (ι : K ≃+* ℂ) (ι' : K' ≃+* ℂ)
    (V : ℕ → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)]
    (V' : ℕ → Type) [∀ i, AddCommGroup (V' i)] [∀ i, Module K' (V' i)]
    [∀ i, FiniteDimensional K' (V' i)]
    (φ g : ∀ i, Module.End K (V i)) (φ' g' : ∀ i, Module.End K' (V' i))
    (s : Finset ℕ) (b : ℕ → ℝ) (hb : Function.Injective b)
    (h : ∀ i ∈ s, ∀ z ∈ (φ i).charpoly.roots, ‖ι z‖ = b i)
    (h' : ∀ i ∈ s, ∀ z ∈ (φ' i).charpoly.roots, ‖ι' z‖ = b i)
    (halt : ∀ n : ℕ, 0 < n →
      (∑ i ∈ s, (-1) ^ i * ι (LinearMap.trace _ _ (g i * φ i ^ n))) =
      ∑ i ∈ s, (-1) ^ i * ι' (LinearMap.trace _ _ (g' i * φ' i ^ n)))
    (i : ℕ) (hi : i ∈ s) (n : ℕ) (hn : 0 < n) :
    ι (LinearMap.trace _ _ (g i * φ i ^ n)) =
      ι' (LinearMap.trace _ _ (g' i * φ' i ^ n)) := by
  let f i := (-1 : ℂ) ^ i • (func ι (φ i) (g i) - func ι' (φ' i) (g' i))
  let p i := (φ i).charpoly.map ι.toRingHom * (φ' i).charpoly.map ι'.toRingHom
  have hnorm (i) (hi : i ∈ s) (z : ℂ) (hz : aeval z (p i) = 0) : ‖z‖ = b i := by
    unfold p at hz
    rw [map_mul, mul_eq_zero] at hz
    exact hz.elim (norm_of_aeval _ _ _ (h i hi) z) (norm_of_aeval _ _ _ (h' i hi) z)
  suffices f i (X ^ n) = 0 by simpa [f, func_X_pow, sub_eq_zero] using this
  refine isolate s f p ?_ ?_ ?_ i hi n hn
  · intro i _ q hq
    unfold f
    unfold p at hq
    rw [LinearMap.smul_apply, LinearMap.sub_apply,
      func_dvd _ _ _ _ ((dvd_mul_right ..).trans hq),
      func_dvd _ _ _ _ ((dvd_mul_left ..).trans hq), sub_self, smul_zero]
  · intro i hi j hj hne
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro z
    by_contra! h
    exact hne (hb ((hnorm i hi z h.1).symm.trans (hnorm j hj z h.2)))
  · intro n hn
    simpa [f, func_X_pow, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using halt n hn

private theorem rat_of_compare {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime]
    (x : QpBar l) (x' : QpBar l')
    (h : ∀ (ι : QpBar l ≃+* ℂ) (ι' : QpBar l' ≃+* ℂ), ι x = ι' x') :
    ∃ t : ℚ, x = (t : QpBar l) ∧ x' = (t : QpBar l') := by
  obtain ⟨ι⟩ := exists_padic_complex_equiv l
  obtain ⟨ι'⟩ := exists_padic_complex_equiv l'
  obtain ⟨t, ht⟩ := mem_complex_range_of_fixed (algebraMap ℚ ℂ) (ι x)
    fun e _ => (h (ι.trans e) ι').trans (h ι ι').symm
  refine ⟨t, ι.injective ?_, ι'.injective ?_⟩
  · rwa [map_ratCast, eq_comm]
  · rwa [← h ι ι', map_ratCast, eq_comm]

/-! ## Application to geometric cohomology -/

@[expose] public section

open Filter CategoryTheory

variable [Cohomology] [FiniteDimensionality]

namespace Var

variable {F : Type} [Field F] [NumberField F] (X : Var F)
variable (l : ℕ) [Fact l.Prime] (l' : ℕ) [Fact l'.Prime]

def twistedTrace (g : ∀ i, Module.End (QpBar l) (X.rep l i))
    (i : ℕ) (v : FinPlace F) (n : ℕ) : QpBar l :=
  LinearMap.trace _ _ (g i * (X.rep l i).ρ (v.gFrob ^ n))

/-- Upgrade alternating to degreewise trace compatibility. -/
theorem compatible_of_alternating [GlobalPure]
    (g : ∀ i, Module.End (QpBar l) (X.rep l i))
    (g' : ∀ i, Module.End (QpBar l') (X.rep l' i))
    (s : Finset ℕ)
    (h : ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ t : ℚ,
      ∑ i ∈ s, (-1) ^ i * X.twistedTrace l g i v n = t ∧
      ∑ i ∈ s, (-1) ^ i * X.twistedTrace l' g' i v n = t)
    (i : ℕ) (hi : i ∈ s) :
    ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ t : ℚ,
      X.twistedTrace l g i v n = t ∧ X.twistedTrace l' g' i v n = t := by
  let b (v : FinPlace F) (i : ℕ) := (v.q : ℝ) ^ ((i : ℝ) / 2)
  have hp (l) [Fact (Nat.Prime l)] : ∀ᶠ v : FinPlace F in cofinite,
      ∀ i ∈ s, ∀ (ι : QpBar l ≃+* ℂ), ∀ z ∈ (X.rep l i).gFrobRoots v, ‖ι z‖ = b v i :=
    (eventually_all_finset s).mpr (fun i _ => GlobalPure.pure X l i)
  filter_upwards [h, hp l, hp l'] with v hv h₁ h₂
  intro n hn
  apply rat_of_compare
  intro ι ι'
  have hm : StrictMono (b v) := fun i j hij =>
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast v.one_lt_q)
      ((div_lt_div_iff_of_pos_right (by norm_num)).mpr (by exact_mod_cast hij))
  simp only [twistedTrace, map_pow]
  refine twistedPowerTrace_eq ι ι' _ _
    (fun i => (X.rep l i).ρ v.gFrob) g (fun i => (X.rep l' i).ρ v.gFrob) g'
    s (b v) hm.injective (fun i hi => h₁ i hi ι) (fun i hi => h₂ i hi ι') ?_ i hi n hn
  intro m hm
  obtain ⟨t, ht, ht'⟩ := hv m hm
  refine Eq.trans (b := (t : ℂ)) ?_ (Eq.symm ?_)
  · simpa [twistedTrace] using congrArg ι ht
  · simpa [twistedTrace] using congrArg ι' ht'

end Var

/-- Input of alternating trace compatibility outside finite places.
Allows cohomology in any bounded range; formulated without explicit bounds. -/
class GlobalAlternatingTrace : Prop where
  compatible {F : Type} [Field F] [NumberField F] (X : Var F)
    (g : End X.obj) (hg : IsOfFinOrder g)
    (l : ℕ) [Fact l.Prime] (l' : ℕ) [Fact l'.Prime] :
    ∀ᶠ d : ℕ in atTop,
      ∀ᶠ v : FinPlace F in cofinite, ∀ n : ℕ, 0 < n → ∃ t : ℚ,
        ∑ i ∈ Finset.range d, (-1) ^ i * X.traceFrob l i g v n = t ∧
        ∑ i ∈ Finset.range d, (-1) ^ i * X.traceFrob l' i g v n = t

theorem globalTrace_of_alternating [GlobalPure] [GlobalAlternatingTrace] : GlobalTrace where
  compatible X i g hg l _ l' _ := by
    obtain ⟨d, hi, h⟩ := ((eventually_gt_atTop i).and
      (GlobalAlternatingTrace.compatible X g hg l l')).exists
    exact X.compatible_of_alternating l l'
      (fun i => (Var.repMap l i g).toLinearMap) (fun i => (Var.repMap l' i g).toLinearMap)
      (Finset.range d) h i (Finset.mem_range.mpr hi)

end

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
