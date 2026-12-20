module

public import OAI.AlgebraicGeometry.Resolution.Arcs.FrameAction
public import OAI.RingTheory.AdditiveSubstitution.FormalSeries
public import OAI.RingTheory.Frobenius.Field
public import OAI.RingTheory.PowerSeries.Polynomial
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Decimation of unitriangular power series

For a unitriangular matrix `v` of formal series with `v(0) = 1`, suppose
`v(X)⁻¹ v(X + Y)` is polynomial in `X`. In characteristic `p`, there are
arbitrarily long gaps in the coefficients just before multiples of
sufficiently large powers `q` of `p`. Taking every `q`th coefficient gives
a formal homomorphism from the additive group. Its expansion by `X ↦ X^q`
times the truncation modulo `X^q` recovers `v`.

The companion modules `JetCancellation` and `PolynomialFactors` use
this splitting and the degree bounds below to construct polynomial
factors after additive substitutions.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Arcs.Decimation

open _root_.PowerSeries OAI.RingTheory.PowerSeries
open OAI.RingTheory OAI.RingTheory.Frobenius
open OAI.LinearAlgebra

universe u

section

variable {n : ℕ} {R : Type*} [CommRing R]

/-- A unitriangular series such that v(X)⁻¹ v(X+S) is polynomial in X. -/
def PolynomialTranslationRatio (v : Unitriangular n R⟦X⟧) : Prop :=
  ∀ i j, IsPolynomial (((Unitriangular.map (map C) v)⁻¹ * Unitriangular.map translate v) i j)

/-- A unitriangular series such that v(X+S) = v(X)v(S). -/
def FormalAdditiveHom (v : Unitriangular n R⟦X⟧) : Prop :=
  Unitriangular.map translate v = Unitriangular.map (map C) v * Unitriangular.map C v

theorem FormalAdditiveHom.polynomialTranslationRatio {v : Unitriangular n R⟦X⟧}
    (h : FormalAdditiveHom v) : PolynomialTranslationRatio v := by
  intro i j
  rw [show Unitriangular.map translate v = _ from h, inv_mul_cancel_left, Unitriangular.map_apply]
  exact isPolynomial_C _

end

/-- For a field of finite p-rank, the number of coordinates used to cancel
the first `m` coefficients of a formal homomorphism. -/
def jetCount (p n : ℕ) (k : Type*) [Field k] (m : ℕ) : ℕ :=
  m * (n * (n * (p ^ m) ^ (pRank p k).toNat))

/-- Explicit bound used when applying decimation to a formal homomorphism.
Only the uniformity of this bound matters. -/
@[no_expose] def degreeBound (p : ℕ) {n : ℕ} {ι : Type} [Fintype ι]
    (U : FrameAction.{u} n ι) (k : Type u) [Field k] (d : ℕ) : ℕ :=
  p ^ jetCount p n k (U.degree * (d + 1))

theorem degreeBound_eq (p : ℕ) {n : ℕ} {ι : Type} [Fintype ι]
    (U : FrameAction.{u} n ι) (k : Type u) [Field k] (d : ℕ) :
    degreeBound p U k d = p ^ jetCount p n k (U.degree * (d + 1)) := by
  unfold degreeBound
  rfl

/-!
## Coefficient gaps and splitting

`eventually_coefficientGap` gives the gaps in the coefficients.
`eventually_splitsAt` deduces the homomorphism identity in bidegrees
whose first component is divisible by `q`. This weaker identity suffices
for both `SplitsAt.formal_tail` and `SplitsAt.split`.
-/

open Filter

variable {k : Type*} [Field k] {n : ℕ} {v : Unitriangular n k⟦X⟧}

/-! ### Coefficients of translation identities -/

/-- Multiplicativity of v(X+Y) at bidegree (a,b). -/
def CoeffIdentity (v : Unitriangular n k⟦X⟧) (a b : ℕ) : Prop :=
  ∀ i j, (a + b).choose a * coeff (a + b) (v i j) =
    ∑ r, coeff a (v i r) * coeff b (v r j)

theorem formalAdditiveHom_iff_coeffIdentity : FormalAdditiveHom v ↔ ∀ a b, CoeffIdentity v a b := by
  simp only [FormalAdditiveHom, Unitriangular.ext_iff, Unitriangular.mul_apply,
    Unitriangular.map_apply,
    PowerSeries.ext_iff, coeff_coeff_translate, map_sum, coeff_mul_C,
    coeff_map, coeff_C_mul, CoeffIdentity]
  exact ⟨fun h a b i j => h i j a b, fun h i j a b => h a b i j⟩

theorem formalAdditiveHom_constantCoeff (h : FormalAdditiveHom v) :
    Unitriangular.map constantCoeff v = 1 := by
  apply mul_right_cancel (b := Unitriangular.map constantCoeff v)
  ext i j
  simpa [Unitriangular.mul_apply, coeff_zero_eq_constantCoeff] using
    (formalAdditiveHom_iff_coeffIdentity.mp h 0 0 i j).symm

/-- Multiplicativity whenever a is a multiple of q. -/
def SplitsAt (v : Unitriangular n k⟦X⟧) (q : ℕ) : Prop :=
  ∀ a b, CoeffIdentity v (q * a) b

theorem formalAdditiveHom_splitsAt (h : FormalAdditiveHom v) (q : ℕ) : SplitsAt v q :=
  fun _ => formalAdditiveHom_iff_coeffIdentity.mp h _

private def translationRatio (v : Unitriangular n k⟦X⟧) : Unitriangular n k⟦X⟧⟦X⟧ :=
  (Unitriangular.map (map C) v)⁻¹ * Unitriangular.map translate v

private theorem translationRatio_coeff_zero (h : Unitriangular.map constantCoeff v = 1) (i j) :
    coeff 0 (translationRatio v i j) = v i j := by
  have h₁ : Unitriangular.map constantCoeff (Unitriangular.map (map C) v) = 1 := by
    have hc : Unitriangular.map constantCoeff (Unitriangular.map (map C) v) =
        Unitriangular.map C (Unitriangular.map constantCoeff v) := rfl
    rw [hc, h, map_one]
  rw [coeff_zero_eq_constantCoeff, ← Unitriangular.map_apply, translationRatio,
    map_mul, map_inv, h₁, inv_one, one_mul]
  simp

private theorem coeff_translationRatio (v : Unitriangular n k⟦X⟧) (a b : ℕ) (i j) :
    (a + b).choose a * coeff (a + b) (v i j) =
      ∑ r, ∑ z ∈ Finset.antidiagonal a,
        coeff z.1 (v i r) * coeff b (coeff z.2 (translationRatio v r j)) := by
  have h : Unitriangular.map translate v = Unitriangular.map (map C) v * translationRatio v :=
    by simp [translationRatio]
  rw [← coeff_coeff_translate, ← Unitriangular.map_apply, h, Unitriangular.mul_apply]
  simp only [Unitriangular.map_apply, map_sum, coeff_mul a, coeff_map, coeff_C_mul]

private theorem degree_translationRatio (h : PolynomialTranslationRatio v) :
    ∃ d, ∀ i j, HasDegreeLE (translationRatio v i j) d := by
  obtain ⟨d, hd⟩ := exists_hasDegreeLE
    (v := fun ij : Fin n × Fin n => translationRatio v ij.1 ij.2) (fun _ => h ..)
  exact ⟨d, fun i j => hd (i, j)⟩

/-! ### Gaps

Write X,Y for the outer and inner variables. Suppose
P(X,Y) = v(X)⁻¹ v(X+Y) has X-degree at most d.
To force a certain coefficient at m ≡ -s mod p^t to vanish,
split m = a + b with a ≡ -p^e mod p^t and b = p^e - s,
where 0 < s < p^e (fixed) and t large. By Lucas,
the coefficient of v(X+Y) at bidegree (a,b) is that coefficient at m.
On the other hand, in v(X) P(X,Y) the relevant X-degrees used from v
are a-d to a, still within a fixed range before a multiple of p^t.
Only earlier columns are used, since b > 0. So induct on columns.

For a ≡ 0 mod p^t and any b instead, the same expansion now reduces
to the coefficient of v(X) P(0,Y) at bidegree (a,b),
since X-degrees a-d through a-1 of v contribute nothing.
This gives the cut condition for based v. -/

variable (p : ℕ) [Fact p.Prime] [CharP k p]

private theorem lucas (e a b : ℕ) :
    ((p ^ e * a + b).choose (p ^ e * a) : k) = ((a + b / p ^ e).choose a : k) := by
  have hp : 0 < p := NeZero.pos p
  rw [CharP.natCast_eq_natCast k p]
  induction e generalizing b with
  | zero => simp [Nat.ModEq.refl]
  | succ e ih =>
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [pow_succ', mul_assoc, Nat.mul_mod_right, Nat.choose_zero_right, one_mul,
      Nat.mul_add_div hp, Nat.mul_div_cancel_left _ hp, ← Nat.div_div_eq_div_mul]
    exact ih _

private theorem lucas_one {e a b : ℕ} (ha : p ^ e ∣ a) (hb : b < p ^ e) :
    ((a + b).choose a : k) = 1 := by
  obtain ⟨a, rfl⟩ := ha
  simp [lucas, Nat.div_eq_of_lt hb]

/-- The `N` coefficients immediately preceding each multiple of `q` vanish. -/
def CoefficientGap (f : k⟦X⟧) (q N : ℕ) : Prop :=
  ∀ m s, 0 < s → s ≤ N → q ∣ m + s → coeff m f = 0

theorem eventually_coefficientGap (h : PolynomialTranslationRatio v) (N : ℕ) :
    ∀ᶠ t in atTop, ∀ i j, CoefficientGap (v i j) (p ^ t) N := by
  obtain ⟨d, hd⟩ := degree_translationRatio h
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  induction j using WellFoundedLT.induction generalizing N with
  | ind j ih =>
    let e := N
    have he : N < p ^ e := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have ih' : ∀ᶠ t in atTop, ∀ r < j, CoefficientGap (v i r) (p ^ t) (p ^ e + d) :=
      eventually_all.mpr fun r => eventually_all.mpr fun hr => ih r hr _
    filter_upwards [eventually_ge_atTop e, ih'] with t ht hr
    intro m s hs hs' hm
    -- Use bidegree (a,b), reaching back to gaps in earlier columns.
    let a := m + s - p ^ e
    let b := p ^ e - s
    have hu := (pow_dvd_pow p ht).trans hm
    have hu' := Nat.le_of_dvd (by omega) hu
    rw [show m = a + b by omega, ← one_mul (coeff _ _), ← lucas_one p (a := a)
      (b := b) (Nat.dvd_sub hu dvd_rfl) (by omega), coeff_translationRatio]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun z hz => ?_
    rw [Finset.mem_antidiagonal] at hz
    rcases lt_trichotomy r j with hj | rfl | hj
    · rcases le_or_gt z.2 d with h' | h'
      · have hdiv : p ^ t ∣ z.1 + (p ^ e + z.2) :=
          (show z.1 + (p ^ e + z.2) = m + s by omega).symm ▸ hm
        rw [hr r hj _ _ (by omega) (by omega) hdiv, zero_mul]
      · rw [hd r j z.2 h', map_zero, mul_zero]
    · rw [Unitriangular.diag_one, coeff_one]; split <;> simp [coeff_one, show b ≠ 0 by omega]
    · simp [(translationRatio v).below_diag_zero hj]

theorem eventually_splitsAt (h : PolynomialTranslationRatio v)
    (hv : Unitriangular.map constantCoeff v = 1) :
    ∀ᶠ t in atTop, SplitsAt v (p ^ t) := by
  obtain ⟨d, hd⟩ := degree_translationRatio h
  filter_upwards [eventually_coefficientGap p h d] with t ht
  intro a b i j
  rw [coeff_translationRatio]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem (p ^ t * a, 0) (by simp)]
  · simp only [translationRatio_coeff_zero hv]
  · intro z hz hne
    rw [Finset.mem_antidiagonal] at hz
    rcases le_or_gt z.2 d with h' | h'
    · have hpos : 0 < z.2 := by
        by_contra! hle
        exact hne (Prod.ext (by simp; omega) (by simp; omega))
      rw [ht i r z.1 z.2 hpos h' (by rw [hz]; exact dvd_mul_right ..), zero_mul]
    · rw [hd r j z.2 h', map_zero, mul_zero]

/-! ### Splitting -/

/-- The decimated series obtained by taking every `p^t`th coefficient. -/
def tail (v : Unitriangular n k⟦X⟧) (t : ℕ) : Unitriangular n k⟦X⟧ where
  toMatrix := Matrix.of fun i j => mk fun a => coeff (p ^ t * a) (v i j)
  diag_one i := by
    ext
    simp [coeff_one, NeZero.ne p]
  below_diag_zero h := by ext; simp [v.below_diag_zero h]

variable {p} {t : ℕ}

omit [CharP k p] in
theorem coeff_tail (v : Unitriangular n k⟦X⟧) (i j a) :
    coeff a (tail p v t i j) = coeff (p ^ t * a) (v i j) := by
  simp [tail]

theorem SplitsAt.formal_tail (h : SplitsAt v (p ^ t)) :
    FormalAdditiveHom (tail p v t) := by
  rw [formalAdditiveHom_iff_coeffIdentity]
  intro a b i j
  simp only [coeff_tail, ← h a _ i j, mul_add, lucas, Nat.mul_div_cancel_left _ (NeZero.pos _)]

private theorem coeff_block (f g : k⟦X⟧) {q : ℕ} (hq : 0 < q) (m : ℕ) :
    coeff m (reparam (X ^ q) f * (trunc q g : k⟦X⟧)) =
      coeff (m / q) f * coeff (m % q) g := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (q * (m / q), m % q)
    (Finset.mem_antidiagonal.mpr (Nat.div_add_mod _ _))]
  · rw [reparam_X_pow hq.ne', coeff_expand_mul,
      Polynomial.coeff_coe, coeff_trunc, ite_eq_left (Nat.mod_lt _ hq)]
  · rintro ⟨r, s⟩ h hne
    replace h : r + s = m := Finset.mem_antidiagonal.mp h
    rw [coeff_reparam_X_pow hq.ne', Polynomial.coeff_coe, coeff_trunc]
    dsimp only
    split
    next hr =>
      split
      next hs =>
        have : m % q = s := by
          rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hr,
            zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hs]
        exfalso
        apply hne
        have := Nat.div_add_mod m q
        rw [Prod.mk.injEq]; omega
      · rw [mul_zero]
    · rw [zero_mul]

theorem SplitsAt.split (h : SplitsAt v (p ^ t)) :
    ∃ H : Unitriangular n k⟦X⟧, (∀ i j, HasDegreeLE (H i j) (p ^ t)) ∧
      v = Unitriangular.map (reparam (X ^ (p ^ t))) (tail p v t) * H := by
  have hq := NeZero.pos (p ^ t)
  let H : Unitriangular n k⟦X⟧ :=
    { toMatrix := Matrix.of fun i j => ↑(trunc (p ^ t) (v i j))
      diag_one i := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
        simp [hd]
      below_diag_zero h := by simp [v.below_diag_zero h] }
  refine ⟨H, fun i j d hd => ?_, ?_⟩
  · simp only [H, Matrix.of_apply, Polynomial.coeff_coe, coeff_trunc, ite_eq_right hd.not_gt]
  · ext i j m
    simp only [Unitriangular.mul_apply, Unitriangular.map_apply, map_sum, H, Matrix.of_apply,
      coeff_block _ _ hq,
      coeff_tail]
    rw [← h _ _ i j, lucas_one p (dvd_mul_right _ _) (Nat.mod_lt _ hq),
      one_mul, Nat.div_add_mod]

/-! ### Closure properties of formal homomorphisms -/

variable {R : Type*} [CommRing R] {w z : Unitriangular n k⟦X⟧}

private theorem reparam_comp_f (f g : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a)) :
    (reparam₂ g (f X)).comp (map C) = f := by
  symm
  apply hom_ext_of_constantCoeff hf <;> simp [reparam₂_X _ hf, hc]

private theorem reparam_comp_g (g : k⟦X⟧ →+* R⟦X⟧) (x : R⟦X⟧) :
    (reparam₂ g x).comp C = g :=
  RingHom.ext fun _ => reparam₂_C ..

/-- Evaluate the formal homomorphism identity at X = f(X), Y = g(X). -/
theorem formal_eval (hv : FormalAdditiveHom v) (f g h : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a))
    (hh : AdicallySeparated (h X)) (hhc : ∀ a, h (C a) = g (C a)) (hx : h X = f X + g X) :
    Unitriangular.map h v = Unitriangular.map f v * Unitriangular.map g v := by
  have eh : h = (reparam₂ g (f X)).comp translate :=
    hom_ext_adicallySeparated hh (by simp [hhc]) (by simp [hx, reparam₂_X _ hf])
  unfold FormalAdditiveHom at hv
  rw [eh, Unitriangular.map_comp, hv, map_mul, ← Unitriangular.map_comp, ← Unitriangular.map_comp,
    reparam_comp_f f g hf hc, reparam_comp_g]

private theorem formal_subst (hv : FormalAdditiveHom v) (f : k⟦X⟧ →+* k⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = C a)
    (ha : translate (f X) = map C (f X) + C (f X)) :
    FormalAdditiveHom (Unitriangular.map f v) := by
  unfold FormalAdditiveHom
  rw [← Unitriangular.map_comp, ← Unitriangular.map_comp, ← Unitriangular.map_comp]
  refine formal_eval hv _ _ _ ?_ ?_ (adicallySeparated_powerSeries
    (adicallySeparated_of_constantCoeff ?_)) ?_ ha
  all_goals simp [hf, hc]

theorem formal_expand (hv : FormalAdditiveHom v) (t : ℕ) :
    FormalAdditiveHom (Unitriangular.map (reparam (X ^ p ^ t)) v) := by
  have hx : constantCoeff ((X : k⟦X⟧) ^ p ^ t) = 0 := by simp [NeZero.ne p]
  apply formal_subst hv
  · simp
  · exact reparam_C _
  · simp [reparam_X hx, add_pow_char_pow]

theorem rescale_C (r a : k) : rescale r (C a) = C a := by
  ext n
  rw [coeff_rescale, coeff_C]
  split <;> simp_all

theorem constantCoeff_rescale (r : k) (f : k⟦X⟧) :
    constantCoeff (rescale r f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul]

theorem formal_rescale (hv : FormalAdditiveHom v) (r : k) :
    FormalAdditiveHom (Unitriangular.map (rescale r) v) := by
  apply formal_subst hv
  · rw [constantCoeff_rescale, constantCoeff_X]
  · exact rescale_C _
  · simp [rescale_X, mul_add]

/-- Commutation in independent variables. Equivalently, all the coefficient matrices
commute across the pair. -/
def CommuteInVariables (v w : Unitriangular n k⟦X⟧) : Prop :=
  Commute (Unitriangular.map (map C) v) (Unitriangular.map C w)

private theorem commuteInVariables_iff : CommuteInVariables v w ↔ ∀ i j a b,
    ∑ r, coeff a (v i r) * coeff b (w r j) =
      ∑ r, coeff b (w i r) * coeff a (v r j) := by
  simp only [CommuteInVariables, Commute, SemiconjBy, Unitriangular.ext_iff,
    Unitriangular.mul_apply, Unitriangular.map_apply,
    PowerSeries.ext_iff, map_sum, coeff_mul_C, coeff_map, coeff_C_mul]

theorem formalAdditiveHom_commute (hv : FormalAdditiveHom v) : CommuteInVariables v v := by
  rw [commuteInVariables_iff]
  intro i j a b
  rw [← formalAdditiveHom_iff_coeffIdentity.mp hv a b i j,
    ← formalAdditiveHom_iff_coeffIdentity.mp hv b a i j, add_comm b a,
    Nat.choose_symm_add]

theorem CommuteInVariables.symm (h : CommuteInVariables v w) : CommuteInVariables w v :=
  commuteInVariables_iff.mpr fun i j a b => (commuteInVariables_iff.mp h i j b a).symm

omit [CharP k p] in
theorem CommuteInVariables.tail_right (h : CommuteInVariables v w) (t : ℕ) :
    CommuteInVariables v (tail p w t) := by
  rw [commuteInVariables_iff]
  intros
  simp only [coeff_tail]
  exact commuteInVariables_iff.mp h ..

theorem CommuteInVariables.mul_right (hw : CommuteInVariables v w) (hz : CommuteInVariables v z) :
    CommuteInVariables v (w * z) := by
  rw [CommuteInVariables, map_mul]
  exact Commute.mul_right hw hz

theorem formal_mul (hv : FormalAdditiveHom v) (hw : FormalAdditiveHom w)
    (h : CommuteInVariables w v) :
    FormalAdditiveHom (v * w) := by
  unfold FormalAdditiveHom at *
  rw [map_mul, hv, hw, map_mul, map_mul, mul_assoc, mul_assoc]
  rw [Commute.left_comm h]

theorem CommuteInVariables.eval (h : CommuteInVariables v w) (f g : k⟦X⟧ →+* R⟦X⟧)
    (hf : constantCoeff (f X) = 0) (hc : ∀ a, f (C a) = g (C a)) :
    Commute (Unitriangular.map f v) (Unitriangular.map g w) := by
  have H := Commute.map h (Unitriangular.map (reparam₂ g (f X)))
  rwa [← Unitriangular.map_comp, ← Unitriangular.map_comp, reparam_comp_f f g hf hc,
    reparam_comp_g] at H

theorem CommuteInVariables.rescale_right (h : CommuteInVariables v w) (r : k) :
    CommuteInVariables v (Unitriangular.map (rescale r) w) := by
  rw [CommuteInVariables, ← Unitriangular.map_comp]
  exact h.eval _ _ (by simp) (by simp [rescale_C])

end OAI.AlgebraicGeometry.Resolution.Arcs.Decimation
