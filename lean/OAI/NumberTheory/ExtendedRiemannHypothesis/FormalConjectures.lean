/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
import Mathlib
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.Transcendence.Arith.Place.QBot
import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero

/-!
# The Riemann hypotheses in the formulations of Formal Conjectures

The ordinary Riemann hypothesis is already proved in `Main`. We specialize the Artin
theorem to cyclotomic fields for GRH and use uniqueness of analytic continuation for ERH.
-/

noncomputable section

namespace OAI.NumberTheory

open ExtendedRiemannHypothesis Transcendence.Arith
open NumberField Filter
open scoped Topology Classical

namespace GRH

/-- Let $\chi$ be a Dirichlet character, `trivialZeros` is the set of trivial zeros of the
Dirichlet $L$-function of $\chi$ which is always a set of non-positive integers.
- $\chi = 1$ then the Dirichlet $L$-function is the Riemann zeta function, having trivial
  zeroes at all negative even integers (exclude $0$).
- $\chi$ is odd, then the trivial zeroes are the negative odd integers.
- $\chi \neq 1$ is even, then the trivial zeroes are the non-positive even integers. -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

open DirichletCharacter IsCyclotomicExtension

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

section Cyclotomic

variable {F : Type} [Field F] [NumberField F] [IsCyclotomicExtension {q} ℚ F]

/-- The one-dimensional representation attached to a Dirichlet character. -/
private def cyclotomicRep (χ : DirichletCharacter ℂ q) (F : Type) [Field F]
    [NumberField F] [IsCyclotomicExtension {q} ℚ F] : Representation ℂ Gal(F/ℚ) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (χ.toMonoidHom.comp (Units.coeHom _ |>.comp ((zeta_spec q ℚ F).autToPow ℚ)))

/-- For a rational prime `p` not dividing `q`, arithmetic Frobenius acts on the
`q`-th roots of unity by raising to the power `p`. -/
private lemma frobenius_pow (v : FinPlace ℚ) (w : FinPlace F)
    [hw : w.asIdeal.LiesOver v.asIdeal] (hp : ¬v.resPrime.val ∣ q)
    (g : Gal(F/ℚ)) (hg : IsArithFrobAt (𝓞 ℚ) g w.asIdeal) :
    ((zeta_spec q ℚ F).autToPow ℚ g : ZMod q) = v.resPrime.val := by
  have hn : (q : 𝓞 F) ∉ w.asIdeal := by
    simpa only [← FinPlace.natCast_mem v, Ideal.mem_of_liesOver w.asIdeal v.asIdeal,
      map_natCast] using hp
  have hz := zeta_spec q ℚ F
  have he := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hg
    hz.toInteger_isPrimitiveRoot.pow_eq_one hn
  rw [← hw.over] at he
  change g • hz.toInteger = hz.toInteger ^ v.asIdeal.absNorm at he
  rw [v.absNorm_of_rank_one (Module.finrank_self ℚ)] at he
  have hpow : g (zeta q ℚ F) = zeta q ℚ F ^ v.resPrime.val := by
    exact congrArg (algebraMap (𝓞 F) F) he |>.trans (map_pow _ _ _)
  apply ZMod.val_injective
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [hz.autToPow_spec ℚ g, hpow, ZMod.val_natCast, ← pow_eq_pow_mod _ hz.pow_eq_one]

private lemma eulerFactor [IsGalois ℚ F] {D : FinitePrime ℚ → ℂ → ℂ}
    (hD : HasArtinEulerFactors (cyclotomicRep χ F) D)
    (v : FinPlace ℚ) (hp : ¬v.resPrime.val ∣ q) (s : ℂ) :
    D v s = 1 - χ v.resPrime.val * (v.resPrime.val : ℂ) ^ (-s) := by
  obtain ⟨w, hw⟩ := hD.exists_prime v
  obtain ⟨g, hg⟩ := hD.exists_frobenius w
  have hpow := frobenius_pow v w hp g hg
  -- Multiplying Frobenius by an inertia element leaves its action on roots unchanged.
  have htop : inertiaInvariants (cyclotomicRep χ F) w = ⊤ := by
    refine top_unique fun x _ => ?_
    intro i
    have hi : IsArithFrobAt (𝓞 ℚ) (i.val * g) w.asIdeal := by
      intro y
      change (i.val * g) • y - y ^ Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) ∈ w.asIdeal
      rw [mul_smul, ← sub_add_sub_cancel _ (g • y)]
      exact w.asIdeal.add_mem ((Ideal.mem_inertia.mp i.property) (g • y)) (hg y)
    have he : i.val * g = g := (zeta_spec q ℚ F).autToPow_injective ℚ
      (Units.ext ((frobenius_pow v w hp _ hi).trans hpow.symm))
    change cyclotomicRep χ F i.val x = x
    rw [mul_right_cancel (he.trans (one_mul g).symm), map_one]
    rfl
  obtain ⟨h, hformula⟩ := hD.formula v w hw g hg
  have hdim : Module.finrank ℂ (inertiaInvariants (cyclotomicRep χ F) w) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  have hres : (cyclotomicRep χ F g).restrict h =
      χ v.resPrime.val • (1 : Module.End ℂ (inertiaInvariants (cyclotomicRep χ F) w)) := by
    rw [← hpow]
    rfl
  have hsub (a : ℂ) (f : Module.End ℂ (inertiaInvariants (cyclotomicRep χ F) w)) :
      f - a • f = (1 - a) • f := by
    simpa only [one_smul] using (sub_smul (1 : ℂ) a f).symm
  rw [hformula, hres, v.absNorm_of_rank_one (Module.finrank_self ℚ),
    smul_smul, hsub, LinearMap.det_smul, hdim, pow_one, map_one, mul_one, mul_comm]

end Cyclotomic

/-- Omitting the primes dividing q from the Artin Euler product yields the
Dirichlet Euler product, since χ vanishes there. -/
private theorem regularOffLine (hne : χ ≠ 1) : RegularOffCriticalLine χ.LFunction := by
  let F := CyclotomicField q ℚ
  have : IsCyclotomicExtension {q} ℚ F := by
    exact CyclotomicField.isCyclotomicExtension q ℚ
  let := IsCyclotomicExtension.isGalois {q} ℚ F
  obtain ⟨D, hD, h⟩ := exists_artinLFunction ℚ F ℂ (cyclotomicRep χ F)
  let e : FinPlace ℚ ≃ Nat.Primes := Equiv.ofBijective FinPlace.resPrime
    ⟨FinPlace.rat_resPrime_injective, FinPlace.resPrime_surjective⟩
  let S := q.primeFactors.preimage (fun v : FinPlace ℚ => v.resPrime.val)
    (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨L, hL, hreg⟩ := h S
  suffices L = χ.LFunction by rwa [← this]
  refine Thesis.meroNF_ext (x := 2) hL.nf
    (fun s _ => ((differentiable_LFunction hne).analyticAt s).meromorphicNFAt) ?_
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [eventually_one_lt_re] with s hs
  rw [LFunction_eq_LSeries χ hs]
  refine (hL.euler s hs).unique
    ((e.hasProd_iff.mpr (χ.LSeries_eulerProduct_hasProd hs)).congr_fun ?_)
  intro v
  change (if v ∈ S then 1 else (D v s)⁻¹) =
    (1 - χ v.resPrime.val * (v.resPrime.val : ℂ) ^ (-s))⁻¹
  have hv : v ∈ S ↔ v.resPrime.val ∣ q := by
    refine Finset.mem_preimage.trans ?_
    exact Nat.mem_primeFactors.trans
      ⟨fun h => h.2.1, fun h => ⟨v.resPrime.property, h, NeZero.ne q⟩⟩
  by_cases hp : v.resPrime.val ∣ q
  · have hnu : ¬ IsUnit (v.resPrime.val : ZMod q) := by
      rwa [ZMod.isUnit_iff_coprime, v.resPrime.property.coprime_iff_not_dvd, not_not]
    rw [ite_eq_left (hv.mpr hp), χ.map_nonunit hnu, zero_mul, sub_zero, inv_one]
  · rw [ite_eq_right (mt hv.mp hp), eulerFactor hD v hp]

omit [NeZero q] in
private theorem gamma_ne_zero (hq : q ≠ 1) {s : ℂ}
    (hnt : s ∉ Int.cast '' trivialZeros χ) : gammaFactor χ s ≠ 0 := by
  intro h
  apply hnt
  unfold trivialZeros
  rw [ite_eq_right hq]
  by_cases ho : χ.Odd
  · rw [ite_eq_left ho]
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp ((ho.gammaFactor_def s).symm.trans h)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    rw [eq_sub_iff_add_eq.mpr hn, neg_mul]
  · rw [ite_eq_right ho]
    have he := χ.even_or_odd.resolve_right ho
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp ((he.gammaFactor_def s).symm.trans h)
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    push_cast
    rw [hn, neg_mul]

/-- The **Generalized Riemann Hypothesis** asserts that all the non-trivial zeros of the
Dirichlet $L$-function $L(\chi, s)$ of a primitive Dirichlet character $\chi$ have real part
$\frac{1}{2}$. -/
theorem generalized_riemann_hypothesis (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (s : ℂ) (hs : χ.LFunction s = 0)
    (hs_nontrivial : s ∉ Int.cast '' trivialZeros χ) :
    s.re = 1 / 2 := by
  by_cases hq : q = 1
  · subst q
    rw [LFunction_modOne_eq] at hs
    refine riemannHypothesis s hs ?_ (by rintro rfl; exact riemannZeta_one_ne_zero hs)
    rintro ⟨n, rfl⟩
    apply hs_nontrivial
    simp only [trivialZeros, ite_true]
    exact ⟨_, ⟨n, rfl⟩, by push_cast; rfl⟩
  have hne : χ ≠ 1 := by
    rintro rfl
    rw [IsPrimitive, conductor_one] at hχ
    exact hq hχ.symm
  have h1 : s.re < 1 :=
    lt_of_not_ge fun h => χ.LFunction_ne_zero_of_one_le_re (.inl hne) h hs
  -- Reflect a putative nontrivial zero on the left to the zero-free right half-plane.
  have h0 : 0 < s.re := by
    by_contra! h
    have hi : χ⁻¹.IsPrimitive := (conductor_inv χ).trans hχ
    apply (χ⁻¹).LFunction_ne_zero_of_one_le_re (.inl (inv_ne_one.mpr hne))
      (show 1 ≤ (1 - s).re by simpa)
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr hq),
      hi.completedLFunction_one_sub, inv_inv]
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inr hq), div_eq_zero_iff] at hs
    rw [hs.resolve_right (gamma_ne_zero hq hs_nontrivial), mul_zero, zero_div]
  by_contra hoff
  exact (regularOffLine hne s h0 h1 hoff).2 hs

end GRH

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$.

Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. Outside
$\operatorname{Re} s > 1$ it takes the junk value $0$, so we quantify over continuations
instead. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field $K$: every zero of (the analytic
continuation of) the Dedekind zeta function $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

-- The same ideal correspondence as Artin.Dedekind.transport, allowing K in any universe.
private theorem dedekindZeta_eq {K : Type*} [Field K] [NumberField K]
    {F : Type} [Field F] [NumberField F] (e : K ≃+* F) :
    dedekindZeta K = dedekindZeta F := by
  let f := RingOfIntegers.mapRingEquiv e
  let r := f.symm.idealComapOrderIso.toEquiv
  have he (I) : I.absNorm = (r I).absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv I (r I) f (Ideal.map_comap_of_equiv f).symm).toEquiv
  exact congrArg LSeries (funext fun n => congrArg Nat.cast
    (Nat.card_congr (r.subtypeEquiv (fun I => by rw [he]))))

/-- The **Extended Riemann Hypothesis**: for every number field $K$, all zeros of the Dedekind
zeta function $\zeta_K$ in the critical strip $0 < \operatorname{Re} s < 1$ have real part
$\frac{1}{2}$. -/
theorem extended_riemann_hypothesis (K : Type*) [Field K] [NumberField K] :
    ExtendedRiemannHypothesis K := by
  intro Z hZ s h0 h1 hs
  -- Realize K in ℂ so that we can apply the critical-line theorem in universe zero.
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := ι.equivFieldRange.toRingEquiv
  let := NumberField.of_ringEquiv _ _ e
  obtain ⟨g, hg, hg1, heq, hline⟩ := dedekindZeta_criticalLine ι.fieldRange
  have hc : IsContinuation ι.fieldRange g := ⟨hg, hg1, heq⟩
  have hEq : Set.EqOn Z (meromorphicZeta g) {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hZ.1.analyticOnNhd isOpen_compl_singleton) (fun z hz => hc.analyticAt hz)
      (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
        (1 : ℂ)).isPreconnected (z₀ := 2) (by norm_num) ?_
    filter_upwards [eventually_one_lt_re] with z hz
    rw [hZ.2 z hz, dedekindZeta_eq e, hc.meromorphicZeta_eq hz]
  have hne : s ≠ 1 := by rintro rfl; simp at h1
  exact hline s h0 h1 ((meromorphicZeta_zero_iff hne).mp ((hEq hne).symm.trans hs))

end ERH

end OAI.NumberTheory
