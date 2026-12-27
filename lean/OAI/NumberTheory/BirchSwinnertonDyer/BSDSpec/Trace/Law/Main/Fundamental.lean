module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Haar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.RegularLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rate
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Identifying the main term

Average of a regular character over maximal compact of weight-one
kernel = Tate multiplicity under weight-element and semisimplicity
hypotheses. Also Deligne's weight-element argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Main

open Abelian BSD BSD.Common Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
  {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
  {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)}
open Module
open scoped Classical

theorem deligne_scalar
    (hM : ZClosed (M : Set (GL n ℂ)))
    (x : M)
    {q : ℝ} (hq : 1 < q) {z : ℂ} (hz : z ≠ 0) :
    ∃ c : M, ∀ V : Rho M, V.Regular → ∀ w : ℕ,
      (∀ a ∈ V.roots x, ‖a‖ = q ^ ((w : ℝ)/2)) →
      V.ρ c = z ^ w • 1 := by
  have hq0 : 0 < q := by linarith
  let t (a : ℂ) : ℝ := (2 / Real.log q) * Real.log ‖a‖
  let φ : ℂ →* ℂ := {
    toFun := fun a => if a = 0 then 0 else Complex.exp (t a * Complex.log z)
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      rw [_root_.ite_eq_right ha, _root_.ite_eq_right hb, _root_.ite_eq_right (mul_ne_zero ha hb)]
      simp [t, Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb),
        mul_add, add_mul, Complex.exp_add] }
  obtain ⟨c, hc⟩ := hM.listener x φ
  refine ⟨c, fun V hV w h => ext_maxGen (V.ρ x) fun a v hv => ?_⟩
  by_cases hv0 : v = 0
  · simp [hv0]
  have ha : a ∈ V.roots x := by
    apply Multiset.count_pos.mp
    rw [Rho.roots, Polynomial.count_roots, ← LinearMap.finrank_maxGenEigenspace_eq]
    exact finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v,hv⟩, fun e => hv0 (congrArg Subtype.val e)⟩
  have hz' : φ a = z ^ w := by
    have ht : t a = w := by
      unfold t
      rw [h a ha, Real.log_rpow hq0]
      field_simp [(Real.log_pos hq).ne']
    have ha0 : a ≠ 0 := norm_pos_iff.mp (by rw [h a ha]; positivity)
    simp [φ, ha0, ht, Complex.exp_nat_mul, Complex.exp_log hz]
  rw [End.mem_eigenspace_iff.mp (hc V hV a hv), hz']
  rfl

open Transfer

variable {j : Galois K →* M} {T : Rho M} {χ : M →* ℂ}

omit [NumberField K] [Places K] in
private lemma evenWeight (r : ℕ)
    (hj : ZDense M (Set.range j))
    (hχ : (⇑χ) ∈ reg M) (he : χ.comp j = cyclo K ℓ)
    (hT : T.Regular)
    (hw : ∀ z : ℂ, z ≠ 0 → ∃ c : M, χ c = z^2 ∧ T.ρ c = z^(2*r) • 1) :
    (T.pull (Subgroup.inclusion (charKer_le χ))).invDim =
      (untwist ℓ (T.pull j) r).invDim := by
  have nz (x : M) : χ x ≠ 0 := ((Group.isUnit x).map χ).ne_zero
  apply congrArg (fun s : Submodule ℂ T => finrank ℂ s)
  ext v
  change T at v
  let i := Subgroup.inclusion (charKer_le χ)
  change (∀ x : charKer χ, T.ρ (i x) v = v) ↔ ∀ g, (cyclo K ℓ g ^ r)⁻¹ • T.ρ (j g) v = v
  rw [← he]
  simp_rw [MonoidHom.comp_apply, inv_smul_eq_iff₀ (pow_ne_zero _ (nz _))]
  constructor
  · intro h g
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (χ (j g)) (show 0 < 2 by decide)
    obtain ⟨c, hc, ht⟩ := hw z ((pow_ne_zero_iff (by decide : 2 ≠ 0)).mp (hz.symm ▸ nz _))
    have e : χ (c⁻¹ * j g) = 1 := by
      rw [map_mul, ← hz, ← hc, ← map_mul, inv_mul_cancel, map_one]
    have hv : T.ρ (c⁻¹ * j g) v = v := h ⟨_, val_mem_charKer.mpr e⟩
    calc
      _ = T.ρ c (T.ρ (c⁻¹ * j g) v) := by
        rw [← End.mul_apply, ← map_mul, mul_inv_cancel_left]
      _ = _ := by rw [hv, ht, pow_mul, hz]; rfl
  · intro h x
    apply (Module.evalEquiv ℂ T).injective
    ext f
    change f _ = f _
    have e := congrFun (hj.ext_range (hT v f)
      (RegFn.mul (RegFn.pow hχ r) (RegFn.const (f v))) (by
        intro g; rw [h, map_smul, smul_eq_mul])) (i x)
    have hi : χ (i x) = 1 := val_mem_charKer.mp x.prop
    simpa [hi] using e

private lemma oddWeight {r : ℕ} (hr : Odd r)
    (hw : ∀ z : ℂ, z ≠ 0 → ∃ c : M, χ c = z^2 ∧ T.ρ c = z^r • 1) :
    (T.pull (Subgroup.inclusion (charKer_le χ))).invDim = 0 := by
  obtain ⟨c, hc, ht⟩ := hw (-1) (by norm_num)
  norm_num at hc
  rw [Rho.invDim, Submodule.finrank_eq_zero]
  rw [eq_bot_iff]
  intro v hv
  have h : T.ρ c v = v := hv ⟨_, val_mem_charKer.mpr hc⟩
  change T at v
  change v = 0
  rw [ht, hr.neg_one_pow] at h
  apply (smul_eq_zero.mp (show ((-1)-1 : ℂ) • v = 0 from ?_)).resolve_left (by norm_num)
  rw [sub_smul, one_smul, sub_eq_zero]
  exact h

private lemma average (hM : IsReductive M) (hχ : (⇑χ) ∈ reg M)
    {U : Subgroup (GL n ℂ)} (hU : IsMaxCompact (charKer χ) U) (hle : U ≤ M)
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    (hT : T.Regular) :
    (∫ u : U, T.char (Subgroup.inclusion hle u) ∂(haarProb U)) =
      (T.pull (Subgroup.inclusion (charKer_le χ))).invDim := by
  have hinv := (hT.pull (.inclusion (charKer_le χ))).invDim_eq
    ((hM.charKer hχ).zdense hU)
  rw [← hinv]
  exact (T.pull (Subgroup.inclusion hle)).integral_char _
    (hT.pull (.inclusion hle)).continuous

theorem fundamental
    {j : Galois K →* M} (hj : ZDense M (Set.range j))
    (hM : IsReductive M)
    {χ : M →* ℂ} (hχ : (⇑χ) ∈ reg M) (he : χ.comp j = cyclo K ℓ)
    {U : Subgroup (GL n ℂ)} (hU : IsMaxCompact (charKer χ) U) (hle : U ≤ M)
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {T : Rho M} (hT : T.Regular)
    {E : IntermediateField ℚ ℂ} {h : ℕ}
    (hp : IsPure (standard K) ℓ E h (T.pull j))
    (hw : ∀ z : ℂ, z ≠ 0 → ∃ c : M, χ c = z^2 ∧ T.ρ c = z^h • 1)
    {a : FPlace K → ℂ}
    (ha : ∀ᶠ v : FPlace K in cofinite, T.char (j v.arithFrob) =
      (((v.q : ℝ) ^ ((h : ℝ)/2) : ℝ) : ℂ) * a v) :
    let m := ∫ u : U, T.char (Subgroup.inclusion hle u) ∂(haarProb U)
    Sums.Rate (Sums.aggregate FPlace.q a) 0 0 m
      ((Module.finrank ℚ K : ℝ)^2 * ((T.dim : ℝ) - m.re)^2 *
        Module.finrank ℚ E * ((h : ℝ)/2)) := by
  have hs := (hT.semisimple_pull_iff hj).mpr (hT.semisimple hM)
  have hmain : (T.pull (Subgroup.inclusion (charKer_le χ))).invDim =
      Transfer.tate ℓ ((h : ℝ)/2) (T.pull j) := by
    unfold Transfer.tate
    split
    next e => exact evenWeight _ hj hχ he hT (by rwa [two_mul_m e])
    next e =>
      rw [active_half_iff, Nat.not_even_iff_odd] at e
      exact oddWeight e hw
  dsimp only
  rw [average hM hχ hU hle hT, hmain]
  have hr := hp.rate (c := a) (ha.mono fun _ e => e.symm)
  rw [← tate_iso ℓ _ hs.iso_ss] at hr
  rw [cost] at hr
  push_cast [Nat.cast_sub (tate_le ..)] at hr
  rw [Complex.natCast_re]
  exact hr

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Main
