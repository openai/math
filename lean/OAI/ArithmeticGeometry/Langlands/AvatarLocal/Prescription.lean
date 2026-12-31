module

public import OAI.ArithmeticGeometry.Langlands.LocalAvatar.LocalAPI
public import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Split
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.ZHat.Pow
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# Local lines with prescribed labels and WD characters
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open NumberTheory.Langlands

open FRep Filter Topology LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "E" => PEmbedding p K
local notation "Rep" => FRep k (AbsGal K)

open Multiplicative

private theorem exists_pow (a : k) (ha : ‖a‖ = 1) :
    ∃ s : Multiplicative ZHat →ₜ* k, s (ofAdd 1) = a := by
  let L := IntermediateField.adjoin ℚ_[p] {a}
  have : FiniteDimensional ℚ_[p] L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let b : L := ⟨a, IntermediateField.subset_adjoin _ _ rfl⟩
  have hb : b ∈ Metric.sphere (0 : L) 1 := mem_sphere_zero_iff_norm.mpr ha
  let φ : Metric.sphere (0 : L) 1 →* L := (Submonoid.unitSphere L).subtype
  have hc : Continuous φ := continuous_subtype_val
  let ψ : Metric.sphere (0 : L) 1 →ₜ* k := {
    toMonoidHom := L.val.toMonoidHom.comp φ
    continuous_toFun := continuous_subtype_val.comp hc
  }
  refine ⟨ψ.comp (ZHat.pow (⟨b,hb⟩ : Metric.sphere (0 : L) 1)), ?_⟩
  change ψ (ZHat.pow (⟨b,hb⟩ : Metric.sphere (0 : L) 1) (ofAdd 1)) = a
  rw [ZHat.pow_one]; rfl

private theorem norm_inertia_le (χ : LocalWeil K →* k) (hc : Continuous χ)
    (v : LocalWeil K) (hd : degree K v = 1) : ‖χ v‖ ≤ 1 := by
  obtain ⟨C,hC⟩ := (((isProperMap_degree K).isCompact_preimage
    (isCompact_singleton (x := 1))).image hc.norm).bddAbove
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C h
  exact hn.not_ge (hC ⟨v^n, by simp [hd], by simp⟩)

private theorem norm_inertia (χ : LocalWeil K →* k) (hc : Continuous χ)
    (v : LocalWeil K) (hd : degree K v = 1) : ‖χ v‖ = 1 := by
  refine (norm_inertia_le χ hc v hd).antisymm ?_
  have h := norm_inertia_le χ hc v⁻¹ (by rw [map_inv, hd, inv_one])
  have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (χ v))
  rwa [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one, mul_one] at hh

theorem extend (χ : LocalWeil K →* k) (hc : Continuous χ)
    (v : LocalWeil K) (hd : 0 < (degree K v).toAdd) (hn : ‖χ v‖ = 1) :
    ∃ ψ : AbsGal K →* k, Continuous ψ ∧ ∀ g, ψ (toGalois K g) = χ g := by
  obtain ⟨u,hu⟩ := surjective_degree K (ofAdd 1)
  have hnorm : ‖χ u‖ = 1 := by
    let n := (degree K v).toAdd.toNat
    have he := norm_inertia χ hc (v⁻¹ * u^n) (by
      apply toAdd.injective
      rw [map_mul, map_inv, map_pow, hu, toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd,
        nsmul_one, show (n : ℤ) = _ from Int.toNat_of_nonneg hd.le, neg_add_cancel, toAdd_one])
    rw [map_mul, map_inv, map_pow, norm_mul, norm_inv, hn, inv_one, one_mul, norm_pow] at he
    apply (pow_left_inj₀ (norm_nonneg _) (zero_le_one' ℝ) (show n ≠ 0 by unfold n; omega)).mp
    rw [he, one_pow]
  obtain ⟨s,hs⟩ := exists_pow _ hnorm
  let d := AbsGal.degree K
  let j := toGalois K
  have hdu : d (j u) = ofAdd 1 := toAdd.injective (by
    dsimp [d, j]
    rw [degree_toGalois, hu, toAdd_ofAdd, Int.cast_one])
  obtain ⟨σ,hσd,hσu,hσ⟩ := exists_proj K _ hdu
  obtain ⟨w,hwc,h1,hw⟩ := lift_proj σ hσd

  let f g := χ (w g) * s (d g)
  have hfc : Continuous f := (hc.comp hwc).mul (s.continuous.comp d.continuous)
  have hf y : f (j y) = χ y := by
    let n := (degree K y).toAdd
    have hdy : d (j y) = ofAdd 1 ^ n := toAdd.injective ((degree_toGalois y).trans (by
      rw [toAdd_zpow, toAdd_ofAdd, zsmul_one]))
    have he : σ (j y) = j u ^ n := by
      rw [← mul_inv_eq_one, ← show σ (j u) = j u from hσu, ← map_zpow,
        ← map_inv, ← map_mul]
      apply hσ
      change d _ = 1
      rw [map_mul, map_inv, map_zpow, hdy, hdu, mul_inv_cancel]
    have hy : w (j y) * u^n = y := by
      apply injective_toGalois K
      rw [map_mul, hw, he, map_zpow]
      exact inv_mul_cancel_right ..
    unfold f
    rw [hdy, map_zpow, hs, ← map_zpow, ← map_mul, hy]
  have hm g h : f (g*h) = f g * f h :=
    (show DenseRange j from denseRange_toGalois K).induction_on₂
      (p := fun g h => f (g*h) = f g * f h)
      (isClosed_eq (hfc.comp (continuous_fst.mul continuous_snd))
        ((hfc.comp continuous_fst).mul (hfc.comp continuous_snd)))
      (fun _ _ => by rw [← map_mul, hf, hf, hf, map_mul]) g h
  exact ⟨{ toFun := f
           map_one' := by unfold f; rw [h1, map_one, map_one, map_one, mul_one]
           map_mul' := hm }, hfc, hf⟩

variable [PeriodRings] [LocalWDData] [LocalAvatar]

/-- Given an open-kernel Weil character and labels satisfying numerical
balance at a single positive-degree element, realize both by a local line.
Applies also in the away case (empty label type). -/
theorem prescribe (L : LocalWeil K →* k)
    (hs : ∀ᶠ w in 𝓝 1, L w = 1)
    (a : E → ℤ) (v : LocalWeil K) (hd : 0 < (degree K v).toAdd)
    (hbal : ‖L v‖ = ‖(classArith K v : K)‖ ^ (∑ᶠ τ, a τ)) :
    ∃ X : Rep, X.dim = 1 ∧ X.LocalGeometric ∧
      (∀ τ, X.localHT τ = {a τ}) ∧ (∀ w, X.localWD.r.char w = L w) := by
  let := Fintype.ofFinite E
  let c w := (classArith K w : K)
  have hn (τ : E) w : τ.1 (c w) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero _)
  let d (w : LocalWeil K) := ∏ τ : E, τ.1 (c w) ^ a τ
  have dn w : d w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun τ _ => zpow_ne_zero _ (hn τ w)
  let χ : LocalWeil K →* k := {
    toFun w := L w / d w
    map_one' := by simp [d, c]
    map_mul' w y := by
      simp only [d, c, map_mul, Units.val_mul, mul_zpow, Finset.prod_mul_distrib, mul_div_mul_comm]
  }

  have cc : Continuous c := Units.continuous_val.comp (classArith K).continuous
  have cd : Continuous d := continuous_finsetProd _ fun τ _ =>
    (τ.2.continuous.comp cc).zpow₀ _ (fun w => Or.inl (hn τ w))
  have cl : Continuous L := by
    rw [continuous_iff_continuousAt]
    intro y
    refine continuousAt_const (y := L y) |>.congr ?_
    have h : Tendsto (fun w => y⁻¹ * w) (𝓝 y) (𝓝 1) := by
      simpa only [Pi.mul_apply, inv_mul_cancel] using! (continuous_const (y := y⁻¹) |>.mul continuous_id').tendsto y
    filter_upwards [h.eventually hs] with w hw
    calc
      _ = L y * L (y⁻¹ * w) := by rw [hw, mul_one]
      _ = _ := by rw [← map_mul, mul_inv_cancel_left]
  have en (s : Finset E) :
      ‖∏ τ ∈ s, τ.1 (c v) ^ a τ‖ = ‖c v‖ ^ (∑ τ ∈ s, a τ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert τ s h ih =>
      have hne : ‖c v‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
      rw [Finset.prod_insert h, Finset.sum_insert h, zpow_add₀ hne,
        norm_mul, norm_zpow, τ.2.norm_map_of_map_zero (map_zero _), ih]
  have hcχ : Continuous χ := cl.div cd dn

  have hnχ : ‖χ v‖ = 1 := by
    have hdv : ‖L v‖ = ‖d v‖ := by
      rw [hbal, finsum_eq_sum_of_fintype]
      exact (en _).symm
    change ‖L v / d v‖ = _
    rw [norm_div, hdv, div_self (norm_ne_zero_iff.mpr (dn _))]
  obtain ⟨ψ,hcψ,he⟩ := extend χ hcχ v hd hnχ
  have eq w : (line ψ).char (toGalois K w) *
      ∏ᶠ τ : E, τ.1 (classArith K w) ^ a τ = L w := by
    rw [char_line, he, finprod_eq_prod_of_fintype]
    exact div_mul_cancel₀ _ (dn _)
  obtain ⟨hg,ht⟩ := LocalAvatar.of_eventually (dim_line ψ)
    ((isContinuous_line_iff _).mpr hcψ) a (hs.mono fun w hw => (eq w).trans hw)
  exact ⟨line ψ, dim_line ψ, hg, ht, fun w =>
    (LocalAvatar.formula (dim_line ψ) hg _ ht w).trans (eq w)⟩

end OAI.ArithmeticGeometry.Langlands.AvatarLocal
