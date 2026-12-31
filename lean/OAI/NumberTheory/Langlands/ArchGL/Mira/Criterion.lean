module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.LocalFieldBase
public import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.Langlands.Continuity
import OAI.NumberTheory.Langlands.MGL.LastRow
import OAI.NumberTheory.Langlands.MGL.LocalDefs
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Irreducibility criterion for a mirabolic model

We systematically use the fact that an ae point of the row space lies on the open orbit,
whose stabilizer at the last basis vector is the lower-rank mirabolic.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Mira

open Filter _root_.MeasureTheory MGL
open scoped Matrix InnerProductSpace

section

variable {G : Type} [Group G] [TopologicalSpace G] {π : HilbRep G}

lemma irred_iff [Nontrivial π] :
    π.Irred ↔ ∀ x y : π, y ≠ 0 → (∀ g, ⟪y, π.ρ g x⟫_ℂ = 0) → x = 0 := by
  constructor
  · intro hi x y hy h
    by_contra hx
    have hd := hi.dense_cyclic hx
    have hh : π.cyclic x ≤ (innerSL ℂ y).ker :=
      Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact h g)
    have hz : ⟪y, y⟫_ℂ = 0 :=
      closure_minimal (show (π.cyclic x : Set π) ⊆ (innerSL ℂ y).ker from hh)
        (innerSL ℂ y).isClosed_ker (hd y)
    exact hy (inner_self_eq_zero.mp hz)
  · intro h
    refine ⟨inferInstance, fun S hc hs => ?_⟩
    have : CompleteSpace S := hc.completeSpace_coe
    by_cases ht : Sᗮ = ⊥
    · exact .inr (S.orthogonal_eq_bot_iff.mp ht)
    left
    obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
    exact le_bot_iff.mp (fun x hx => h x y hne (fun g => S.inner_left_of_mem_orthogonal
      (hs g hx) hy))

end

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K]

local notation "X" => Fin n → K
local notation "H" => MGL n K

private lemma ae_orbit (ν : Measure (X)) [ν.IsAddHaarMeasure] :
    ∀ᵐ x ∂ν, ∃ d : H, lastRow d = x := by
  cases n with
  | zero => exact .of_forall fun x => ⟨1, Subsingleton.elim ..⟩
  | succ n =>
    have := Module.punctured_nhds_neBot K (Fin (n+1) → K) 0
    filter_upwards [show ∀ᵐ x ∂ν, x ≠ 0 by simp [ae_iff]] with x hx
    exact exists_lastRow hx

variable {σ : HilbRep (MGL n K)} (hu : σ.Unitary)
  (hi : (σ.res (mirab n K)).Irred)
  {ν : Measure (Fin n → K)} [ν.IsAddHaarMeasure]

include hu hi in
private lemma stabilizer (μ : Measure H) [μ.IsHaarMeasure]
    (d : H) (f : (X) → σ) {y : σ} (hy : y ≠ 0)
    (h : ∀ᵐ g ∂μ, ⟪y, σ.ρ g (f (lastRow d ᵥ* g.val))⟫_ℂ = 0) :
    ∀ᵐ g ∂μ, f (lastRow g) = 0 := by
  have hp (p : mirab n K) :
      ∀ᵐ g ∂μ, ⟪σ.ρ d y, σ.ρ p.val (σ.ρ g (f (lastRow g)))⟫_ℂ = 0 := by
    filter_upwards [(measurePreserving_mul_left μ (d⁻¹*p.val)).quasiMeasurePreserving.ae h]
      with g hg
    have e : lastRow d ᵥ* (d⁻¹ * p.val * g).val = lastRow g := by
      rw [← lastRow_mul, mul_assoc d⁻¹, mul_inv_cancel_left]
      rw [lastRow_mul, mem_mirab.mp p.property]
      rfl
    rw [hu.inner_left, ← σ.ρ_mul, ← σ.ρ_mul, ← e]
    exact hg
  have : SecondCountableTopology (mirab n K) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  filter_upwards [ae_all_iff.mpr (fun k => hp (TopologicalSpace.denseSeq _ k))] with g hg
  apply (σ.ρ_injective g)
  rw [map_zero]
  have hy' : σ.ρ d y ≠ 0 := (σ.ρ_injective d).ne hy |>.trans_eq (map_zero _)
  have := hi.nontrivial
  apply irred_iff.mp hi _ _ hy'
  intro p
  exact (TopologicalSpace.denseRange_denseSeq (mirab n K)).induction_on
    (p := fun p => ⟪σ.ρ d y, σ.ρ p.val (σ.ρ g (f (lastRow g)))⟫_ℂ = 0) p
    (isClosed_eq (continuous_const.inner ((σ.continuous_ρ _).comp continuous_subtype_val))
      continuous_const) hg

include hu hi in
private lemma fubini (f g : Lp σ 2 ν) (hg : g ≠ 0)
    (h : ∀ b : H, ∀ᵐ x ∂ν, ⟪g x, σ.ρ b (f (x ᵥ* b.val))⟫_ℂ = 0) :
    ∃ b : H, ∀ᵐ x ∂ν, f (x ᵥ* b.val) = 0 := by
  let μ := Measure.haar (G := H)
  have hv : Continuous (fun p : H × (X) => p.2 ᵥ* p.1.val) := by fun_prop
  have hf := (Lp.stronglyMeasurable f).comp_measurable hv.measurable
  have hm : Measurable (fun p : H × (X) => ⟪g p.2, σ.ρ p.1 (f (p.2 ᵥ* p.1.val))⟫_ℂ) :=
    (((Lp.stronglyMeasurable g).comp_measurable measurable_snd).inner
      (hu.continuous_uncurry_ρ.comp_stronglyMeasurable
        (continuous_fst.stronglyMeasurable.prodMk hf))).measurable
  have ha : ∀ᵐ x ∂ν, ∀ᵐ b ∂μ, ⟪g x, σ.ρ b (f (x ᵥ* b.val))⟫_ℂ = 0 := by
    rw [← Measure.ae_ae_comm]
    · exact .of_forall h
    · exact measurableSet_eq_fun hm measurable_const
  have hn : ∃ᶠ x in ae ν, g x ≠ 0 := by
    by_contra! hz
    exact hg (Lp.ext (EventuallyEq.trans hz (Lp.coeFn_zero ..).symm))
  obtain ⟨_, hyn, h1, d, rfl⟩ := (hn.and_eventually (ha.and (ae_orbit ν))).exists
  have hs := stabilizer hu hi μ d f hyn h1
  have hf' : ∀ᵐ b ∂μ, ∀ᵐ x ∂ν, ‖f (x ᵥ* b.val)‖ = 0 := by
    rw [Measure.ae_ae_comm]
    swap
    · exact measurableSet_eq_fun hf.norm.measurable measurable_const
    filter_upwards [ae_orbit ν] with x hx
    obtain ⟨p, rfl⟩ := hx
    filter_upwards [(measurePreserving_mul_left μ p).quasiMeasurePreserving.ae hs] with b hb
    rw [← lastRow_mul]
    exact norm_eq_zero.mpr hb
  simpa only [norm_eq_zero] using hf'.exists

include hu hi in
/-- Mackey criterion in row-space coordinates.
`sep` is uniqueness of Fourier transform. -/
theorem criterion {G : Type} [Group G] [TopologicalSpace G]
    {π : HilbRep G} [Nontrivial π] (T : π →ₗᵢ[ℂ] Lp σ 2 ν)
    (χ : (X) → (X) → ℂ) (h0 : ∀ x, χ 0 x = 1)
    (sep : ∀ f : (X) → ℂ, Integrable f ν →
      (∀ a, (∫ x, χ a x * f x ∂ν) = 0) → ∀ᵐ x ∂ν, f x = 0)
    (hT : ∀ (b : H) (a : X), ∃ (g : G) (c : ℂ), c ≠ 0 ∧
      ∀ v, ∀ᵐ x ∂ν, T (π.ρ g v) x = (c * χ a x) • σ.ρ b (T v (x ᵥ* b.val))) :
    π.Irred := by
  refine irred_iff.mpr (fun v w hw he => ?_)
  have hor (b : H) : ∀ᵐ x ∂ν, ⟪T w x, σ.ρ b (T v (x ᵥ* b.val))⟫_ℂ = 0 := by
    apply sep
    · obtain ⟨g, c, hc, h⟩ := hT b 0
      refine ((L2.integrable_inner (𝕜 := ℂ) (T w) (T (π.ρ g v))).const_mul c⁻¹).congr ?_
      filter_upwards [h v] with x hx
      rw [hx, inner_smul_right, h0, mul_one, inv_mul_cancel_left₀ hc]
    · intro a
      obtain ⟨g, c, hc, h⟩ := hT b a
      apply (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc
      rw [← he g, ← T.inner_map_map, L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [h v] with x hx
      rw [hx, inner_smul_right, mul_assoc]
  obtain ⟨b, hb⟩ := fubini hu hi (T v) (T w) ((T.injective.ne hw).trans_eq (map_zero _)) hor
  obtain ⟨g, c, -, h⟩ := hT b 0
  apply π.ρ_injective g
  apply T.injective
  rw [map_zero, map_zero]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ..).symm
  filter_upwards [hb, h v] with x hx hx'
  rw [hx', hx, map_zero, smul_zero]
  rfl

end OAI.NumberTheory.Langlands.ArchGL.Mira
