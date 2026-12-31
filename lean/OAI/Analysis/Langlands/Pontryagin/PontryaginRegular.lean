module

public import OAI.Analysis.Langlands.PontryaginAPI
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import OAI.Analysis.Langlands.Pontryagin.PontryaginAverage

/-!
# The regular representation: bidual embedding and a band-limited test function
-/

noncomputable section

set_option autoImplicit false

open Topology Set Function Filter

namespace OAI.Analysis.Langlands.Pontryagin

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

open _root_.MeasureTheory
open scoped InnerProductSpace

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
variable (μ : Measure G) [μ.IsHaarMeasure]

local notation "H" => Lp ℂ 2 μ

def tr (x : G) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_mul_left μ x)

lemma tr_ae (x : G) (v : H) : ∀ᵐ y ∂μ, tr μ x v y = v (x * y) :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_mul_left μ x)

lemma tr_mul (x y : G) (v : H) : tr μ x (tr μ y v) = tr μ (x * y) v := by
  apply Lp.ext
  filter_upwards [tr_ae μ x (tr μ y v), tr_ae μ (x * y) v,
    (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae (tr_ae μ y v)]
    with t ht ht' ht''
  rw [ht, ht', ht'', ← mul_assoc, mul_comm y x]

lemma tr_one (v : H) : tr μ 1 v = v := by
  apply Lp.ext
  filter_upwards [tr_ae μ 1 v] with t ht
  rwa [one_mul] at ht

def reg : G →* H ≃ₗᵢ[ℂ] H where
  toFun x :=
    { tr μ x with
      invFun := tr μ x⁻¹
      left_inv := fun v => by
        change tr μ x⁻¹ (tr μ x v) = _
        rw [tr_mul, inv_mul_cancel, tr_one]
      right_inv := fun v => by
        change tr μ x (tr μ x⁻¹ v) = _
        rw [tr_mul, mul_inv_cancel, tr_one] }
  map_one' := LinearIsometryEquiv.ext (tr_one μ)
  map_mul' x y := LinearIsometryEquiv.ext (fun v => (tr_mul μ x y v).symm)

lemma reg_cont [LocallyCompactSpace G] [μ.InnerRegularCompactLTTop] (v : H) :
    Continuous (fun x => reg μ x v) := by
  let g (x : G) : C(G, G) := ⟨(x * ·), continuous_const.mul continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_fst.mul continuous_snd)
  exact (continuous_const (y := v)).compMeasurePreservingLp hg
    (measurePreserving_mul_left μ) (by simp)

section
omit [IsTopologicalGroup G] [μ.IsHaarMeasure]

lemma mem_mod (c : PontryaginDual G) (v : H) :
    MemLp (fun x => (c x : ℂ) * v x) 2 μ := by
  have hc : Continuous (fun x => (c x : ℂ)) := by fun_prop
  exact (Lp.memLp v).mono
    (hc.aestronglyMeasurable.mul (Lp.memLp v).aestronglyMeasurable)
    (Eventually.of_forall fun x => by simp)

def md (c : PontryaginDual G) (v : H) : H :=
  (mem_mod μ c v).toLp _

lemma md_ae (c : PontryaginDual G) (v : H) : ∀ᵐ x ∂μ, md μ c v x = (c x : ℂ) * v x :=
  (mem_mod μ c v).coeFn_toLp

lemma md_inv (c : PontryaginDual G) (v : H) : md μ c⁻¹ (md μ c v) = v := by
  apply Lp.ext
  filter_upwards [md_ae μ c⁻¹ (md μ c v), md_ae μ c v] with x h h'
  rw [h, h', ← mul_assoc, ← Circle.coe_mul]
  change (↑((c x)⁻¹ * c x) : ℂ) * v x = _
  simp

def modulation (c : PontryaginDual G) : H ≃ₗᵢ[ℂ] H where
  toFun := md μ c
  invFun := md μ c⁻¹
  left_inv := md_inv μ c
  right_inv := fun v => by simpa using md_inv μ c⁻¹ v
  map_add' v w := by
    apply Lp.ext
    filter_upwards [md_ae μ c (v + w), md_ae μ c v, md_ae μ c w,
      Lp.coeFn_add v w, Lp.coeFn_add (md μ c v) (md μ c w)] with x h hv hw h' h''
    rw [h, h', h'', Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
  map_smul' a v := by
    change _ = a • md μ c v
    apply Lp.ext
    filter_upwards [md_ae μ c (a • v), md_ae μ c v,
      Lp.coeFn_smul a v, Lp.coeFn_smul a (md μ c v)] with x h hv h' h''
    rw [h, h', h'', Pi.smul_apply, Pi.smul_apply, hv, mul_smul_comm]
  norm_map' v := by
    change ‖md μ c v‖ = ‖v‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae (Lp.memLp _).aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable
    filter_upwards [md_ae μ c v] with x h
    simp [h]

end

lemma reg_modulation (c : PontryaginDual G) (x : G) (v : H) :
    reg μ x (modulation μ c v) = (c x : ℂ) • modulation μ c (reg μ x v) := by
  apply Lp.ext
  change ∀ᵐ y ∂μ, tr μ x (md μ c v) y = ((c x : ℂ) • md μ c (tr μ x v) : H) y
  filter_upwards [tr_ae μ x (md μ c v), tr_ae μ x v, md_ae μ c (tr μ x v),
    (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae (md_ae μ c v),
    Lp.coeFn_smul (c x : ℂ) (md μ c (tr μ x v))] with y h h' h'' h₁ h₂
  rw [h, h₁, h₂, Pi.smul_apply, h'', h', map_mul, Circle.coe_mul, smul_eq_mul, mul_assoc]

variable [LocallyCompactSpace G] [T2Space G]

lemma exists_local_vec (U : Set G) (hU : U ∈ 𝓝 1) :
    ∃ v : H, v ≠ 0 ∧ ∀ x ∉ U, ⟪v, reg μ x v⟫_ℂ = 0 := by
  obtain ⟨V, hV, W, hW, h⟩ := mem_nhds_prod_iff.mp
    ((continuous_fst.div' continuous_snd).tendsto (1, 1) (show U ∈ 𝓝 (1 / 1) by simpa using hU))
  obtain ⟨K, hK, hk, hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hV hW))
  rw [mem_interior_iff_mem_nhds] at hk
  have hsub := hs.trans interior_subset
  have hf : μ K < ⊤ := hK.measure_lt_top
  have hp : 0 < μ.real K := ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hk).ne' hf.ne
  let v : H := indicatorConstLp 2 hK.measurableSet hf.ne 1
  have hv : v =ᵐ[μ] K.indicator (fun _ => 1) := indicatorConstLp_coeFn
  refine ⟨v, norm_pos_iff.mp ?_, fun x hx => ?_⟩
  · rw [norm_indicatorConstLp (by simp) (by simp)]
    rw [norm_one, one_mul]
    exact Real.rpow_pos_of_pos hp _
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [tr_ae μ x v, hv, (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae hv]
    with y h₁ h₂ h₃
  change ⟪v y, tr μ x v y⟫_ℂ = 0
  rw [h₁, h₂, h₃]
  by_cases hy : y ∈ K
  · have hn : x * y ∉ K := by
      intro hk
      have : x * y / y ∈ U := h (show (x * y, y) ∈ _ from ⟨(hsub hk).1, (hsub hy).2⟩)
      exact hx (by simpa using this)
    simp [hn]
  · simp [hy]

omit [MeasurableSpace G] [BorelSpace G] in
public lemma bidual_embedding : IsEmbedding (bidual G) := by
  borelize G
  let μ := (Measure.haar : Measure G)
  refine IsInducing.isEmbedding (IsTopologicalGroup.isInducing_iff_nhds_one.mpr ?_)
  refine le_antisymm (tendsto_iff_comap.mp (by simpa using (bidual G).continuous.tendsto 1)) ?_
  intro U hU
  obtain ⟨v, hv, h⟩ := exists_local_vec μ U hU
  have ht := tendsto_const_nhds (x := v) |>.inner (𝕜 := ℂ)
    (tendsto_repr (reg μ) (reg_cont μ)
      (x := id) (tendsto_comap (f := bidual G) (x := 𝓝 1)) v)
  have hn : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  exact mem_of_superset (ht.eventually_ne hn) (fun x hx => by_contra fun hx' => hx (h x hx'))

public lemma exists_bandlimited [μ.InnerRegularCompactLTTop]
    {U : Set (PontryaginDual G)} (hU : U ∈ 𝓝 1) :
    ∃ f : G → ℂ, Integrable f μ ∧ ∫ x, f x ∂μ ≠ 0 ∧
      ∀ c : PontryaginDual G, c ∉ U → ∫ x, (c x : ℂ) * f x ∂μ = 0 := by
  have : Nontrivial H := by
    obtain ⟨v, hv, -⟩ := exists_local_vec μ univ univ_mem
    exact ⟨v, 0, hv⟩
  obtain ⟨v, hv, h⟩ := exists_vec (reg μ) (reg_cont μ) hU
  refine ⟨fun x => ⟪v x, v x⟫_ℂ, ?_, ?_, fun c hc => ?_⟩
  · exact L2.integrable_inner v v
  · rw [← L2.inner_def]
    exact inner_self_ne_zero.mpr hv
  rw [← h c hc (modulation μ c) (reg_modulation μ c), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [md_ae μ c v] with x hx
  change _ = ⟪v x, md μ c v x⟫_ℂ
  rw [hx, ← smul_eq_mul (c x : ℂ) (v x), inner_smul_right]

end OAI.Analysis.Langlands.Pontryagin
