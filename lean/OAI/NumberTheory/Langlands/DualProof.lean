module

public import OAI.NumberTheory.Langlands.ArchIndRegular
public import OAI.NumberTheory.Langlands.ArchIndDual
public import OAI.NumberTheory.Langlands.HilbRep.Paired
import OAI.NumberTheory.Langlands.IndSpec.CompactIso
import OAI.NumberTheory.Langlands.MaxKBlocks
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Induced pairings via the compact model

A pairing on inducing representations intertwines on the compact Levi
if the first representation unitary there. Use it to identify the compact
models; invariance follows by the kMean shift identity.
-/

namespace OAI.NumberTheory.Langlands

open scoped InnerProductSpace

namespace IndSpec.Geometry

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace M]
  {τ τ' : HilbRep M} {e : τ ≃ₗᵢ[ℂ] τ'}
  (hp : τ.Paired τ' e)

include hp

lemma intertwines_unitary (g : M) (h : ∀ v, ‖τ.ρ g v‖ = ‖v‖) (v) :
    e (τ.ρ g v) = τ'.ρ g (e v) := by
  let T : τ →ₗᵢ[ℂ] τ := ⟨(τ.ρ g).toLinearMap, h⟩
  apply ext_inner_left ℂ
  intro w
  obtain ⟨w, rfl⟩ := e.surjective w
  obtain ⟨w, rfl⟩ := τ.ρ_surjective g w
  rw [hp, e.inner_map_map, e.inner_map_map]
  exact T.inner_map_map w v

variable [IsMatrixLie G] [IsMatrixLie M] {s : IndSpec G P M}
  (d : s.Geometry) (hu : ∀ (h : s.H) v, ‖τ.ρ (s.proj h) v‖ = ‖v‖)

include d hu

lemma onK_equiv :
    ∃ a : s.onK τ ≃ₗ[ℂ] s.onK τ', ∀ f k, (a f).val k = e (f.val k) := by
  have he (h : s.H) := intertwines_unitary hp (s.proj h) (hu h)
  refine ⟨{
    toFun f := ⟨⟨fun k => e (f.val k), e.continuous.comp f.val.continuous⟩,
      (d.mem_onK _).mpr (fun h k => ?_)⟩
    invFun f := ⟨⟨fun k => e.symm (f.val k), e.symm.continuous.comp f.val.continuous⟩,
      (d.mem_onK _).mpr (fun h k => e.injective ?_)⟩
    left_inv _ := Subtype.ext (ContinuousMap.ext fun _ => e.symm_apply_apply _)
    right_inv _ := Subtype.ext (ContinuousMap.ext fun _ => e.apply_symm_apply _)
    map_add' f g := Subtype.ext (ContinuousMap.ext fun k => map_add e (f.val k) (g.val k))
    map_smul' c f := Subtype.ext (ContinuousMap.ext fun k => map_smul e c (f.val k)) },
    fun _ _ => rfl⟩
  · simp only [ContinuousMap.coe_mk]
    rw [(d.mem_onK _).mp f.property h k, he]
  · simp only [ContinuousMap.coe_mk]
    rw [he, e.apply_symm_apply, e.apply_symm_apply, (d.mem_onK _).mp f.property h k]

variable [s.Sound]

lemma extend :
    ∃ E : s.ind τ ≃ₗᵢ[ℂ] s.ind τ', ∀ f f',
      ⟪E (s.encode τ f), s.encode τ' f'⟫_ℂ = s.kMean (fun x => ⟪e (f.val x), f'.val x⟫_ℂ) := by
  let := d.compact
  obtain ⟨a, ha⟩ := onK_equiv hp d hu
  let A := (s.restrEquiv τ).trans (a.trans (s.restrEquiv τ').symm)
  have hA f (k : s.K) : (A f).val k = e (f.val k) := by
    simp only [A, LinearEquiv.trans_apply, restrEquiv_symm_apply, ha, restrEquiv_apply]
  have hn f : ‖s.encode τ' (A f)‖ = ‖s.encode τ f‖ :=
    (s.compactModel τ').norm_eq_of_pointwise (s.compactModel τ) _ _ fun k => by
      rw [hA, e.norm_map]
  let E := A.extendOfIsometry (s.encode τ) (s.encode τ') (s.compactModel τ).dense
    (s.compactModel τ').dense hn
  refine ⟨E, fun f f' => ?_⟩
  have hf : E (s.encode τ f) = s.encode τ' (A f) := A.extendOfIsometry_eq ..
  let := borel s.K
  let : BorelSpace s.K := ⟨rfl⟩
  rw [hf, (s.compactModel τ').inner_eq, kMean_eq, kMean_eq]
  simp only [hA]

public lemma paired :
    ∃ E : s.ind τ ≃ₗᵢ[ℂ] s.ind τ', (s.ind τ).Paired (s.ind τ') E ∧
      ∀ (v : (s.ind τ).Smooth) (w : (s.ind τ').Smooth),
        ⟪E v.val, w.val⟫_ℂ =
          s.kMean (fun g => ⟪e (s.sect τ v g), s.sect τ' w g⟫_ℂ) := by
  obtain ⟨E, hE⟩ := extend hp d hu
  refine ⟨E, fun g v w => ?_, fun v w => ?_⟩
  · have dense := (s.compactModel τ).dense.prodMap (s.compactModel τ').dense
    let p (z : s.ind τ × s.ind τ') : Prop :=
      ⟪E ((s.ind τ).ρ g z.1), (s.ind τ').ρ g z.2⟫_ℂ = ⟪E z.1, z.2⟫_ℂ
    change p (v, w)
    refine dense.induction_on (v,w) ?_ ?_
    · apply isClosed_eq <;> fun_prop
    rintro ⟨f, f'⟩
    simp only [p, Prod.map_apply]
    rw [← encode_shift, ← encode_shift, hE, hE]
    apply kMean_shift ((e.continuous.comp f.property.1).inner f'.property.1)
    intro p x
    simp only [Function.comp_apply, f.property.2 p, f'.property.2 p, map_smul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, hp (s.proj p), sq, mul_assoc]
  · rw [← s.encode_sect τ v, ← s.encode_sect τ' w, hE]

end IndSpec.Geometry

public theorem proveDual [HasArchInd] [HasLowerRegular] : HasArchDual where
  lowerDual s K _ _ _ := by
    intro τ τ' e hp hu
    exact IndSpec.Geometry.paired (s := s.lowerSpec K) (τ := τ) (τ' := τ')
      (e := e) hp (s.lower_regular K).toGeometry
      (fun h => hu (s.lowerProj h.val) (s.lowerProj_mem_maxK h.val h.property))

end OAI.NumberTheory.Langlands
