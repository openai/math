module

public import OAI.NumberTheory.Langlands.Arch.Detection
public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.ArchIndTower
public import OAI.NumberTheory.Langlands.Arch.ExactParInd.Exact
import OAI.NumberTheory.Langlands.HilbRep.SmoothTensor
import OAI.NumberTheory.Langlands.SmoothTensorSwap
import OAI.NumberTheory.Langlands.HilbRep.Iso

/-!
# Detection on a parabolic cell by stages

Deduction of transfer of nonvanishing of Whittaker functionals under
induced maps.
-/

namespace OAI.NumberTheory.Langlands.Arch

open MGL HilbRep Topology
open scoped Pointwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
  {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

section

omit [IsArch K] in
private lemma mem_cell (x : unip n K) :
    x.val ∈ (s.lowerSpec K).cell (s.unipotent K) := by
  let g : s.parabolic K := ⟨x.val, s.borel_le_parabolic (unip_le_borel x.prop)⟩
  let b := s.blockP (s.proj g)
  let b' : s.lower K := ⟨b.val, s.block_mem_lower _⟩
  let y : s.unipotent K :=
    ⟨_, (s.mem_unipotent_iff_proj (b⁻¹ * g)).mpr (by simp [b])⟩
  exact ⟨(b', y), mul_inv_cancel_left b.val x.val⟩

variable [HasArchCell]

private lemma support_stages {χ : Fin n → LocalChar K}
    (v : (principal χ).Smooth)
    (hv : HasCompactSupport (fun x : unip n K => principalSect χ v x.val))
    (F : s.unipotent K → s.leviPrincipal χ)
    (hF : ∀ y, (∀ m, principalSect χ v (s.block m * y.val) = 0) → F y = 0) :
    HasCompactSupport F := by
  let f := principalSect χ v
  let C := Subtype.val '' tsupport (fun x : unip n K => f x.val)
  have hC : IsCompact C := IsCompact.image hv continuous_subtype_val
  -- Even off the cell, if the value is nonzero then we have a representative in C.
  let D := (s.lower K : Set (MGL n K)) * C
  have hD : IsClosed D := s.isClosed_lower.mul_right_of_isCompact hC
  let t := Blocks.ones n
  have hd (g) : f g = 0 ∨ g ∈ D := by
    have hf : Continuous f :=
      ((t.lowerSpec K).sect_mem (t.leviLine χ) v).1
    apply closure_minimal _ ((isClosed_eq hf continuous_const).union hD) ((t.cellProps K).dense g)
    rintro _ ⟨⟨b,x⟩,rfl⟩
    change principalSect χ v (b.val * x.val) = 0 ∨ b.val * x.val ∈ D
    by_cases hz : principalSect χ v x.val = 0
    · exact .inl (by rw [principalSect_lower, hz, mul_zero])
    · exact .inr ⟨b.val, s.mem_lower_iff_transpose.mpr (s.borel_le_parabolic
        (t.mem_lower_iff_transpose.mp b.prop)), x.val, ⟨x,subset_tsupport _ hz,rfl⟩, rfl⟩
  -- Project C in outer-cell coordinates.
  have hC' : IsCompact ((s.lowerSpec K).mulMap (s.unipotent K) ⁻¹' C) := by
    rw [(s.cellProps K).isOpenEmbedding.isInducing.isCompact_iff,
      Set.image_preimage_eq_of_subset ?_]
    · exact hC
    · rintro _ ⟨x,-,rfl⟩
      exact mem_cell s x
  refine HasCompactSupport.of_support_subset_isCompact (hC'.image continuous_snd) ?_
  intro y hy
  obtain ⟨m,hm⟩ := not_forall.mp (mt (hF y) hy)
  obtain ⟨b,hb,x,hx,e⟩ := (hd _).resolve_left hm
  let p : s.lower K := (⟨b,hb⟩ : s.lower K)⁻¹ * ⟨_,s.block_mem_lower m⟩
  refine ⟨(p,y), ?_, rfl⟩
  change b⁻¹ * s.block m * y.val ∈ C
  rwa [mul_assoc, ← e, inv_mul_cancel_left]

variable [HasArchTower] [PrincipalDetect] (ψ : AddCharacter K) (hψ : ψ ≠ 1)

include hψ

private lemma detected_concat (χ : Fin n → LocalChar K)
    {T : (s.lowerInd (s.leviPrincipal χ)).Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ _) (ht : T ≠ 0) :
    Detected s T := by
  obtain ⟨e,he,h⟩ := (s.towerProps K).principal_stages χ
  let E := (smoothIso e he).toContinuousLinearMap
  have hm : T.comp E ∈ wh ψ (principal χ) := comp_mem_wh hT (smoothIso_sρ e he)
  have hn : T.comp E ≠ 0 := whExact_of_dense
    (show DenseRange E from (smoothIso e he).surjective.denseRange) T hT ht
  obtain ⟨v,hv,hv'⟩ := PrincipalDetect.detected χ ψ hψ _ hm hn
  refine ⟨E v, support_stages s v hv _ (fun y => (h v (E v) rfl _).mpr), hv'⟩

/-- In induction from principal series, any nonzero Whittaker functional
is detected on the cell. -/
public lemma detected_parInd (χ : ∀ i, Fin (s.size i) → LocalChar K) :
    ∀ T ∈ wh ψ (s.parInd fun i => principal (χ i)), T ≠ 0 → Detected s T := by
  have : ∃ η : Fin n → LocalChar K, χ = fun i => η ∘ s.coord i := by
    let f (x : Σ i, Fin (s.size i)) := χ x.1 x.2
    refine ⟨f ∘ s.equiv.symm, ?_⟩
    funext i j
    simp [Function.comp, s.equiv_symm_coord, f]
  obtain ⟨η,rfl⟩ := this
  exact fun _ => detected_concat s ψ hψ η

end

open Function

/-- Nonvanishing on a tensor product after applying Wh-exact maps. -/
private lemma replace_pure {ψ : AddCharacter K}
    {π σ : ∀ i, HilbRep (MGL (s.size i) K)}
    (T : ∀ i, (π i).Smooth →L[ℂ] (σ i).Smooth)
    (hT : ∀ i, WhExact ψ (T i))
    (L : (tensor σ).Smooth →L[ℂ] ℂ)
    (hL : ∀ i (u : unip (s.size i) K) v,
      L ((tensor σ).sρ (Pi.mulSingle i u.val) v) = ψ.whit u * L v)
    (hne : L ≠ 0) :
    ∃ x : ∀ i, (π i).Smooth, L (smoothTensorPure σ (fun i => T i (x i))) ≠ 0 := by
  suffices ∀ s : Finset ι, ∃ y, L (smoothTensorPure σ y) ≠ 0 ∧
      ∀ i ∈ s, y i ∈ Set.range (T i) by
    obtain ⟨y,hy,h⟩ := this .univ
    choose x hx using fun i => h i (Finset.mem_univ _)
    exact ⟨x,by simpa only [hx] using hy⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true]
    by_contra! h
    have h' : Submodule.span ℂ (Set.range (smoothTensorPure σ)) ≤ L.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨y,rfl⟩
      exact h y
    apply hne
    ext v
    exact closure_minimal h' L.isClosed_ker (dense_smoothTensorPure σ v)
  | @insert i t _ ih =>
    obtain ⟨y,hy,h⟩ := ih
    let M := L.comp ((smoothTensorPureCLM σ).toContinuousLinearMap y i)
    have hM : M ∈ wh ψ (σ i) := by
      intro u v
      change L (smoothTensorPure σ (update y i _)) =
        ψ.whit u * L (smoothTensorPure σ (update y i v))
      rw [← hL, sρ_smoothTensorPure]
      congr 2
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    have hn : M ≠ 0 := fun e => hy (by
      have hh : L (smoothTensorPure σ (update y i (y i))) = 0 :=
        DFunLike.congr_fun e (y i)
      simpa using hh)
    obtain ⟨v,hv⟩ : ∃ v, M (T i v) ≠ 0 := by
      by_contra! hh
      exact hT i M hM hn (ContinuousLinearMap.ext hh)
    refine ⟨update y i (T i v), hv, fun j hj => ?_⟩
    by_cases he : j = i
    · subst j; simp
    · rw [update_of_ne he]
      exact h j ((Finset.mem_insert.mp hj).resolve_left he)

public theorem exactParInd_proof [HasArchCell] [HasArchTower] [Collar] [PrincipalDetect] :
    ExactParInd where
  exact_map {K} _ _ _ {_ _} _ _ s π χ {ψ} hψ := by
    intro σ T B A hB hA eA hT L hL hne
    obtain ⟨β, -, h⟩ := Collar.exists_collar s ψ
    obtain ⟨P,hP,-⟩ := h (tensor π)
    obtain ⟨Q,hQ,h⟩ := h (tensor σ)
    have e (v) : A (P v) = Q (B v) := by
      refine (s.cellProps K).ext_smooth fun y => ?_
      rw [hQ]
      let f := (s.lowerSpec K).eval (tensor π)
        ((s.parInd π).sρ y.val (P v))
      have hf : f = β y • v := HilbRep.Smooth.ext (hP v y)
      change ((s.lowerSpec K).eval (tensor σ)
        ((s.parInd σ).sρ y.val (A (P v)))).val = _
      rw [← hA, eA]
      change (B f).val = _
      rw [hf, map_smul]
      rfl
    obtain ⟨h1,h2⟩ := h L hL
    obtain ⟨x,hx⟩ := replace_pure s T hT (L.comp Q) h1
      (h2 (detected_parInd s ψ hψ χ L hL hne))
    have eb : B (smoothTensorPure π x) = smoothTensorPure σ (fun i => T i (x i)) :=
      HilbRep.Smooth.ext (hB x _ rfl)
    intro h0
    apply hx
    rw [← eb, ContinuousLinearMap.comp_apply, ← e]
    exact DFunLike.congr_fun h0 _

end OAI.NumberTheory.Langlands.Arch
