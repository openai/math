module

public import OAI.NumberTheory.Langlands.Arch.Detection
import OAI.NumberTheory.Langlands.Arch.ArchWhittakerTransfer
import OAI.NumberTheory.Langlands.HilbRep.Iso
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-!
# Detection on the full cell, by induction

Given open-cell restriction (`Collar`) and detection in the recursion step
(`StepBoundary`), we get detection for principal series on the full cell.
As an immediate consequence, we get Whittaker uniqueness for principal series.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open MGL HilbRep

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

/-! ## The upper unipotent coordinates -/

private abbrev single (g : MGL n K) : ∀ i, MGL ((lastBlocks n).size i) K :=
  Pi.mulSingle false g

private def join (z : unip n K) (y : (lastBlocks n).unipotent K) : unip (n+1) K :=
  ⟨(lastBlocks n).block (single z.val) * y.val, by
    refine (unip _ _).mul_mem ((Blocks.block_mem_unip ..).mpr ?_)
      ((lastBlocks n).unipotent_le_unip y.prop)
    rintro (_|_) <;> simp [single]⟩

private lemma continuous_join : Continuous (Function.uncurry (join (n := n) (K := K))) := by
  have hs : Continuous (single (n := n) (K := K)) := by
    refine continuous_pi (fun i => ?_)
    cases i <;> simp [single]
    · exact continuous_id
    · exact continuous_const
  exact Continuous.subtype_mk (((lastBlocks n).continuous_block.comp
    (hs.comp (continuous_subtype_val.comp continuous_fst))).mul
    (continuous_subtype_val.comp continuous_snd)) _

private lemma one_of_unip {g : MGL 1 K} (hg : g ∈ unip 1 K) : g = 1 := by
  ext i j
  exact (mem_unip.mp hg) (Subsingleton.elim j i).le

private lemma join_surj (x : unip (n+1) K) : ∃ z y, join z y = x := by
  let s := lastBlocks n
  let g : s.parabolic K := ⟨x, s.borel_le_parabolic (unip_le_borel x.prop)⟩
  have hm := (s.mem_unip_iff_proj g).mp x.prop
  let z : unip n K := ⟨_,hm false⟩
  have he : single z.val = s.proj g := by
    funext i
    cases i
    · simp [single,z]
    · simpa [single] using (one_of_unip (hm true)).symm
  let b := s.blockP (single z.val)
  have hy := (s.mem_unipotent_iff_proj (b⁻¹ * g)).mpr (by simp [b,he])
  refine ⟨z,⟨_,hy⟩,Subtype.ext ?_⟩
  exact mul_inv_cancel_left b.val x.val

/-! ## Support compatibility -/

variable [LocalFld K] [IsArch K]
  (χ : Fin (n+1) → LocalChar K)

omit [IsArch K] in
private lemma step_action (g : MGL n K) (v : principalTail χ) :
    (principalStep χ).ρ (single g) v = (principalTail χ).ρ g v := by
  rw [extendLast_ρ]
  simp [single]

-- A form of `RecIso` using smooth vectors.
private lemma recursion [HasArchRecur] :
    ∃ E : (recur χ).Smooth ≃L[ℂ] (principal χ).Smooth,
      (∀ g f, E ((recur χ).sρ g f) = (principal χ).sρ g (E f)) ∧
      ∀ f g, ∃ v : (principalTail χ).Smooth,
        v.val = ((lastBlocks n).lowerSpec K).sect (principalStep χ) f g ∧
        principalSect (χ ∘ Fin.castSucc) v 1 = principalSect χ (E f) g := by
  obtain ⟨e,he,h⟩ := HasArchRecur.recIso χ
  let E := (smoothIso e he).symm
  refine ⟨E,smoothIso_symm_sρ e he,fun f g => ?_⟩
  obtain ⟨v,hv,h'⟩ := h (E _) ((recur χ).sρ g f) (e.apply_symm_apply _)
  rw [smoothIso_symm_sρ, principalSect_sρ, one_mul] at h'
  exact ⟨v,hv,h'⟩

private def onN {m : ℕ} (η : Fin m → LocalChar K) (v : (principal η).Smooth)
    (z : unip m K) : ℂ := principalSect η v z.val

private lemma cell_support [HasArchInd] (v : (principalTail χ).Smooth)
    (hv : HasCompactSupport (onN (χ ∘ Fin.castSucc) v))
    (f : (recur χ).Smooth) {β : (lastBlocks n).unipotent K → ℂ} (sβ : HasCompactSupport β)
    (hf : ∀ y : (lastBlocks n).unipotent K,
      ((lastBlocks n).lowerSpec K).sect (principalStep χ) f y.val = β y • v.val)
    (F : (principal χ).Smooth)
    (hF : ∀ g, ∃ w : (principalTail χ).Smooth,
      w.val = ((lastBlocks n).lowerSpec K).sect (principalStep χ) f g ∧
      principalSect (χ ∘ Fin.castSucc) w 1 = principalSect χ F g) :
    HasCompactSupport (onN χ F) := by
  let s := lastBlocks n
  let S := s.lowerSpec K
  refine HasCompactSupport.of_support_subset_isCompact
    ((IsCompact.prod hv sβ).image continuous_join) ?_
  rintro x hx
  obtain ⟨z,y,rfl⟩ := join_surj x
  let p : s.lower K := ⟨_,s.block_mem_lower (single z.val)⟩
  obtain ⟨w,hw,h⟩ := hF (S.emb p * y.val)
  rw [S.sect_emb, hf, map_smul] at hw
  have hp : S.proj p = single z.val := s.lowerProj_block _
  rw [hp, step_action] at hw
  let η := χ ∘ Fin.castSucc
  let ℓ : (principalTail χ).Smooth →L[ℂ] ℂ :=
    ((Blocks.ones n).lowerSpec K).sectAt ((Blocks.ones n).leviLine η) 1
  have hn : ℓ w ≠ 0 := fun eq => hx (h.symm.trans eq)
  have hw' : w = (S.half p : ℂ) • β y • (principalTail χ).sρ z.val v :=
    HilbRep.Smooth.ext hw
  have hz : ℓ ((principalTail χ).sρ z.val v) = onN η v z := by
    change principalSect η _ 1 = _
    rw [principalSect_sρ, one_mul]
    rfl
  rw [hw', map_smul, map_smul, hz, smul_eq_mul, smul_eq_mul] at hn
  obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).2
  exact ⟨(z,y), ⟨subset_tsupport _ hz,subset_tsupport _ hy⟩, rfl⟩

private lemma extension [HasArchRecur] :
    ∃ J : (principalTail χ).Smooth ≃L[ℂ] (principalStep χ).Smooth,
      (∀ v, (J v).val = v.val) ∧
      ∀ g v, J ((principalTail χ).sρ g v) = (principalStep χ).sρ (single g) (J v) := by
  obtain ⟨e,he⟩ := HasArchRecur.extendLast_smooth (principalTail χ) (χ (Fin.last n))
  have hj v : (e.symm v).val = v.val := by rw [← he, e.apply_symm_apply]
  refine ⟨e.symm,hj,fun g v => HilbRep.Smooth.ext ?_⟩
  rw [hj, val_sρ, val_sρ, hj, step_action]

private lemma precomp_ne {X Y : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℂ Y]
    {T : Y →L[ℂ] ℂ} (hT : T ≠ 0) (E : X ≃L[ℂ] Y) :
    T.comp E.toContinuousLinearMap ≠ 0 := by
  intro h
  apply hT
  refine ContinuousLinearMap.ext fun y => ?_
  obtain ⟨x,rfl⟩ := E.surjective y
  exact DFunLike.congr_fun h x

/-! ## Detection by induction -/

variable [HasArchRecur] [StepBoundary] [Collar]

private lemma detected_aux (ψ : AddCharacter K) (hψ : ψ ≠ 1)
    (χ : Fin n → LocalChar K) :
    ∀ T ∈ wh ψ (principal χ), T ≠ 0 → Detected (Blocks.ones n) T := by
  induction n with
  | zero =>
    intro T _ hT
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hT
    exact ⟨v, show HasCompactSupport (onN χ v) from
      (isClosed_tsupport _).isCompact, hv⟩
  | succ n ih =>
    intro T hT ht
    -- Move T to the model in the recursion step.
    obtain ⟨E,hE,e⟩ := recursion χ
    let T' := T.comp E.toContinuousLinearMap
    have hT' : T' ∈ wh ψ (recur χ) := comp_mem_wh hT hE
    have hd := StepBoundary.detected χ ψ hψ T' hT' (precomp_ne ht E)
    -- Restrict to the collar and transport to a nonzero functional on the tail.
    obtain ⟨β,sβ,hβ⟩ := Collar.exists_collar (lastBlocks n) ψ
    obtain ⟨P,hP,eP⟩ := hβ (principalStep χ)
    obtain ⟨J,hJ,eJ⟩ := extension χ
    let T₀ := (T'.comp P).comp J.toContinuousLinearMap
    have hT₀ : T₀ ∈ wh ψ (principalTail χ) := by
      intro u v
      change T' (P (J _)) = _
      rw [eJ]
      exact (eP T' hT').1 false u _
    have ht₀ : T₀ ≠ 0 := precomp_ne ((eP T' hT').2 hd) J
    obtain ⟨v,sv,hv⟩ := ih _ T₀ hT₀ ht₀
    -- Lift the detecting vector; control support by open-cell coordinates.
    refine ⟨E (P (J v)), cell_support χ v sv (P (J v)) sβ (fun y => ?_) _ (e _), hv⟩
    rw [hP, hJ]

private lemma unique_aux (χ : Fin n → LocalChar K) :
    WhUnique (principal χ) := by
  intro ψ hψ T hT ht S hS
  obtain ⟨_, -, h⟩ := Collar.exists_collar (Blocks.ones n) ψ
  let τ := (Blocks.ones n).leviLine χ
  obtain ⟨P,-,hP⟩ := h τ
  have sep F (hF : F ∈ wh ψ (principal χ)) (hf : F ≠ 0) : F.comp P ≠ 0 :=
    (hP F hF).2 (detected_aux ψ hψ χ F hF hf)
  obtain ⟨w,hw⟩ := DFunLike.ne_iff.mp (sep T hT ht)
  change T (P w) ≠ 0 at hw
  let val (v : τ.Smooth) : ℂ := v.val
  have hz : val w ≠ 0 := fun h => hw (by rw [show w = 0 from HilbRep.Smooth.ext h]; simp)
  let c := S (P w) / T (P w)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  by_contra ne
  apply sep (S - c • T) (Submodule.sub_mem _ hS (Submodule.smul_mem _ _ hT)) ne
  have ew : (S - c • T).comp P w = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hw).symm
  refine ContinuousLinearMap.ext fun v => ?_
  rw [show v = (val v / val w) • w from HilbRep.Smooth.ext (div_mul_cancel₀ _ hz).symm,
    map_smul, ew, smul_zero]
  rfl

public theorem principalDetect_of_step : PrincipalDetect where
  detected χ ψ hψ := detected_aux ψ hψ χ
  unique := unique_aux

end OAI.NumberTheory.Langlands.Arch
