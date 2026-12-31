module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Global
public import OAI.NumberTheory.Langlands.GField.Toll
public import OAI.NumberTheory.Langlands.VisibleCp
public import OAI.NumberTheory.Langlands.Cyclo

import OAI.NumberTheory.Langlands.GField.TollUpper
import OAI.NumberTheory.Langlands.LFieldCountable
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.RootBreak
import OAI.NumberTheory.Langlands.AbsGal.AbsIndex

import OAI.NumberTheory.Langlands.PlacesRational

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Filter IntermediateField

variable {p : ℕ} [hp : Fact p.Prime] (α : ClosureHom ℚ ℚ_[p])

attribute [local instance high] IntermediateField.algebra' in
private lemma level (x : AlgClosure ℚ) :
    ∃ F : GField, x ∈ F.subfield ∧ ∀ g : AbsGal ℚ,
      (∀ τ : AbsGal ℚ, g (τ x) = τ x) → g ∈ F.U := by
  let E : LField := ⟨ℚ⟮x⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
  refine ⟨E.normal, E.le_normal (mem_adjoin_simple_self _ _), fun g h => ?_⟩
  change g ∈ E.normal.U.toSubgroup
  rw [LField.U_normal]
  intro τ
  let u := τ * g * τ⁻¹
  have he : u x = x := (congrArg τ (h τ⁻¹)).trans (τ.apply_symm_apply _)
  have he' : u.toAlgHom.comp ℚ⟮x⟯.val = ℚ⟮x⟯.val := by
    apply adjoin_algHom_ext
    rintro _ rfl
    exact he
  refine LField.mem_U.mpr (fun y => ?_)
  exact DFunLike.congr_fun he' ⟨E.emb y, show E.emb y ∈ E.subfield from
    LField.mem_subfield.mpr ⟨_,rfl⟩⟩

private lemma eventually_mem (F : GField) :
    ∀ᶠ u in atTop, ∀ σ ∈ AbsGal.upper ℚ_[p] u, α.galMap σ ∈ F.U := by
  filter_upwards [AbsGal.eventually_upper_subset ℚ_[p]
    ((F.U.isOpen.preimage α.galMap.continuous).mem_nhds (by simp))] with u hu σ hs
  exact hu hs

private lemma conjugate_level (y : AlgClosure ℚ) :
    ∀ᶠ C : ℝ in atTop, ∀ (n : ℕ) {x : AlgClosure ℚ}, x ^ (p^n) = y →
      ∃ F : GField, x ∈ F.subfield ∧ ∀ σ ∈ AbsGal.upper ℚ_[p] (n+C), α.galMap σ ∈ F.U := by
  obtain ⟨K,y,rfl⟩ := GField.exists_emb y
  let Y (τ : K.G) := α.bar (K.emb (τ y))
  choose D hD using fun τ => root_bound (Y τ)
  obtain ⟨u,hu⟩ := eventually_atTop.mp (eventually_mem α K)
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop 0,
    eventually_all.mpr (fun τ => eventually_ge_atTop (D τ))] with C hCu hC hCD n x hx
  obtain ⟨F,hxF,hF⟩ := level x
  refine ⟨F,hxF,fun σ hs => hF _ fun τ => ?_⟩
  apply α.bar.injective
  rw [ClosureHom.bar_galMap]
  refine hD (K.proj τ) n (by positivity) (by gcongr; exact hCD _) σ hs ?_ _ ?_
  · have h : α.galMap σ ∈ K.U := hu _ (hCu.trans (le_add_of_nonneg_left (by positivity))) σ hs
    unfold Y
    rw [← ClosureHom.bar_galMap, LField.mem_U.mp h]
  · unfold Y
    rw [← map_pow, ← map_pow, hx, ← K.emb_proj]

open _root_.NumberField

/-- Level for a global-root factor through index n, with optional tame-cyclotomic
and prior level spectators. -/
public lemma tower {a : unitBall (Tilt p (Cp p))} (ha : Root a) (K : GField) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n d : ℕ, ¬ p ∣ d →
      ∃ F : GField, K ≤ F ∧ GField.cyclo d ≤ F ∧ F.toll ⟨p,hp.out⟩ ≤ n+C ∧
        ∃ z : 𝓞 F, F.localCp α z = a.val.val n := by
  obtain ⟨y,-,hy⟩ := global_integer α _ ha
  obtain ⟨D,hD,h0,hK⟩ := ((conjugate_level α y).and
    ((eventually_ge_atTop 0).and (eventually_mem α K))).exists
  refine ⟨D+1,by positivity,fun n d hd => ?_⟩
  obtain ⟨x,hi,hx⟩ := global_integer α _ (ha.val n)
  have he : x ^ (p^n) = y := by
    apply (includeCp α).injective
    rw [map_pow,hx,hy]
    change _ = a.val.val 0
    simpa only [zero_add] using a.val.val_pow_p_pow n 0
  obtain ⟨L,hxL,hL⟩ := hD n he
  let S := GField.cyclo d
  let F := L ⊔ (K ⊔ S)
  refine ⟨F, le_sup_of_le_right le_sup_left, le_sup_of_le_right le_sup_right, ?_, ?_⟩
  · apply F.toll_of_upper α (by positivity)
    rw [← add_assoc, add_sub_cancel_right]
    intro σ hs
    apply (F.proj_eq_one (σ := α.galMap σ)).mpr
    unfold F
    rw [GField.toLField_sup,GField.toLField_sup,LField.U_sup,LField.U_sup]
    have le : D ≤ n+D := by simp
    refine ⟨hL σ hs,hK σ (AbsGal.upper_antitone _ le hs),?_⟩
    obtain ⟨v,hv⟩ := FinPlace.p_surjective (K := ℚ) ⟨p,hp.out⟩
    have h : v.p.val = p := congrArg Subtype.val hv
    have hS : v.Unram S := FinPlace.unram_cyclo v (by rwa [h])
    exact (S.unram_iff_visible α h).mp hS σ (AbsGal.upper_le_inertia _ _ hs)
  · have h : L ≤ F := le_sup_left
    obtain ⟨z,rfl⟩ := LField.mem_subfield.mp (h hxL)
    let := F.emb.toAlgebra
    refine ⟨⟨z,?_⟩, hx⟩
    exact (isIntegral_algebraMap_iff (B := AlgClosure ℚ)).mp hi

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
