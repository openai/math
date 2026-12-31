module

public import OAI.LieTheory.Langlands.SubTor.HWDefs
public import OAI.LieTheory.Langlands.TorusAPI
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Weight spaces and decomposition
-/

public section

noncomputable section

open Function Module
open scoped RealInnerProductSpace
open Complex (I)
open Classical

namespace OAI.LieTheory.Langlands.SubTor

open NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

section Functoriality

variable {X Y : FRep ℂ G}

lemma mem_weightSpace_map (f : X.Hom Y) {m : T.h} {v : X}
    (hv : v ∈ T.weightSpace X m) : f v ∈ T.weightSpace Y m := by
  intro x
  rw [← f.comm, hv x, map_smul]

lemma map_weightSpace (e : X.Equiv Y) (m : T.h) :
    (T.weightSpace X m).map (e.toLinearEquiv : X →ₗ[ℂ] Y) = T.weightSpace Y m :=
  le_antisymm
    (Submodule.map_le_iff_le_comap.mpr fun _ ↦ T.mem_weightSpace_map e.toIntertwiningMap)
    (fun v hv ↦ ⟨_, T.mem_weightSpace_map e.symm.toIntertwiningMap hv,
      e.toLinearEquiv.apply_symm_apply v⟩)

lemma finrank_weightSpace_eq (h : X.Iso Y) (m : T.h) :
    finrank ℂ (T.weightSpace X m) = finrank ℂ (T.weightSpace Y m) := by
  obtain ⟨e⟩ := h
  rw [← T.map_weightSpace e]
  exact (e.toLinearEquiv.submoduleMap _).finrank_eq

end Functoriality

variable [IsCompactLie G] [TorusTheory.For G]

section Action

variable (X : FRep ℂ G)

open scoped Real

lemma mem_X_of_mem_weightSpace {m : T.h} {v : X} (hv : v ∈ T.weightSpace X m)
    (hne : v ≠ 0) : m ∈ T.X := by
  rw [T.mem_X]
  intro y hy
  have h : Complex.exp (⟪m, (2 * π) • y⟫ * I) = 1 := by
    apply smul_left_injective ℂ hne
    dsimp only
    rw [← hv _, T.mem_Y.mp hy]
    simp
  rw [real_inner_smul_right, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h' : (⟪m, y⟫ : ℂ) = n := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero)
    rw [← hn]
    push_cast
    ring
  exact_mod_cast h'

lemma mem_X_of_weightSpace_ne_bot {m : T.h} (h : T.weightSpace X m ≠ ⊥) : m ∈ T.X := by
  obtain ⟨_, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact T.mem_X_of_mem_weightSpace X hv hne

lemma ρ_of_mem_weightSpace {m : T.h} {v : X} (hv : v ∈ T.weightSpace X m) (t : T.S) :
    X.ρ t.val v = T.char m t • v := by
  by_cases h : v = 0
  · simp [h]
  obtain ⟨x, rfl⟩ := T.exp_surjective t
  rw [hv x, T.char_exp (T.mem_X_of_mem_weightSpace X hv h)]

lemma mem_weightSpace_iff {m : T.h} (hm : m ∈ T.X) {v : X} :
    v ∈ T.weightSpace X m ↔ ∀ t : T.S, X.ρ t.val v = T.char m t • v := by
  refine ⟨T.ρ_of_mem_weightSpace X, fun h x ↦ ?_⟩
  rw [h, T.char_exp hm]

lemma mapsTo_weightSpace (m : T.h) (t : T.S) :
    Set.MapsTo (X.ρ t.val) (T.weightSpace X m) (T.weightSpace X m) := by
  intro v hv
  rw [T.ρ_of_mem_weightSpace X hv]
  exact (T.weightSpace X m).smul_mem _ hv

lemma mem_weightSpace_of_represents {m : T.h} {v : X} (hv : v ∈ T.weightSpace X m)
    {g : G} (w : T.W) (hg : T.Represents g w.val) :
    X.ρ g v ∈ T.weightSpace X (w.val m) := by
  intro x
  obtain ⟨x, rfl⟩ := w.val.surjective x
  rw [w.val.inner_map_map, ← T.onS_exp, T.coe_onS w hg, ← End.mul_apply, ← map_mul,
    inv_mul_cancel_right, map_mul, End.mul_apply, hv x, map_smul]

end Action

section Unitary

variable (X : URep G)

lemma act_of_mem_weightSpace {m : T.h} {v : X.Space}
    (hv : v ∈ T.weightSpace X.rep m) (t : T.S) :
    X.act t.val v = T.char m t • v :=
  T.ρ_of_mem_weightSpace X.rep hv t

lemma inner_weightSpace {m n : T.h} (hne : m ≠ n) {u v : X.Space}
    (hu : u ∈ T.weightSpace X.rep m) (hv : v ∈ T.weightSpace X.rep n) :
    inner ℂ u v = 0 := by
  by_cases hu' : u = 0
  · simp [hu']
  by_cases hv' : v = 0
  · simp [hv']
  have hm := T.mem_X_of_mem_weightSpace X.rep hu hu'
  have hn := T.mem_X_of_mem_weightSpace X.rep hv hv'
  by_contra h
  apply hne
  apply T.char_inj hm hn
  ext t : 1
  have H : inner ℂ (X.act (t⁻¹).val u) v = inner ℂ u (X.act t.val v) := by
    simp [X.inner_act]
  rw [T.act_of_mem_weightSpace X hu, T.act_of_mem_weightSpace X hv,
    inner_smul_left, inner_smul_right, map_inv, Complex.inv_eq_conj (T.norm_char hm t),
    starRingEnd_self_apply] at H
  exact mul_right_cancel₀ h H

lemma independent_weightSpace_urep : iSupIndep (T.weightSpace X.rep) := by
  exact OrthogonalFamily.independent fun _ _ h u v ↦ T.inner_weightSpace X h u.2 v.2

private lemma exists_eigenvector {K : Type*} [CommGroup K] [TopologicalSpace K]
    (Y : FRep ℂ K) (h : Y.IsContinuous) (hd : 0 < Y.dim) :
    ∃ (χ : K →ₜ* ℂ) (v : Y), v ≠ 0 ∧ ∀ t, Y.ρ t v = χ t • v := by
  obtain ⟨S, hS⟩ := Y.exists_simple_sub hd
  let := hS.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.sub S)
  refine ⟨⟨_, (h.sub S).continuous_det⟩, v.val, fun h0 ↦ hv (Subtype.ext h0), fun t ↦ ?_⟩
  have H : (Y.sub S).ρ t v = (Y.sub S).det t • v := by
    rw [FRep.ρ_of_dim_one hS.dim_of_comm]
    rfl
  exact congrArg (fun x : Y.sub S ↦ x.val) H

set_option backward.isDefEq.respectTransparency.types false in
lemma iSup_weightSpace_urep : (⨆ m, T.weightSpace X.rep m) = ⊤ := by
  let W : Submodule ℂ X.Space := ⨆ m, T.weightSpace X.rep m
  have hW (t : T.S) : W ≤ W.comap (X.act t.val) :=
    iSup_le fun m _ hv ↦ Submodule.mem_iSup_of_mem m (T.mapsTo_weightSpace X.rep m t hv)
  let Y := X.rep.comp T.S.subtype
  let S : Y.Subrep := ⟨Wᗮ, by
    intro t v hv u hu
    change inner ℂ u (X.act t.val v) = 0
    have hi := hW (t⁻¹) hu
    have H : inner ℂ (X.act t.val⁻¹ u) v = 0 := hv _ hi
    rwa [X.inner_act, inv_inv] at H⟩
  apply (Submodule.orthogonal_eq_bot_iff (K := W)).mp
  by_contra h
  have hc : Y.IsContinuous := X.isContinuous_rep.comp _ continuous_subtype_val
  have hd : 0 < (Y.sub S).dim :=
    (Y.sub S).dim_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr h)
  obtain ⟨χ, v, hv, he⟩ := exists_eigenvector _ (hc.sub S) hd
  obtain ⟨m, rfl⟩ := T.bijective_char.surjective χ
  let u : X.Space := v.val
  have hu : u ∈ T.weightSpace X.rep m.val :=
    (T.mem_weightSpace_iff X.rep m.property).mpr fun t ↦
      congrArg (fun x : Y.sub S ↦ x.val) (he t)
  have ho : u ∈ Wᗮ := v.property
  have huw : u ∈ W := (le_iSup (T.weightSpace X.rep) m.val) hu
  have heq : u = 0 := inner_self_eq_zero.mp (ho u huw)
  exact hv (Subtype.ext heq)

end Unitary

variable {X : FRep ℂ G}

lemma independent_weightSpace (h : X.UNITARY) : iSupIndep (T.weightSpace X) := by
  obtain ⟨Y, h⟩ := h
  obtain ⟨e⟩ := h.symm
  have he : (Submodule.orderIsoMapComap e.toLinearEquiv) ∘ T.weightSpace Y.rep =
      T.weightSpace X := funext (T.map_weightSpace e)
  rw [← he]
  exact (T.independent_weightSpace_urep Y).map_orderIso _

lemma iSup_weightSpace (h : X.UNITARY) : (⨆ m, T.weightSpace X m) = ⊤ := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  let f := Submodule.orderIsoMapComap e.toLinearEquiv
  have he (m) : f (T.weightSpace X m) = _ := T.map_weightSpace e m
  apply f.injective
  simp_rw [map_top, map_iSup, he, T.iSup_weightSpace_urep]

end OAI.LieTheory.Langlands.SubTor
