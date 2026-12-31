module

public import OAI.NumberTheory.Langlands.BZ.WhScale
public import OAI.NumberTheory.Langlands.BZ.WhOperations
public import OAI.NumberTheory.Langlands.BinaryDiagramInvolution
public import OAI.NumberTheory.Langlands.TwistBasic

/-! # Genericity under twist, conjugation and dual -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BZ.Irr

open RepresentationTheory.Langlands

open MGL
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {x : Irr K}


lemma Generic.twist (h : x.Generic) (χ : LocalChar K) : (x.twist χ).Generic := by
  obtain ⟨ψ,hψ,h⟩ := h
  refine ⟨ψ,hψ,(wh_ne_bot_iff_of_iso (x.rep_twist χ)).mpr ?_⟩
  rwa [wh_detTwist]

@[simp] lemma generic_twist_iff (χ : LocalChar K) : (x.twist χ).Generic ↔ x.Generic := by
  refine ⟨fun h => ?_, fun h => h.twist χ⟩
  simpa [twist_twist] using h.twist χ⁻¹

lemma Generic.nu (h : x.Generic) (s : ℂ) : (x.nu s).Generic := h.twist _

@[simp] lemma generic_nu_iff (s : ℂ) : (x.nu s).Generic ↔ x.Generic := generic_twist_iff _

omit [LocalFld K] [IsUltrametricDist K] in
lemma Generic.conjugate (h : x.Generic) : x.conjugate.Generic := by
  obtain ⟨ψ,hψ,h⟩ := h
  refine ⟨_, inv_ne_one.mpr hψ, (wh_ne_bot_iff_of_iso x.rep_conjugate).mpr ?_⟩
  obtain ⟨L,hL⟩ := wh_ne_bot_iff_exists.mp h
  refine wh_ne_bot_iff_exists.mpr ⟨whConjugate L, fun e => hL ?_⟩
  ext v
  obtain ⟨v,rfl⟩ := x.rep.unbar.surjective v
  have : conj (L.val (x.rep.unbar v)) = 0 :=
    show (whConjugate L).val v = 0 by rw [e]; rfl
  exact (map_eq_zero _).mp this

omit [LocalFld K] [IsUltrametricDist K] in
@[simp] lemma generic_conjugate_iff : x.conjugate.Generic ↔ x.Generic :=
  ⟨fun h => by simpa using h.conjugate, Generic.conjugate⟩

variable [BasicTheory K] [GK.Theory]

lemma Generic.dual (h : x.Generic) : x.dual.Generic := by
  have H := (x.rep_dual.trans (GK.Theory.dual_isIso x.irred x.admissible)).trans
    (theta_diagram x.rep)
  obtain ⟨ψ,hψ,h⟩ := h
  obtain ⟨_,hL⟩ := wh_ne_bot_iff_exists.mp h
  exact ⟨_, inv_ne_one.mpr hψ, (wh_ne_bot_iff_of_iso H).mpr
    (wh_ne_bot_iff_exists.mpr ⟨_,whDiagram_ne hL⟩)⟩

lemma generic_dual_iff : x.dual.Generic ↔ x.Generic :=
  ⟨fun h => by simpa [dual_dual] using h.dual, Generic.dual⟩

end OAI.NumberTheory.Langlands.BZ.Irr
