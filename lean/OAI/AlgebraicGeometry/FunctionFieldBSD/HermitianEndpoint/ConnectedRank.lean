module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB

/-! VB over a connected scheme has a rank. -/

public section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {M : X.Mod}

lemma VB.locallyConstant_finrank (h : M.VB) :
    IsLocallyConstant (fun x : X => Module.finrank (X.Os x) (M x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨ι, _, hx⟩ := h x
  let := Fintype.ofFinite ι
  have t (y : X) (hy : M.FreeAt y ι) :
      Module.finrank (X.Os y) (M y) = Fintype.card ι :=
    Module.finrank_eq_card_basis hy.exists_basis.some
  exact hx.eventually.mono fun y hy => (t y hy).trans (t x hx).symm

lemma VB.exists_rank [ConnectedSpace X] (h : M.VB) : ∃ n, M.VBOfRank n := by
  have (x : (TopSite X).pt) : Nontrivial (X.𝒪 x) :=
    inferInstanceAs (Nontrivial (X.Os x))
  exact ⟨_, vbOfRank_iff_vb_finrank.mpr
    ⟨h, fun x => h.locallyConstant_finrank.apply_eq_of_preconnectedSpace x
      (Classical.ofNonempty : X)⟩⟩

end OAI.NumberTheory.Transcendence.ModSh
