module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context}

structure Chamber (W : WX C) (ps : List (Cut W.T)) (x : W.I) (a b : ℝ) (τ : ℕ) : Prop
    extends W.Holster ps where
  le : a ≤ b
  restricts : W.station.Restr [τ • W.bandCut bounded.light x le] ps

namespace Chamber

variable {W : WX C} {ps : List (Cut W.T)} {x : W.I} {a b : ℝ} {τ : ℕ}

lemma ward (h : W.Chamber ps x a b τ) :
    W.Ward ps x b :=
  h.toHolster.ward h.restricts le_rfl

lemma mono (h : W.Chamber ps x a b τ) {a' b' : ℝ} {τ' : ℕ}
    (ha : a' ≤ a) (hb : b ≤ b') (ht : τ ≤ τ') :
    W.Chamber ps x a' b' τ' := by
  refine ⟨h.toHolster,ha.trans (h.le.trans hb),?_⟩
  refine Station.Restr.trans (W.station.restr_of_le ?_) h.restricts
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨_,List.mem_singleton_self _,
    (nsmul_le_nsmul_right (bandCut_mono ha hb) τ).trans (nsmul_le_nsmul_left (by exact (W.bandCut _ _ _).prop) ht)⟩

end Chamber

lemma Ward.chamber {W : WX C} {ps x c} (h : W.Ward ps x c) :
    ∃ a τ, W.Chamber ps x a c τ := by
  obtain ⟨a,e,n,r⟩ := h.band'
  exact ⟨a,n,h.toHolster,e,r⟩

lemma Ward.common {W V : WX C} {ps x c qs y}
    (h : W.Ward ps x c) (k : V.Ward qs y c) :
    ∃ a τ, W.Chamber ps x a c τ ∧ V.Chamber qs y a c τ := by
  obtain ⟨a,n,h⟩ := h.chamber
  obtain ⟨b,m,k⟩ := k.chamber
  exact ⟨min a b,max n m,
    h.mono (min_le_left ..) le_rfl (le_max_left ..),
    k.mono (min_le_right ..) le_rfl (le_max_right ..)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
