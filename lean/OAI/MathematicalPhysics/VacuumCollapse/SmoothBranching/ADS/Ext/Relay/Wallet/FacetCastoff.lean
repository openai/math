module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetMarch

/-!
# Factoring warning predicates (`Coin`) through sleeve flags and movements
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Silo Room Stage

open Zinc

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
  [Grain] [Peaks] [PiecerAll] [Iron]
  [AlmanacTables] [Zoom] [Desk] [Calendar]

variable [Press] [Head] [Harmony] [Treasury] [Film]
variable {p : Province} {e : Ensemble} (hp : p.OK) (he : e.OK p)
include hp he

theorem castoff_sways {d v j x y} (hs : sways (e.coupon.day d) v j x y) :
    x = y ∨ ∃ X w, X.role.rank = j ∧ Step e.coupon X w ∧ w.swing ∧
      w.day = d ∧ w.v = v ∧ w.run 0 = x ∧ w.run w.length = y := by
  obtain ⟨crop, i, hi, rfl, l, h⟩ := hs
  obtain ⟨a, ha, heq, rfl, -, rfl⟩ := take_exists (e.coupon.day d) crop false hi
  rw [← heq, Wallet.stave, a.press_stave] at h
  have sc := Take.scope hp he ha heq
  rcases sc.swoop h with rfl | ⟨w, hw, hw', hd, hv, rfl, rfl, -⟩
  · exact Or.inl rfl
  exact Or.inr ⟨_, _, rfl, hw, hw', hd, hv, rfl, rfl⟩

theorem castoff_snag {d v j x} (hs : snag (e.coupon.day d) v j x)
    (hf : far e.coupon.y.hall x) (w : Bool) :
    ∃ X : Token, X.Valid ∧ X.rank ≤ 8 ∧
      19 ≤ value e.coupon X false w (v, x) := by
  obtain ⟨crop, i, hi, rfl, l, c, h⟩ := hs
  obtain ⟨a, ha, heq, rfl, -, rfl⟩ := take_exists (e.coupon.day d) crop false hi
  rw [← heq, Wallet.stave, a.press_stave] at h
  obtain ⟨hl, hsh, hc, hc', rfl⟩ := h
  have sc := Take.scope hp he ha heq
  obtain ⟨X, hX, hr, h⟩ := sc.snag hl hsh hc hc' hf w
  have : (a.tag l).rank ≤ 9 := by
    unfold Token.rank
    cases (a.tag l).role <;> decide
  exact ⟨X, hX, by omega, h⟩

theorem castoff_alive {d v j x} (hs : alive (e.coupon.day d) v j x) :
    ∃ X : Token, X.role.rank = j ∧ X.Valid ∧ (Iron.get e.coupon X).flag d (v, x) := by
  obtain ⟨crop, i, hi, rfl, h⟩ := hs
  obtain ⟨a, ha, heq, rfl, -, rfl⟩ := take_exists (e.coupon.day d) crop false hi
  rw [← heq, Wallet.stave, a.press_stave] at h
  have sc := Take.scope hp he ha heq
  rcases h with h | ⟨l, h⟩
  · obtain ⟨l, c, rfl, hc⟩ := sc.clean.flag_sail h
    exact ⟨_, rfl, sc.valid_tag l, sc.flag_shows (.inr hc)⟩
  · exact ⟨_, rfl, sc.valid_tag l, sc.flag_lamp h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
