module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealBadge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Tag ranges and session entropy

Counting the compact transactions per active node and the tag
copies per session. Tag entropy is well below the session entropy,
as needed in velocity-sensitive arguments which sum over tags but
must not pay for cell count.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Place J
open scoped ZoomCalc.Tablet

variable [Request] [Design]

theorem card_tag_le : Fintype.card Tag + 5 ≤ Rung.order := by
  rw [Dim.card_tag]
  change _ ≤ dims.order
  have := dims.big
  have := dims.base_bound
  omega

theorem card_dot_le : Fintype.card Dot ≤ Rung.order := by
  let f : Tag ⊕ Fin 5 → Dot
    | .inl t => .foil t
    | .inr 0 => .head
    | .inr 1 => .cash
    | .inr 2 => .knot
    | .inr 3 => .tick
    | .inr _ => .echo
  have h : Function.Surjective f := by
    rintro (_|_|_|_|_|t)
    · exact ⟨.inr 0, rfl⟩
    · exact ⟨.inr 1, rfl⟩
    · exact ⟨.inr 2, rfl⟩
    · exact ⟨.inr 3, rfl⟩
    · exact ⟨.inr 4, rfl⟩
    · exact ⟨.inl t, rfl⟩
  apply (Fintype.card_le_of_surjective f h).trans
  simpa only [Fintype.card_sum, Fintype.card_fin] using card_tag_le

variable [Forecast]

theorem card_index_le (m : Menu) :
    Fintype.card (Index m) ≤ (Rung.steps m + 1) * Rung.order := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ card_dot_le

variable [Zoom] {b : Book} {a : Atlas b}

omit [Request] [Design] [Forecast] in
private theorem price_set {p : ℝ} (hp : p ≤ 0) :
    Price p (tabCard (Zed.floor (mon p)).set) := by
  have hpos : 0 ≤ (Zed.floor (mon p)).val :=
    IntK.zero.le_floor_iff.mpr (mon_pos _).le
  have h : Price p (Zed.floor (mon p)).val :=
    (Price.mon p).of_le hpos (K.floor_le _)
  rw [Zed.card_set, max_eq_left (by positivity)]
  exact (h.add h).add (Price.one.mono hp)

theorem price_vault (hf : 0 < b.f) :
    Price (-8*b.i 2) (tabCard b.vault.set) :=
  price_set (by eprice [hf])

theorem price_cup (hf : 0 < b.f) :
    Price (-b.i 2) (tabCard b.cup.set) :=
  price_set (by eprice [hf])

theorem price_tags (hf : 0 < b.f) :
    Price (-b.i 3) (tabCard (Tags b)) := by
  rw [tabCard_pi, Finset.prod_const, Finset.card_univ]
  apply ((price_cup hf).pow _).mono
  eprice [hf, card_tag_le]

theorem price_parents (hf : 0 < b.f) :
    Price (-b.i 5) (tabCard (Chit b.page b.vault.set)) := by
  rw [tabCard_pi, Finset.prod_const, Finset.card_univ]
  apply ((price_vault hf).pow _).mono
  eprice [hf, card_index_le b.page, Rung.steps_bound b.page]

theorem price_session (hf : 0 < b.f) (h : a.SheetOK) :
    Price (-4*b.d) (tabCard (Session a)) := by
  rw [tabCard_prod, tabCard_prod]
  apply (h.size.mul ((price_vault hf).mul (price_parents hf))).mono
  linarith only [show 8*b.i 2 ≤ b.d/2 by eprice [hf],
                 show b.i 5 ≤ b.d/2 by eprice [hf]]

theorem mem_vault {z : Zed} (hz : High (-8*b.i 2) z.val) :
    z ∈ b.vault.set := by
  rw [Zed.mem_set, Book.vault, Zed.le_floor]
  rw [Zed.val_abs]
  exact hz.abs_lt_mon.le

theorem price_foil (z : b.cup.set) : Price (-b.i 2) z.val.val :=
  .of_mon (by rw [← Zed.val_abs]; exact Zed.le_floor.mp z.property)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E
