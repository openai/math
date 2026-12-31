module

public import OAI.NumberTheory.Langlands.Hasse
public import OAI.NumberTheory.Langlands.AG.Cup.Stage
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! Narrowing pixels -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.GD.Pixel
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X : Space k} {G : GD X} [ChartedAPI k] {t s : Pixel G}

lemma space_charted (s : Pixel G) (hx : Charted X) : Charted s.space :=
  hx.red s.closed.isLocallyClosed

lemma closed_inc (s : Pixel G) (hx : Charted X) : ClosedImm s.inc :=
  hx.red_closed s.closed

lemma cart_map (s : Pixel G) (hx : Charted X) (ha : G.Airy) : Cup.Cart s.map :=
  Cup.cart_red hx ha s.closed s.stable

lemma closed_narrow (hx : Charted X) (h : t ≤ s) : ClosedImm (narrow h) :=
  ClosedImm.of_comp (g := s.inc) (t.closed_inc hx) (.of_mono _)

lemma cart_down (hx : Charted X) (ha : G.Airy) (h : t ≤ s) : Cup.Cart (down h) :=
  Cup.Cart.of_trans (F' := s.map) (t.cart_map hx ha) (s.cart_map hx ha)

lemma stage_narrow (hx : Charted X) (ha : G.Airy) (h : t ≤ s) :
    Cup.Stage s.gd t.gd (narrow h) :=
  ⟨t.space_charted hx,
    .of_closedImm (t.space_charted hx) (s.space_charted hx) (closed_narrow hx h),
    _, cart_down hx ha h⟩

lemma range_narrow (hx : Charted X) (h : t ≤ s) :
    Set.range (ptMap (narrow h)) = ptMap s.inc ⁻¹' t.set := by
  rw [← t.range]
  refine (Set.preimage_image_eq _ (s.closed_inc hx).pt.injective).symm.trans ?_
  rw [← Set.range_comp]
  rw [show ptMap s.inc ∘ ptMap (narrow h) = ptMap t.inc from
      (funext (ptMap_comp (narrow h) s.inc)).symm]

end OAI.NumberTheory.Langlands.AG.GD.Pixel
