module

public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.GD.Floor
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.GD.TileRestriction
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Closed supports and geometry -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD
open _root_.CategoryTheory Space Set

variable {k : Type} [Field k] {X : Space k} {G : GD X}

namespace Floor
variable (h : G.Floor)

lemma arr : G.Floor → Charted G.arr := fun h => (h.airy.arr h.chart).1
lemma opens : G.Floor → IsOpenMap (ptMap G.src) := fun h => (h.airy.arr h.chart).2

def strip (s t : Pixel G) (h : G.Floor) : Pixel G :=
  ⟨closure (s.set \ t.set),isClosed_closure, by exact (s.stable.diff t.stable).closure h.opens⟩

lemma strip_le (s t) : h.strip s t ≤ s :=
  closure_minimal sdiff_subset s.closed

lemma strip_cover (s t) : h.strip s t ⊔ s ⊓ t = s := by
  refine le_antisymm (sup_le (h.strip_le ..) inf_le_left) ?_
  intro x hx
  by_cases e : x ∈ t.set
  · exact .inr ⟨hx,e⟩
  · exact .inl (subset_closure ⟨hx,e⟩)

variable [ChartedAPI k]
include h

lemma base : G.TileBase := tileBase h.chart h.arr

lemma cart (s : Pixel G) : s.map.Cart := h.base.cart_red s.stable s.closed.isLocallyClosed

lemma closed (s : Pixel G) : ClosedImm s.inc := h.chart.red_closed s.closed

lemma pixel (s : Pixel G) : s.gd.Floor where
  chart := h.chart.red s.closed.isLocallyClosed
  airy := ⟨fun sq => h.airy.base (sq.paste_horiz (h.cart s).sq)⟩
  tiled := h.tiled.closed s.map (h.cart s) (h.closed s)
  flat := h.flat.base (h.cart s).sq

lemma strip_dense (s t) : Dense (ptMap (h.strip s t).inc ⁻¹' t.setᶜ) := by
  let f := ptMap (h.strip s t).inc
  have e := (h.closed (h.strip s t)).pt
  intro p
  rw [e.isInducing.closure_eq_preimage_closure_image]
  change f p ∈ closure (f '' _)
  have r : Set.range f = closure (s.set \ t.set) := (h.strip s t).range
  refine closure_mono (s:=s.set \ t.set) ?_ (r ▸ mem_range_self p)
  intro x hx
  obtain ⟨q,rfl⟩ := r.symm.subset (subset_closure hx)
  exact ⟨q,hx.2,rfl⟩

end Floor
end OAI.NumberTheory.Langlands.AG.GD
