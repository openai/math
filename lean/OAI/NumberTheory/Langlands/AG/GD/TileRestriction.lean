module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Tiles and stable subspaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {f : Y ⟶ X} {F : Map H G f} {S : Set X.Pt} {y : Y.Pt}

namespace Map.Cart

lemma principal_open (hc : F.Cart) (hf : OpenImm f)
    (hp : G.PrincipalPoint (ptMap f y)) : H.PrincipalPoint y := by
  intro T hcl hs hy
  by_contra h
  have : Tᶜ.Nonempty := (nonempty_compl.mpr h)
  obtain ⟨a, ha, e⟩ := hp.mem_of_isOpen (hc.image hs.compl)
    (hf.isOpenMap _ hcl.isOpen_compl) (this.image _)
  exact ha ((hf.injective e).symm ▸ hy)

lemma principal_closed (hc : F.Cart) (hf : ClosedImm f)
    (hp : Set.range (ptMap f) ⊆ G.hull {ptMap f y}) : H.PrincipalPoint y := by
  intro T hcl hs hy
  have h := hull_min (singleton_subset_iff.mpr (mem_image_of_mem (ptMap f) hy))
    (hf.universallyClosed.isClosedMap _ hcl) (hc.image hs)
  refine eq_univ_of_forall fun a => ?_
  obtain ⟨b, hb, e⟩ := h (hp (mem_range_self a))
  exact hf.pt.injective e ▸ hb

end Map.Cart

lemma pull_eq (F : Map H G f) {g : Y ⟶ X} (D : Map H G g) (e : f = g) (ea : F.arr = D.arr) :
    EPicR.pull F = EPicR.pull D := by
  subst g; cases F; cases D; cases ea; rfl

lemma weakAt_red_iff (hs : G.Stable S) (hcl : IsClosed S)
    (u : (X.red S).space.Pt) (r : EPicR G) :
    EPicR.pull (G.redMap S) r ∈ (G.red S).weakAt u ↔
      r ∈ G.weakAt (ptMap (X.red S).ι u) := by
  refine ⟨?_, fun h => weakAt_pull (G.redMap S) u h⟩
  intro h b eb
  obtain ⟨l, el⟩ := b.reduced.exists_red_lift b.f
    (b.principal.range_subset b.map hcl hs (by
      change b.pt ∈ S
      rw [eb]
      exact (range_red S).subset (mem_range_self u)))
  let F := b.map.lift l el
  let c : (G.red S).Bill := { b with f := l, map := F }
  have hc : c.pt = u := by
    apply injective_ptMap (X.red S).ι
    change ptMap _ (ptMap l _) = _
    rw [← ptMap_comp, el]
    exact eb
  have p : 0 ≤ b.charge (EPicR.pull F (EPicR.pull (G.redMap S) r)) := h c hc
  rw [← EPicR.pull_comp, pull_eq _ b.map el rfl] at p
  exact p

variable [ChartedAPI k]

lemma tileBase (hx : Charted X) (ha : Charted G.arr) : G.TileBase where
  obj := hx
  base sq hy := (ha.pullback hy hx sq).reduced

namespace TileBase

open Langlands

lemma onSet (h : G.TileBase) (hs : G.Stable S) (ho : IsOpen S) : (G.onSet S).TileBase :=
  h.pull _ hs.cart_onSet (h.obj.openImm (openImm_onSet ho))

lemma cart_red (h : G.TileBase) (hs : G.Stable S) (hl : IsLocallyClosed S) :
    (G.redMap S).Cart := by
  let i := (X.red S).ι
  have sq := pb.isPullback G.src i
  obtain ⟨t, et⟩ := (h.base sq (h.obj.red hl)).exists_red_lift
    (T := S) (pb.fst _ _ ≫ G.tgt) (by
      rintro _ ⟨u, rfl⟩
      rw [ptMap_comp, ← hs, sq.pt_comm]
      exact (range_red S).subset (mem_range_self _))
  refine restrict_cart_of_point (fun {A} a x e => ⟨t.app ⟨(a, x), e⟩, ?_⟩)
  exact congrArg (·.app (A := A) ⟨(a, x), e⟩) et.symm

lemma red (h : G.TileBase) (hs : G.Stable S) (hl : IsLocallyClosed S) : (G.red S).TileBase :=
  h.pull _ (h.cart_red hs hl) (h.obj.red hl)

lemma hull_point (h : G.TileBase) (x : X.Pt) :
    ∃ u, ptMap (X.red (G.hull {x})).ι u = x ∧
      (G.red (G.hull {x})).PrincipalPoint u := by
  obtain ⟨u, eu⟩ := (range_red _).symm.subset (G.mem_hull_singleton x)
  have c := G.isClosed_hull {x}
  refine ⟨u, eu,
    (h.cart_red (G.stable_hull _) c.isLocallyClosed).principal_closed (h.obj.red_closed c) ?_⟩
  rw [eu, range_red]

end TileBase

lemma Tile.red {r} (h : G.Tile r) (hb : G.TileBase) (hs : G.Stable S) (hc : IsClosed S) :
    (G.red S).Tile (EPicR.pull (G.redMap S) r) :=
  h.closed _ (hb.cart_red hs hc.isLocallyClosed) (hb.obj.red_closed hc)

lemma Tiled.red (h : G.Tiled) (hb : G.TileBase) (hs : G.Stable S) (hc : IsClosed S) :
    (G.red S).Tiled :=
  h.elim fun _ hr => (hr.red hb hs hc).tiled

end OAI.NumberTheory.Langlands.AG.GD
