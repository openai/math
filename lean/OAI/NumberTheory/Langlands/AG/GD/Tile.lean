module

import OAI.NumberTheory.Langlands.AG.Affine

public import OAI.NumberTheory.Langlands.AG.WeakCut
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.QuasiAffine
public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-!
# Tiles for equivariant cuts

The general lemma is that tile classes transfer under a relative
ampleness condition and give invariant cuts in positive classes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {f : Y ⟶ X} {r : EPicR G}

/-- Enough invariant sections for cartesian tests having principal point,
for ample equivariant lines. One can also impose extra vanishing. -/
def Rich (G : GD X) : Prop :=
  ∀ {Y : Space k} {H : GD Y} {f : Y ⟶ X} (F : Map H G f),
    F.Cart → Charted Y → ∀ y, H.PrincipalPoint y →
    ∀ (L : ELine H), Ample L.val →
    ∀ U, IsOpen U → H.Stable U → y ∈ U →
      ∃ W, y ∈ W ∧ (EPicR.cls L).Shade W ∧ W ⊆ U

lemma Rich.pull (h : G.Rich) (F : Map H G f) (hc : F.Cart) : H.Rich :=
  fun D hd => h (D.trans F) (hd.trans hc)

lemma Rich.onSet (h : G.Rich) {U : Set X.Pt} (hs : G.Stable U) : (G.onSet U).Rich :=
  h.pull _ hs.cart_onSet

/-- A quasi-affine rich locus cut by an invariant section, rationally. -/
structure Patch (G : GD X) (r : EPicR G) (U : Set X.Pt) : Prop where
  shade : r.Shade U
  quasi : IsQuasiAffine (X.onSet U).space
  rich : (G.onSet U).Rich

lemma Patch.isOpen {U : Set X.Pt} (h : G.Patch r U) : IsOpen U := h.shade.isOpen

lemma Patch.stable {U : Set X.Pt} (h : G.Patch r U) : G.Stable U := h.shade.stable

lemma Patch.smul {U : Set X.Pt} (h : G.Patch r U) {q : ℚ} (hq : 0 < q) :
    G.Patch (q • r) U :=
  ⟨h.shade.smul hq, h.quasi, h.rich⟩

/-- A rational class supporting quasi-affine rich loci on each irreducible
stable closed subset (we test equivariant irreducibility via principal points). -/
structure Tile (G : GD X) (r : EPicR G) : Prop where
  rational : RealCoeff.Rational r
  test {Y : Space k} {H : GD Y} {f : Y ⟶ X} (F : Map H G f) :
    F.Cart → Charted Y → ClosedImm f → ∀ y, H.PrincipalPoint y →
      ∃ U, y ∈ U ∧ H.Patch (EPicR.pull F r) U

def Tiled (G : GD X) : Prop := ∃ r, G.Tile r

lemma Tile.tiled (h : G.Tile r) : G.Tiled := ⟨_, h⟩

lemma Tile.smul (h : G.Tile r) {q : ℚ} (hq : 0 < q) : G.Tile (q • r) := by
  refine ⟨h.rational.smul q, ?_⟩
  intro Y H f F hc hy hcl y hp
  obtain ⟨U, hy, hU⟩ := h.test F hc hy hcl y hp
  refine ⟨U, hy, ?_⟩
  rw [map_rat_smul]
  exact hU.smul hq

lemma Tile.patch (h : G.Tile r) (hx : Charted X) {x} (hp : G.PrincipalPoint x) :
    ∃ U, x ∈ U ∧ G.Patch r U := by
  simpa only [EPicR.pull_id] using h.test (refl G) (cart_refl _) hx (.of_isIso _) x hp

lemma Tile.closed (h : G.Tile r) (F : Map H G f) (hc : F.Cart) (hcl : ClosedImm f) :
    H.Tile (EPicR.pull F r) where
  rational := h.rational.map _
  test D hd hy hz y hp := by
    rw [← EPicR.pull_comp]
    exact h.test _ (hd.trans hc) hy (hz.comp hcl) y hp

lemma Tiled.closed (h : G.Tiled) (F : Map H G f) (hc : F.Cart) (hcl : ClosedImm f) :
    H.Tiled := h.elim fun _ hr => (hr.closed F hc hcl).tiled

abbrev red (G : GD X) (S : Set X.Pt) : GD (X.red S).space :=
  G.restrict (X.red S).ι

abbrev redMap (G : GD X) (S : Set X.Pt) : Map (G.red S) G (X.red S).ι :=
  G.restrictMap (X.red S).ι

/-- Basic geometry hypothesis for tile theorems.

This holds if objects and arrows are both charted. -/
structure TileBase (G : GD X) : Prop where
  obj : Charted X
  base {Y Z : Space k} {f : Y ⟶ X} {a : Z ⟶ G.arr} {b : Z ⟶ Y} :
    IsPullback a b G.src f → Charted Y → Reduced Z

lemma TileBase.pull (h : G.TileBase) (F : Map H G f) (hc : F.Cart) (hy : Charted Y) :
    H.TileBase where
  obj := hy
  base sq hz := h.base (sq.paste_horiz hc.sq) hz

lemma TileBase.arr (h : G.TileBase) : Reduced G.arr := h.base (cart_refl G).sq h.obj

end OAI.NumberTheory.Langlands.AG.GD
