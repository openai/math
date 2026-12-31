module

public import OAI.NumberTheory.Langlands.AG.QC.Move
public import OAI.NumberTheory.Langlands.AG.GD.TileRestriction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD

open LinearAlgebra.Langlands

open Set Function Filter _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

/-- Stratified relative ampleness condition. We test along invariant orbit hulls.
It suffices to have ordinary ampleness after restriction to quasi-affine stable
opens in a dense locus of each hull. -/
def TileAmple (G : GD X) (f : Y ⟶ X) (L : QC.Line Y) : Prop :=
  ∀ x : X.Pt, ∃ S : Set X.Pt, IsOpen S ∧ G.Stable S ∧ x ∈ S ∧
    ∀ V, IsLocallyClosed V → G.Stable V → V ⊆ S → V ⊆ G.hull {x} → x ∈ V →
    IsQuasiAffine (X.red V).space →
    Ample (L.pull (Y.red (ptMap f ⁻¹' V)).ι)

class TileAPI (k : Type) [Field k] : Prop where
  /-- Test only on canonical orbit hulls. -/
  of_hull {X : Space k} {G : GD X} (hb : G.TileBase)
      {r : EPicR G} (hr : RealCoeff.Rational r)
      (h : ∀ x : X.Pt, ∃ U, U.Nonempty ∧
        (G.red (G.hull {x})).Patch (EPicR.pull (G.redMap _) r) U) :
      G.Tile r
  /-- A tile is positive. -/
  positive {X : Space k} {G : GD X} {r : EPicR G} (h : G.Tile r) (hb : G.TileBase) :
    r ∈ G.positive
  /-- Conversely, in the presence of a tile any rational positive class is a tile. -/
  of_positive {X : Space k} {G : GD X} (h : G.Tiled) (hb : G.TileBase)
      {r : EPicR G} (hr : RealCoeff.Rational r) (hp : r ∈ G.positive) :
      G.Tile r
  /-- Transfer of tiles along stratified ample maps. -/
  transfer {X Y : Space k} {G : GD X} {H : GD Y} {r : EPicR G}
      (h : G.Tile r) (hb : G.TileBase) {f : Y ⟶ X} (F : Map H G f) (hc : F.Cart)
      (hy : Charted Y) (L : ELine H) (ha : TileAmple G f L.val) :
      ∀ᶠ n : ℕ in atTop, H.Tile (EPicR.cls L + n • EPicR.pull F r)
  tileAmple_of_relAmple {X Y : Space k} {f : Y ⟶ X} {L : QC.Line Y}
      (ha : RelAmple f L) (hx : Charted X) (hy : Charted Y) (G : GD X) :
      G.TileAmple f L
  /-- There is a rich patch inside any nonempty stable open containing a principal
  point. -/
  inside {X : Space k} {G : GD X} {r : EPicR G} (h : G.Tile r) (hb : G.TileBase)
      {x} (hp : G.PrincipalPoint x) {S} (hs : G.Stable S) (ho : IsOpen S) (hx : x ∈ S) :
      ∃ W, x ∈ W ∧ G.Patch r W ∧ W ⊆ S
  /-- Simultaneous cut meeting every stable subopen of S. -/
  cover {X : Space k} {G : GD X} {r : EPicR G} (h : G.Tile r) (hb : G.TileBase)
      {S} (hs : G.Stable S) (ho : IsOpen S) :
      ∃ W, r.Shade W ∧ W ⊆ S ∧ S ⊆ G.hull W
  /-- Descent variant for use with norms. -/
  weakAt_of_fiberwise {X Y : Space k} {G : GD X} {H : GD Y}
      (h : G.Tiled) (hb : G.TileBase) {f : Y ⟶ X} (F : Map H G f) (hc : F.Cart)
      (hy : Reduced Y) (hu : UniversallyClosed f) (ho : Surjective (ptMap f))
      {y} (hp : G.PrincipalPoint (ptMap f y)) (L : ELine G)
      {s : (L.pull F).sheaf.val.Sec} (hs : (L.pull F).sheaf.Inv s) (hn : y ∈ s.nonvanishing)
      {U} (hst : G.Stable U) (hop : IsOpen U) (hx : ptMap f y ∈ U)
      (he : ∀ (K : Type) [Field K] [Algebra k K] (a b : Y (CommAlgCat.of k K))
        (e : f.app a = f.app b), point (f.app a) ⊥ ∈ U →
        L.sheaf.val.move e (s.eval a) = s.eval b) :
      EPicR.cls L ∈ G.weakAt (ptMap f y)

alias Tile.of_hull := TileAPI.of_hull
alias Tile.positive := TileAPI.positive
alias Tiled.tile := TileAPI.of_positive
alias Tile.transfer := TileAPI.transfer
alias Tile.inside := TileAPI.inside
alias Tile.cover := TileAPI.cover
alias Tiled.weakAt_of_fiberwise := TileAPI.weakAt_of_fiberwise
alias TileAmple.of_relAmple := TileAPI.tileAmple_of_relAmple

variable [TileAPI k] {r : EPicR G} {f : Y ⟶ X}

lemma Tiled.tile_iff (h : G.Tiled) (hb : G.TileBase) :
    G.Tile r ↔ RealCoeff.Rational r ∧ r ∈ G.positive :=
  ⟨fun hr => ⟨hr.rational, hr.positive hb⟩, fun hr => h.tile hb hr.1 hr.2⟩

lemma Tiled.transfer (h : G.Tiled) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Charted Y) (L : ELine H) (ha : TileAmple G f L.val) : H.Tiled := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨_, ht⟩ := (hr.transfer hb F hc hy L ha).exists
  exact ht.tiled

lemma Tile.of_one (h : G.Tile r) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Charted Y) (ha : TileAmple G f (.one Y)) :
    H.Tile (EPicR.pull F r) := by
  obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (h.transfer hb F hc hy (.one H) ha)).exists
  rw [show EPicR.cls (.one H) = 0 from map_zero RealCoeff.of, zero_add,
      ← Nat.cast_smul_eq_nsmul ℚ] at ht
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  simpa only [inv_smul_smul₀ hnq.ne'] using ht.smul (inv_pos.mpr hnq)

lemma Tiled.positive_of_one (h : G.Tiled) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Charted Y) (ha : TileAmple G f (.one Y)) :
    MapsTo (EPicR.pull F) G.positive H.positive := by
  obtain ⟨r, hr⟩ := h
  exact positive_pull _ ⟨r, (hr.of_one hb F hc hy ha).positive (hb.pull F hc hy)⟩

lemma Tiled.positive_closed (h : G.Tiled) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Charted Y) (hf : ClosedImm f) :
    MapsTo (EPicR.pull F) G.positive H.positive := by
  obtain ⟨r, hr⟩ := h
  exact positive_pull _ ⟨r, (hr.closed F hc hf).positive (hb.pull F hc hy)⟩

lemma Tiled.positive_red [ChartedAPI k] (h : G.Tiled) (hb : G.TileBase)
    {S} (hs : G.Stable S) (hcl : IsClosed S) :
    MapsTo (EPicR.pull (G.redMap S)) G.positive (G.red S).positive :=
  h.positive_closed hb _ (hb.cart_red hs hcl.isLocallyClosed)
    (hb.obj.red hcl.isLocallyClosed) (hb.obj.red_closed hcl)

/-- Perturbation on a higher model. Equivalently, the pullback of a positive class
plus a sufficiently small positive multiple of a relatively ample class is positive. -/
lemma Tiled.perturb (h : G.Tiled) (hb : G.TileBase) (F : Map H G f) (hc : F.Cart)
    (hy : Charted Y) (L : ELine H) (ha : TileAmple G f L.val)
    {x : EPicR G} (hp : x ∈ G.positive) :
    ∀ᶠ b : ℝ in atTop, EPicR.cls L + b • EPicR.pull F x ∈ H.positive := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨n, ht⟩ := (hr.transfer hb F hc hy L ha).exists
  obtain ⟨a, _, hw⟩ := hp (-(n • r))
  filter_upwards [eventually_ge_atTop a] with b hba
  have hb' : b • x + -(n • r) ∈ G.weak :=
    PointedCone.absorb_larger (positive_weak hp) hw hba
  have hw' : EPicR.pull F (b • x + -(n • r)) ∈ H.weak := weak_pull F hb'
  have := PointedCone.add_mem_algInterior (ht.positive (hb.pull F hc hy)) hw'
  rw [map_add, map_smul, map_neg, map_nsmul, add_add_add_comm, add_neg_cancel, add_zero] at this
  exact this

end OAI.NumberTheory.Langlands.AG.GD
