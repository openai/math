module

public import OAI.NumberTheory.Langlands.AG.GD.FloorAPI
public import OAI.NumberTheory.Langlands.AG.GD.Floor.PixelFloor
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.TinyAPI
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Affine

/-!
# Invariant finite cuts on a floor
-/

public section

namespace OAI.NumberTheory.Langlands.AG.GD.Floor

open Langlands
open Space Set _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k} {G : GD X}

lemma shadeCut {r : EPicR G} {U} (h : r.Shade U) :
    ∃ I : QIdeal X, G.KeepsIdeal I ∧ I.FG ∧ I.vanishing = Uᶜ := by
  obtain ⟨_,_,_,_,L,_,s,g,rfl⟩ := h
  let D := QIdeal.Stamp.ofSec L.val s
  refine ⟨D.ideal, keepsIdeal_of_le (QIdeal.zeros_le_iff.mp ?_), D.fg, ?_⟩
  · intro A a h
    change D.ideal.val (G.src.app a) = ⊥ at h
    change D.ideal.val (G.tgt.app a) = ⊥
    rw [QIdeal.Stamp.val_ofSec_bot] at h ⊢
    rw [← g (a:=a) ⟨rfl,rfl⟩, h,map_zero]
  · rw [← QIdeal.Stamp.good_ofSec L.val s]
    exact (compl_compl _).symm

variable [ChartDimAPI k] [TinyAPI k]

lemma liftCut (h : G.Floor) (s : G.Pixel) {I : QIdeal X}
    (g : G.KeepsIdeal I) (d : I.FG) (e : I.vanishing = s.set)
    {J : QIdeal s.space} (p : s.gd.KeepsIdeal J) (a : J.FG) :
    ∃ K : QIdeal X, G.KeepsIdeal K ∧ K.FG ∧ K.vanishing ⊆ s.set ∧ K.pull s.inc = J := by
  have c : Tiny.Center I.vanishing s.inc :=
    ⟨h.chart,(h.pixel s).chart,h.closed s,s.range.trans e.symm⟩
  obtain ⟨K,v⟩ := TinyAPI.lift d c a
  have w := (h.cart s).sq
  have c' : Tiny.Center (I.pull G.src).vanishing s.map.arr :=
    ⟨h.arr, (h.pixel s).arr, (h.closed s).base w.flip,
      by rw [w.range_ptMap,s.range,QIdeal.vanishing_pull,e]⟩
  have t : s.gd.tgt ≫ s.inc = s.map.arr ≫ G.tgt :=
    hom_ext fun _ x => (s.map.tgt x).symm
  obtain ⟨i,u⟩ := (v.eq g c' w.w.symm t p).exists
  exact ⟨_,u,v.fg i,e ▸ Set.compl_subset_compl.mp (QIdeal.good_mono (v.le i)),v.pull i⟩

variable [TileAPI k]
open TopologicalSpace


lemma trimCuts (h : G.Floor) : G.Trim := by
  intro z hz dz
  have := h.chart.noetherian
  let cuts : Set (Closeds X.Pt) := {T |
    ∃ I : QIdeal X, G.KeepsIdeal I ∧ I.FG ∧ I.vanishing = T ∧ z ⊆ T}
  have ne : cuts.Nonempty := by
    refine ⟨⊤,⊥,rfl,fun _ _ => by rw [QIdeal.val_bot]; exact Submodule.fg_bot,?_,subset_univ _⟩
    refine Set.eq_univ_iff_forall.mpr ?_
    intro p; cases p; rw [QIdeal.mem_vanishing,QIdeal.val_bot]; exact bot_le
  obtain ⟨T,⟨I,g,d,e,zT⟩,minimal⟩ := wellFounded_lt.has_min cuts ne
  refine ⟨I,g,d,e.trans (Subset.antisymm ?_ zT)⟩
  let s : G.Pixel := ⟨T,T.isClosed,e ▸ g.stable⟩
  obtain ⟨_,tile⟩ := (h.pixel s).tiled
  obtain ⟨W,q,r,l⟩ := tile.cover (h.pixel s).base (dz.preimage s.map).compl
    (hz.preimage (continuous_ptMap _)).isOpen_compl
  obtain ⟨J,p,a,b⟩ := shadeCut q
  obtain ⟨K,f,c,ks,j⟩ := h.liftCut s g d e p a
  have pre : ptMap s.inc ⁻¹' K.vanishing = Wᶜ := by rw [← QIdeal.vanishing_pull,j,b]
  have m := minimal ⟨K.vanishing,K.isClosed_vanishing⟩ ⟨K,f,c,rfl,by
    intro p hp
    obtain ⟨p,rfl⟩ := s.range.symm.subset (zT hp)
    exact pre.symm.subset (fun w => r w hp)⟩
  have km : s.set ⊆ K.vanishing := by
    by_contra! w
    exact m (lt_of_le_not_ge ks w)
  have w : W ⊆ ptMap s.inc ⁻¹' z :=
    fun y hy => (pre.subset (km (s.mem y)) hy).elim
  have k := l.trans (hull_min w
    (hz.preimage (continuous_ptMap _)) (dz.preimage s.map))
  intro y hy
  obtain ⟨x,rfl⟩ := s.range.symm.subset hy
  exact Classical.byContradiction fun c => c (k c)


end OAI.NumberTheory.Langlands.AG.GD.Floor

namespace OAI.NumberTheory.Langlands.AG.GD

lemma provedFloorAPI (k : Type) [Field k] [ChartDimAPI k] [TinyAPI k] [TileAPI k] :
    FloorAPI k where
  trim := Floor.trimCuts
  lift h s _ p a := by
    obtain ⟨_,g,d,e⟩ := h.trimCuts s.closed s.stable
    exact h.liftCut s g d e p a

end OAI.NumberTheory.Langlands.AG.GD
