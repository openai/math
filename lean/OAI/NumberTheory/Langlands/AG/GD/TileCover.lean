module

public import OAI.NumberTheory.Langlands.AG.GD.TileTransfer
public import OAI.NumberTheory.Langlands.AG.SectionTools
public import OAI.NumberTheory.Langlands.AG.Charted.PerfectPresentation
public import OAI.NumberTheory.Langlands.AG.Binary
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Simultaneous tile cuts by perfect proper descent
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set Function Filter _root_.CategoryTheory Space QC TopologicalSpace

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}

variable {Z : Space k}


namespace GD

variable {r : EPicR G} {U V : Set X.Pt}

lemma shade_extend [ChartedAPI k] [ProperDescent k]
    (hb : G.TileBase) (hr : RealCoeff.Rational r) (hU : IsClosed U) (hs : G.Stable U)
    (hV : IsClosed V) (h : ∀ x, x ∈ U ∨ x ∈ V)
    {W} (hw : (EPicR.pull (G.redMap U) r).Shade W)
    (hv : MapsTo (ptMap (X.red U).ι) W Vᶜ) :
    r.Shade (ptMap (X.red U).ι '' W) := by
  obtain ⟨a, ha, l, e⟩ := hr
  rw [← EPicR.Shade.nsmul_iff ha, ← map_nsmul, e, EPicR.pull_of, EPicR.shade_of] at hw
  rw [← EPicR.Shade.nsmul_iff ha, e, EPicR.shade_of]
  obtain ⟨n, hn, cut⟩ := hw
  rw [← map_nsmul] at cut
  refine ⟨n, hn, ?_⟩
  generalize n • l = l' at cut ⊢
  induction l' using EPic.inductionOn with | cls L =>
    rw [EPic.pull_cls, EPic.cut_cls] at cut
    obtain ⟨s, hc, rfl⟩ := cut
    obtain ⟨t, rfl, ht⟩ := Binary.glue_zero hb.obj.perfectPresentation
      (hb.obj.red_closed hU).universallyClosed (reduced_red _)
      (hb.obj.red_closed hV).universallyClosed (reduced_red _)
      (by rwa [range_red, range_red]) L.isLine.isBundle s (by rwa [range_red])
    exact L.cut_supported (hb.cart_red hs hU.isLocallyClosed) hb.arr hc rfl ht

lemma cut_union {l : EPic G} (hu : l.Cut U) (hv : l.Cut V) (hd : Disjoint U V) :
    l.Cut (U ∪ V) := by
  obtain ⟨L, rfl, s, hs, rfl⟩ := hu
  obtain ⟨t, ht, rfl⟩ := EPic.cut_cls.mp hv
  refine EPic.cut_cls.mpr ⟨s+t, ?_, (s.nonvanishing_add_subset t).antisymm ?_⟩
  · intro _ _ _ _ e
    rw [Sec.eval_add, Sec.eval_add, map_add, hs e, ht e]
  rintro x (hx|hx)
  · exact (Sec.mem_nonvanishing_add_of_not (disjoint_left.mp hd hx)).mpr hx
  rw [add_comm]
  exact (Sec.mem_nonvanishing_add_of_not (disjoint_left.mp hd.symm hx)).mpr hx

lemma shade_union (hu : r.Shade U) (hv : r.Shade V) (hd : Disjoint U V) :
    r.Shade (U ∪ V) := by
  obtain ⟨n, hn, l, e, h⟩ := hu
  rw [← EPicR.Shade.nsmul_iff hn, e, EPicR.shade_of] at hv ⊢
  obtain ⟨m, hm, h'⟩ := hv
  exact ⟨m, hm, cut_union (h.smul hm) h' hd⟩

variable [ChartDimAPI k]

/-- A nonempty stable open contains an orbit-hull generator that is separated
from the other maximal hulls. -/
lemma separate_hull (hx : Charted X) (hs : G.Stable U) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ x ∈ U, ∃ V, IsClosed V ∧ G.Stable V ∧ x ∉ V ∧
      ∀ y, y ∈ G.hull {x} ∨ y ∈ V := by
  have := hx.t0
  have := hx.noetherian
  have := hx.quasiSober
  have fin : (genericPoints X.Pt).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have dense : Dense (genericPoints X.Pt) := dense_iff_closure_eq.mpr genericPoints.closure
  obtain ⟨x, ⟨hxu, _⟩, max⟩ := Set.Finite.exists_maximalFor (fun x => G.hull {x})
    (U ∩ genericPoints X.Pt) (fin.subset inter_subset_right)
    (dense_iff_inter_open.mp dense _ ho hn)
  let D := genericPoints X.Pt \ G.hull {x}
  let V := ⋃ y ∈ D, G.hull {y}
  have cl : IsClosed V := fin.sdiff.isClosed_biUnion fun _ _ => G.isClosed_hull _
  refine ⟨x, hxu, V, cl, .iUnion (fun _ => .iUnion (fun _ => G.stable_hull _)), ?_, ?_⟩
  · intro hx
    obtain ⟨y, ⟨hyg, hy⟩, hxy⟩ := mem_iUnion₂.mp hx
    have hyu : y ∈ U := by
      by_contra h
      exact hull_min (singleton_subset_iff.mpr h) ho.isClosed_compl hs.compl hxy hxu
    exact hy (max ⟨hyu, hyg⟩ (hull_min (singleton_subset_iff.mpr hxy)
      (G.isClosed_hull _) (G.stable_hull _)) (G.mem_hull_singleton y))
  · intro y
    refine closure_minimal ?_ ((G.isClosed_hull {x}).union cl) (dense y)
    intro z hz
    exact or_iff_not_imp_left.mpr fun h => mem_iUnion₂.mpr ⟨z, ⟨hz, h⟩, G.mem_hull_singleton z⟩

variable [Clear k] [ProperDescent k] [AmpleAPI]

lemma tile_nonempty (h : G.Tile r) (hb : G.TileBase)
    (hs : G.Stable U) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ W, W.Nonempty ∧ r.Shade W ∧ W ⊆ U := by
  obtain ⟨x, hx, V, clv, stv, hxv, hc⟩ := separate_hull hb.obj hs ho hn
  obtain ⟨u, eu, hp⟩ := hb.hull_point x
  have cl := G.isClosed_hull {x}
  have st := G.stable_hull {x}
  obtain ⟨W, hw, p, hsub⟩ := tile_inside (h.red hb st cl) (hb.red st cl.isLocallyClosed) hp
    ((hs.inter stv.compl).preimage (G.redMap _))
    ((ho.inter clv.isOpen_compl).preimage (continuous_ptMap _))
    (by rw [mem_preimage, eu]; exact ⟨hx, hxv⟩)
  exact ⟨ptMap (X.red _).ι '' W, ⟨x, u, hw, eu⟩, shade_extend hb h.rational cl st clv hc p.shade (fun _ h => (hsub h).2),
    image_subset_iff.mpr (fun _ h => (hsub h).1)⟩

lemma tile_cover (h : G.Tile r) (hb : G.TileBase) (hs : G.Stable U) (ho : IsOpen U) :
    ∃ W, r.Shade W ∧ W ⊆ U ∧ U ⊆ G.hull W := by
  have := hb.obj.noetherian
  obtain ⟨W, ⟨hw, hwu⟩, max⟩ := wellFounded_gt.has_min
    {W : Opens X.Pt | r.Shade W ∧ ↑W ⊆ U}
    ⟨⊥, .empty h.rational, empty_subset U⟩
  refine ⟨W, hw, hwu, ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨V, ⟨y, hy⟩, hv, hsub⟩ := tile_nonempty h hb (hs.diff (G.stable_hull W))
    (ho.sdiff (G.isClosed_hull _)) ⟨x, hx, hn⟩
  have d : Disjoint (W : Set X.Pt) V :=
    disjoint_left.mpr fun _ hz hz' => (hsub hz').2 (G.subset_hull hz)
  have sh := shade_union hw hv d
  exact max ⟨_, sh.isOpen⟩ ⟨sh, union_subset hwu (hsub.trans sdiff_subset)⟩
    ⟨subset_union_left, fun e => disjoint_left.mp d (e (Or.inr hy)) hy⟩

end GD
end OAI.NumberTheory.Langlands.AG
