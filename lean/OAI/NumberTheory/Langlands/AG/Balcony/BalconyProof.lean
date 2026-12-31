module

public import OAI.NumberTheory.Langlands.AG.BalconyAPI.Balcony
public import OAI.NumberTheory.Langlands.AG.MiniEtaleBase
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.Sheets
import OAI.NumberTheory.Langlands.AG.GD.FreshHull
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.FlatQcCover
import OAI.NumberTheory.Langlands.AG.QcqsMap
import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Charted.RedSquare
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.GD.CartTarget

/-!
# Saturating a generically split locus

The charted étale map, after restriction to a nonempty open
in a stable hull, splits after an étale cover. Saturating this
locus gives a stable locus on which the map becomes affine.
For the latter assertion we use flat descent: use the fpqc cover
formed by arrows towards the splitting cover.
-/

namespace OAI.NumberTheory.Langlands.AG
namespace Balcony

open Langlands

open _root_.CategoryTheory Space GD Set
noncomputable section

variable {k : Type} [Field k]
variable {X Y V W : Space k} {f : Y ⟶ X} {G : GD X} {H : GD Y}

def Good (f : Y ⟶ X) (v : V ⟶ X) : Prop := Affine (pb.snd f v)

namespace Good

variable {v : V ⟶ X}

lemma over {a : W ⟶ Y} {b : W ⟶ V} (h : Good f v)
    (sq : IsPullback a b f v) : Affine b :=
  BaseStable.factor Affine (pb.isPullback ..) h sq (𝟙 _) rfl

lemma of_over {a : W ⟶ Y} {b : W ⟶ V}
    (sq : IsPullback a b f v) (h : Affine b) : Good f v :=
  BaseStable.factor Affine sq h (pb.isPullback ..) (𝟙 _) rfl

lemma move {F : Map H G f} (c : F.Cart) (u : V ⟶ G.arr)
    (h : Good f (u ≫ G.tgt)) : Good f (u ≫ G.src) :=
  let sq := pb.isPullback F.arr u
  of_over (sq.paste_horiz c.sq.flip)
    (h.over (sq.paste_horiz c.tgtCart.flip))

lemma fpqc [ChartDimAPI k] (hx : Charted X) (hy : Charted Y)
    (hv : PerfectQP V) (hw : Charted W)
    {w : W ⟶ V} (hf : Flat w) (hs : Function.Surjective (ptMap w))
    (h : Good f (w ≫ v)) : Good f v := by
  have := hv.charted.fpqcSheaf
  have := (hy.pb hv.charted hx f v).fpqcSheaf
  have := hv.qcSepScheme
  have := hw.noetherian
  have := hf.representable.scheme
  have hc : QuasiCompact w := .of_comp
    ((quasiCompact_toPt _).mpr (isQuasiCompact W))
    ((QcSepScheme.sep V).quasiSeparated)
  exact FpqcLocal.of_surj Affine (relFpqc _) (fpqcSurj_of_flat_qc hf hc hs)
    (h.over ((pb.isPullback ..).paste_horiz (pb.isPullback ..)))

end Good

def sat (G : GD X) (U : Set X.Pt) : Set X.Pt :=
  ptMap G.src '' (ptMap G.tgt ⁻¹' U)

lemma sat_eq (U : Set X.Pt) : sat G U = G.orbitSat U := by
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨ptMap G.inv a, ?_, ?_⟩
    · cases a; simpa
    · cases a; simp
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨ptMap G.inv a, ?_, ?_⟩
    · cases a; simpa
    · cases a; simp

variable [ChartDimAPI k] {s : Set X.Pt} {F : Map H G f}

lemma saturation {a : W ⟶ (X.red s).space}
    (hx : PerfectQP X) (hy : Charted Y)
    (g : G.Airy) (hf : Flat G.src) (c : F.Cart)
    (hs : G.Stable s) (hsc : IsClosed s) (ha : PQPChart a) (good : Good f (a ≫ (X.red s).ι))
    {U : Set X.Pt} (hu : ptMap (X.red s).ι ⁻¹' U = range (ptMap a))
    {v : V ⟶ X} (hv : PerfectQP V) (hv' : range (ptMap v) ⊆ s ∩ sat G U) :
    Good f v := by
  let sq := pb.isPullback G.src v
  have ch := (g.arr hx.charted).1.pullback hv.charted hx.charted sq
  let t := pb.fst G.src v ≫ G.tgt
  obtain ⟨b, hb⟩ := ch.reduced.exists_red_lift (T := s) t <| by
    rintro _ ⟨z, rfl⟩
    rw [ptMap_comp, ← hs, sq.pt_comm]
    exact (hv' (mem_range_self _)).1
  let sq' := pb.isPullback a b
  have hf' : Flat (pb.snd a b) := (ha.etale.base sq').smooth.flat
  have hz := hx.charted.red hsc.isLocallyClosed
  refine Good.fpqc hx.charted hy hv (ha.charted.pullback ch hz sq')
    (hf'.comp (hf.base sq)) ?_ ?_
  · intro x
    obtain ⟨y, hy, hy'⟩ := (hv' (mem_range_self x)).2
    obtain ⟨z, rfl, rfl⟩ := sq.exists_pt y x hy'
    have hit : ptMap b z ∈ range (ptMap a) := by
      rw [← hu, mem_preimage, ← ptMap_comp, hb, ptMap_comp]
      exact hy
    obtain ⟨w, rfl⟩ : z ∈ range (ptMap (pb.snd a b)) := by rwa [sq'.flip.range_ptMap]
    exact ⟨w, ptMap_comp ..⟩
  · rw [Category.assoc, ← sq.w, ← Category.assoc]
    apply Good.move c
    exact BaseStable.pb_factor Affine good (pb.fst a b) (by
      rw [← Category.assoc, sq'.w, Category.assoc, hb]
      rfl)

variable [AmpleAPI] [MiniEtaleAPI k]

public lemma tile (hx : PerfectQP X) (hy : Charted Y) (e : MiniEtale f)
    (g : G.Airy) (hf : Flat G.src) (c : F.Cart) : G.TileAmple f (.one Y) := by
  intro x
  let s := G.hull {x}
  have hs : IsClosed s := G.isClosed_hull _
  let i := (X.red s).ι
  have hz := hx.red hs.isLocallyClosed
  have := hz.charted.quasiSober
  obtain ⟨x', _⟩ := (range_red s).symm.subset (G.mem_hull_singleton x)
  obtain ⟨z, zm, _⟩ := pt_exists_isMin x'
  have sq := pb.isPullback f i
  obtain ⟨_, a, ha, zma, _, _, _, sq', hfin, -⟩ := Sheets.generic
    (e.base hy hx.charted hz.charted sq)
    (hy.pullback hz.charted hx.charted sq) hz zm
  have good : Good f (a ≫ i) := .of_over (sq'.paste_horiz sq) hfin.affine
  have ao := ha.etale.smooth.flat.isOpenMap ha.etale.smooth.locallyFinitePresentation
  obtain ⟨U, o, hu⟩ := (hx.charted.red_closed hs).pt.isInducing.isOpen_iff.mp ao.isOpen_range
  have so : IsOpen (sat G U) := (g.arr hx.charted).2 _ (o.preimage (continuous_ptMap G.tgt))
  have st : G.Stable (sat G U) := sat_eq U (G := G) ▸ G.stable_orbitSat _
  refine ⟨sat G U, so, st, ?_, ?_⟩
  · by_contra n
    have sub : s ⊆ (sat G U)ᶜ :=
      hull_min (singleton_subset_iff.mpr n) so.isClosed_compl st.compl
    have uz : ptMap i z ∈ U := hu.symm.subset zma
    exact sub ((range_red s).subset (mem_range_self z)) (by
      rw [sat_eq]; exact G.subset_orbitSat uz)
  · intro V hv _ hvu hvs _ hq
    have gr := saturation hx hy g hf c (G.stable_hull _) hs ha good hu
      (v := (X.red V).ι) (hx.red hv) (by rw [range_red]; exact subset_inter hvs hvu)
    obtain ⟨_, sqv⟩ := hx.charted.red_square hy f hv
    exact hq.ample_one.pull_affine (gr.over sqv)

public lemma api : BalconyAPI k where
  tile hx a hf _ _ c hy e := tile hx hy e a.toAiry hf c

end
end Balcony
end OAI.NumberTheory.Langlands.AG
