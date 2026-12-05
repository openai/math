module

public import OAI.DifferentialTopology.Handles.ExtendStage

/-! Meridian supports and disk fillings at a torus attachment. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def centeredTorusChart (c : twoTorus → complexTwoSpace) (z : coordinatePlane) :
    complexTwoSpace := c (shiftedCircleParam z.1, shiftedCircleParam z.2)
def torusCenter (c : twoTorus → complexTwoSpace) : complexTwoSpace := centeredTorusChart c 0
def torusImage (c : twoTorus → complexTwoSpace) : Set complexTwoSpace :=
    centeredTorusChart c '' centeredSquare
def torusLoops (c : twoTorus → complexTwoSpace) : Finset circleMap := by
 classical
 exact Finset.univ.image (fun i : TorusFactor => c ∘ i.coordinateCircle)

lemma torusLoops_mem {c : twoTorus → complexTwoSpace} {f : circleMap} : f ∈ torusLoops c ↔ ∃ i :
    TorusFactor, c ∘ i.coordinateCircle = f := by
 simp [torusLoops]

/-- Boundary transport data on a punctured square for one torus. -/
structure PuncturedSquareData (V W : Set complexTwoSpace) (c : twoTorus → complexTwoSpace) :
    Prop where
 subset : torusImage c ⊆ V
 smoothAt :∀ x ∈ centeredSquare, SmoothAt (centeredTorusChart c) x
 transverseSquare : TransverseSquare W (torusCenter c) (centeredTorusChart c)
 regularPoint : RegularSheetPoint W (torusCenter c)

lemma PuncturedSquareData.compact_torusImage {V W : Set complexTwoSpace}
    {c : twoTorus → complexTwoSpace}
    (r : PuncturedSquareData V W c) : IsCompact (torusImage c) :=
 compact_square.image_of_continuousOn r.transverseSquare.continuousOn
lemma PuncturedSquareData.parametrized_torusImage {V W : Set complexTwoSpace}
    {c : twoTorus → complexTwoSpace}
    (r : PuncturedSquareData V W c) : CountablyParametrized 2 (torusImage c) := countablyParametrized_source _ r.smoothAt (by
   intro x m; cases x; simp [localDim_eq_finrank])

variable {V W O R U : Set complexTwoSpace} {c : twoTorus → complexTwoSpace}
namespace PuncturedSquareData
variable (r : PuncturedSquareData V W c)
include r
lemma mapsTo_punctured_torus : MapsTo (centeredTorusChart c) (punctureOrigin centeredSquare)
    ((V\W) ∩ torusImage c) :=
 fun _ m => let u := mem_image_of_mem _ m.1; ⟨⟨r.subset u, r.transverseSquare.avoids m⟩, u⟩

lemma contour_mem_complement : ContinuousInto
    (centeredTorusChart c ∘ rectangleLoop halfInterval halfInterval) ((V\W) ∩ torusImage c) :=
   ⟨r.transverseSquare.continuousOn.comp_continuous (rectangleLoop_rectangle ..).continuous (rectangleLoop_rectangle ..).mapsInto,
   fun t => r.mapsTo_punctured_torus (square_crossing.admissibleBoundary.compactOpenNhds.mapsInto t)⟩

lemma boundary_relation_torusLoops :∃ t, circlePath t = centeredTorusChart c ∘ rectangleLoop halfInterval halfInterval ∧
    ContinuousInto t ((V\W) ∩ torusImage c) ∧ BoundaryTransportRelation ((V\W) ∩ torusImage c) t (torusLoops c) := by
 obtain ⟨z, h, n⟩ := exists_circle_factorization r.contour_mem_complement.continuous (by simp)
 have u : circlePath (z ∘ sphereIsometry circleIsometry) = _ := n.symm
 refine ⟨_, u, ⟨h.comp (continuous_iff_continuousAt.mpr fun x => (smoothAt_sphereIsometry circleIsometry _).continuousAt),?_⟩,
    fun H G a =>?_⟩
 · intro v; obtain ⟨s, rfl⟩ := parametrizeCircle_surj v
   exact show circlePath (z ∘ sphereIsometry circleIsometry) s ∈ _ from u.symm ▸ r.contour_mem_complement.mapsInto s
 rw[u]
 have k := rectangleLoop_val (G.pullback (r.transverseSquare.continuousOn.mono sdiff_subset) r.mapsTo_punctured_torus) square_crossing.admissibleBoundary
 refine k.trans (TransverseSquare.period_one (c := c) (fun _ => rfl) ?_)
 exact a _ (torusLoops_mem.mpr ⟨.first, rfl⟩) _ (torusLoops_mem.mpr ⟨.second, rfl⟩) rfl

omit r in lemma coordinateCircle_mem_torusImage (i : TorusFactor) (v) : c (i.coordinateCircle v) ∈ torusImage c := by
 obtain ⟨t, rfl⟩ := parametrizeCircle_surj v
 cases i
 · exact ⟨horizontalPath halfInterval halfInterval.lowerEndpoint t,
     ⟨halfInterval.closed_parametrize _, left_mem_Icc.mpr halfInterval.lt.le⟩, by simp [centeredTorusChart, horizontalPath]⟩
 exact ⟨verticalPath halfInterval halfInterval.lowerEndpoint t, ⟨left_mem_Icc.mpr halfInterval.lt.le, halfInterval.closed_parametrize _⟩,
      by simp [centeredTorusChart, verticalPath]⟩

lemma meridianSupport_of_transport {t : circleMap}
  (o : IsOpen V) (w : IsOpen (V\W)) (v : InessentialIn V V)
  (e : circlePath t = centeredTorusChart c ∘ rectangleLoop halfInterval halfInterval)
  {K : Set complexTwoSpace}
  (m : torusImage c ⊆ K) (k : IsCompact K) (n : K ⊆ torusImage c ∪ (V\W))
  (h : TrivialBoundaryTransport (K ∩ (V\W)) t) :
    MeridianSupport V W (torusCenter c) K := by
 have u : MapsTo (centeredTorusChart c) centeredSquare K := (mapsTo_image ..).mono_right m
 refine r.transverseSquare.meridianSupport r.regularPoint o w u k
    ⟨_, o, n.trans (union_subset r.subset sdiff_subset), Subset.rfl, v⟩
    (fun _ x => Or.resolve_right (n x.1) (fun y => y.2 x.2)) <|
      r.transverseSquare.finiteDisjointSupports_trivialTransport u (by
        rw[←e]; exact (h.mono (by grind : K ∩ (V \ W) ⊆ K \ W)).trivialTransport)
end PuncturedSquareData

variable {J : Type}
/-- Filling conditions on a family of tori. -/
structure TorusFillings (V W : Set complexTwoSpace) (D : J → twoTorus → complexTwoSpace) : Prop where
 ambientOpen : IsOpen V
 exteriorOpen : IsOpen (V\W)
 inessential : InessentialIn V V
 squareData :∀ j, PuncturedSquareData V W (D j)
 disjoint : Pairwise (Disjoint on fun j => torusImage (D j))
 trivialGenerators :∀ j (i : TorusFactor), TrivialBoundaryTransport (availableOpenSet (V\W) (fun k => torusImage (D k)) j) (D j ∘ i.coordinateCircle)

namespace TorusFillings
variable {D : J → twoTorus → complexTwoSpace} {I : Type} {d : I → ambientSelfMap}
variable [Finite J][Finite I]

lemma exists_meridianSupports_avoiding_disks
   (x : TorusFillings V W D)
   (b : GenericDiskFamily d univ (V\W))
   (e : BoundaryOutside d univ (V\W))
   (w :∀ j, Disjoint (torusImage (D j)) (diskImages d univ)) :
   ∃ g K, GenericDiskFamily g univ (V\W) ∧ RelativeDiskPerturbation d g univ (V\W) ∧
      Pairwise (Disjoint on K) ∧
        (∀ j, MeridianSupport V W (torusCenter (D j)) (K j) ∧ Disjoint (K j) (diskImages g univ)) := by
 choose t s i m using fun j => (x.squareData j).boundary_relation_torusLoops
 have a : RelativeFillingData (V\W) (fun j => torusImage (D j)) t (fun j => torusLoops (D j)) :=
   ⟨x.exteriorOpen, fun j => (x.squareData _).compact_torusImage, fun j => (x.squareData _).parametrized_torusImage, x.disjoint, i,
      ?_,?_, m⟩

 · obtain ⟨g, K, y, _, z, l, n⟩ := a.realize_fillings b e w
   refine ⟨_, _, y, z, l, fun j =>?_⟩
   obtain ⟨m, o, f, c, p⟩ := n j
   exact ⟨(x.squareData _).meridianSupport_of_transport x.ambientOpen x.exteriorOpen x.inessential (s _) m c o p, f⟩
 · intro j f h
   obtain ⟨r, rfl⟩ := torusLoops_mem.mp h
   exact ⟨(x.trivialGenerators j r).continuous, fun t => ⟨((x.trivialGenerators j r).mapsInto t).1, PuncturedSquareData.coordinateCircle_mem_torusImage r _⟩⟩
 intro j f h
 obtain ⟨r, rfl⟩ := torusLoops_mem.mp h
 exact x.trivialGenerators j r

lemma exists_disjoint_meridianSupports (x : TorusFillings V W D) :
   ∃ K, Pairwise (Disjoint on K) ∧ ∀ j, MeridianSupport V W (torusCenter (D j)) (K j) :=
 by
 obtain ⟨_, k,-,-, p, q⟩ := x.exists_meridianSupports_avoiding_disks (I := Empty) (d := Empty.elim)
     ⟨fun x => x.1.elim, fun {x _} => x.1.elim⟩ (fun x => x.1.elim)
      (fun _ => disjoint_right.mpr <| by rintro _ ⟨x, _, _⟩; exact x.1.elim)
 exact ⟨k, p, fun j => (q j).1⟩

end TorusFillings

end DifferentialTopology.Handles

end

end

end OAI
