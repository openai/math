import OAI.Geometry.ExoticSphere.CrossingBounds.ExteriorStrands
import OAI.Geometry.ExoticSphere.CrossingBounds.SeamFilling

/-!
Crossing charts give regular boundary data for fillings, even at a singular state. An enclosing
chart factors the filling through its interior.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Diagram
  Skein.FramedCurve
open Skein.WeightedTangle.Crossing (standardEnds endConfig)

lemma pos_shaft :
    Manifold.Orientation.PreservesOrientation spaceOrientation chartOrientation splitCoords :=
  positive_axisCoord

lemma tangentMap_shaft (p v : Solid) :
    TangentMap ambientSpace PortSpace splitCoords p v (splitCoords v) :=
  TangentMap.pair ⟨smoothAt_normalCoords p, d_normalCoords p v⟩ ⟨smoothAt_axisCoord p,
      d_axisCoord p v⟩

lemma shaft_small {x} (h : x ∈ barrel) : splitCoords x ∈ K :=
  ⟨mem_closedBall_zero_iff.mpr h.2, abs_le.mp h.1⟩

lemma shaft_inBox {x} (h : x ∈ barrel) : InBox (splitCoords x) :=
  inBox (shaft_small h)

lemma shaft_inChartImage {x} : InChartImage (splitCoords x) ↔ x ∈ bore := inChartImage_iff

lemma shaft_draft (p) : splitCoords (chamberCoords p) = interiorCoords p :=
  Prod.ext (yz_chamberCoords p) rfl

lemma shaft_axialCoord (x) : axialCoord (splitCoords x) = axisCoord x := rfl

lemma shaft_widthCoord (x) : widthCoord (splitCoords x) = x.1.2 := rfl

lemma shaft_heightCoord (x) : heightCoord (splitCoords x) = x.2 := rfl

namespace State

variable (M : AnnularWords.Models)
variable {m : ℕ} [EvenSize m] {I : Type} {i : I → Fin m} (S : State i)

abbrev toBandWind := M.torus.cylinder.inside.orientation

def chart (j : I) : Chart (toBandWind M) where
  f := slotChart (i j) (S.resolutions j) ∘ splitCoords
  pos x h := by
    rw [toBandWind, tor_dir]
    exact (pos_shaft.pointwise x).comp (positive_slotChart _ _ (shaft_inBox h))
  inj := fun _ hx _ hy e => splitCoords.injective
    (slotChart_inj _ _ (shaft_inBox hx) (shaft_inBox hy) e)

lemma place (j : I) :
    (S.chart M j).place = torusSlot M (i j) (S.resolutions j) :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun p => congrArg
      (slotChart (i j) (S.resolutions j)) (shaft_draft p))

lemma disjoint_slots : Pairwise (fun j k => Disjoint (S.chart M j).area (S.chart M k).area) := by
  intro j k ne
  apply disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact ne (S.inj (slotChart_separate _ (shaft_inBox hx) (shaft_inBox hy) e.symm))

lemma mem_exterior_iff_outsideSlots {z} : z ∈ Disk.Barrel.exterior (S.chart M) ↔ S.OutsideSlots z := by
  rw [exterior_iff]
  constructor
  · intro h j q b e
    obtain ⟨x, rfl⟩ := splitCoords.surjective q
    exact h j ⟨x, shaft_inChartImage.mp b, e⟩
  · rintro c j ⟨x, h, e⟩
    exact c j _ (shaft_inChartImage.mpr h) e

variable [Finite I] (x : I → Entry)

lemma cut_slot (j : I) :
    cut ((S.chart M j).read (S.filledLink M x)) = frame (x j) := by
  rw [← Chart.read_place, place]; exact S.read_slot ..

lemma frameAlongArcs (j : I) {q} (s : InBox q) (b : ¬ InChartImage q) :
    FrameAlongArcs (S.resolutions j) univ q (readSlotChart (i j) (S.resolutions j)
        (S.filledLink M x) q) := by
  have c := (S.outsideSlots_slotChart j s).mpr b
  have l := S.matchSlot j
  constructor
  · refine ((here_slotChart _ _ s).supp_iff.trans (c.support M x)).trans ?_
    rw [negativeCrossing_support _ _ s, l.support s]
    simp only [mem_univ, true_and]
    unfold negativeCrossing
    cases oddIndex (i j) <;> simp only [Bool.exists_bool, Bool.not_true, Bool.not_false] <;>
      (first | exact or_congr eq_comm eq_comm | exact or_comm.trans (or_congr eq_comm eq_comm))
  · intro a _ h
    by_cases w : a = oddIndex (i j)
    · subst a
      exact (pullFrame_mono (c.eq_loopFrame M x ((l.support s).mpr h.symm))).trans
        ((congrArg _ h.symm).trans (l.jet s.u))
    · have e : a = negativeCrossing (i j) := by unfold negativeCrossing; revert w; cases a <;> cases oddIndex (i j) <;> simp
      subst a
      have f : foot (i j) = (slotChart (i j) (S.resolutions j) q).1 := by rw [← h,negativeCrossing_fst]
      exact (pullFrame_mono (c.vertical M x f)).trans
        ((congrArg _ h.symm).trans (negativeCrossing_jet M (i j) (S.resolutions j) s.u))

private lemma calyx_field (t) : restrictedFrame univ t = (endConfig t).pointFrame := by
  funext v
  rw [restrictedFrame]
  split
  · rename_i g
    obtain ⟨b, _, rfl⟩ := g
    rw [← Crossing.endpoints_y Crossing.standardFraming]
    exact ((Boundary.pointFrame_val (endConfig t)
          ((Crossing.endpoints Crossing.standardFraming t).pt b)).trans
        (Crossing.EndpointConfig.eval (Crossing.endpoints Crossing.standardFraming t) b)).symm
  · rename_i g
    symm; by_contra h
    obtain ⟨k, rfl⟩ := ((endConfig t).pointFrame_iff _).mp h
    exact g ⟨Crossing.permutation t k, trivial, (Crossing.endpoints_y Crossing.standardFraming t
          _).symm⟩

lemma outside (j) {z : Solid} (s : InBox (splitCoords z)) (b : z ∉ bore) :
    (S.chart M j).read (S.filledLink M x) z = standardEnds.piecewiseFrame z := by
  have w := S.frameAlongArcs M x j s (mt shaft_inChartImage.mp b)
  let R := readSlotChart (i j) (S.resolutions j) (S.filledLink M x)
  have sh := LocalDiffeoAt.smoothAt (pos_shaft.regular z)
  have pull :
      (S.chart M j).read (S.filledLink M x) z = pullFrame ambientSpace
        (B := PortSpace) splitCoords R z :=
    (sh.pullFrame_comp (here_slotChart _ _ s).smoothAt _).symm
  rw [pull]
  by_cases h : 1 ≤ ‖normalCoords z‖
  · refine Eq.trans ?_ (standardEnds.lining_zero h).eq_of_nhds.symm
    have v : 1/2 ≤ ‖(splitCoords z).1‖ := le_trans (by norm_num) h
    exact pullFrame_mono (b' := (0 : Frame PortSpace)) (w.frame_eq_zero v)
  have k : 1 ≤ |axisCoord z| := le_of_not_gt fun n => b ⟨n,not_le.mp h⟩
  obtain ⟨t, g⟩ := wall_of_size k
  calc
    _ = pullFrame ambientSpace (B := PortSpace) splitCoords (pullFrame PortSpace (B := Sheet) Prod.fst (restrictedFrame univ t)) z :=
      pullFrame_mono (w.wall g)
    _ = (endConfig t).line z := by rw [calyx_field]; exact sh.pullFrame_comp smoothAt_fst _
    _ = standardEnds.piecewiseFrame z := by
      cases t
      · change axisCoord z < _ at g
        exact (ite_eq_left (by linarith : axisCoord z < 0)).symm
      · change 3/4 < axisCoord z at g
        exact (ite_eq_right (by linarith : ¬ axisCoord z < 0)).symm

lemma hem (j) : (S.chart M j).boundaryGerm standardEnds (S.filledLink M x) := by
  have b := standardEnds.barrelFrame_boundaryGerm (x j).tangle
  refine mem_nhdsSet_iff_forall.mpr (fun z h => ?_)
  filter_upwards [splitCoords.continuous.continuousAt.eventually (shaft_inBox h.1).near,
    b.filter_mono (nhds_le_nhdsSet h)] with u hu g
  by_cases k : u ∈ bore
  · exact (cut_eq_iff.mp ((S.cut_slot M x j).trans (standardEnds.cut_barrelFrame _).symm) k).trans g
  exact S.outside M x j hu k

end State

namespace State

variable (M : AnnularWords.Models)
variable {m : ℕ} [EvenSize m] {i : Bool → Fin m} (S : State i)
variable (c : Chart (toBandWind M)) (inset : Bool → Solid → Solid)

def Fits : Prop :=
  ∀ j, ∀ᶠ z in 𝓝ˢ barrel, inset j z ∈ bore ∧
    c.f (inset j z) = (S.chart M j).f z

variable {M S c inset}

namespace Fits
variable (k : S.Fits M c inset)
include k

lemma lies (j) {z} (h : z ∈ barrel) : inset j z ∈ bore :=
  ((k j).filter_mono (nhds_le_nhdsSet h)).self_of_nhds.1

lemma factors (j) {z} (h : z ∈ barrel) :
    c.f (inset j z) = (S.chart M j).f z :=
  ((k j).filter_mono (nhds_le_nhdsSet h)).self_of_nhds.2

lemma area_sub (j) : (S.chart M j).area ⊆ c.slot :=
  fun _ ⟨_, h, e⟩ => ⟨_, k.lies j h, (k.factors j h).trans e⟩

lemma off {z} (h : z ∉ c.slot) : ∀ᶠ y in 𝓝 z, S.OutsideSlots y := by
  have : T2Space M.torus.cylinder.inside.X := inferInstanceAs (T2Space ((Circle × Circle) × Band))
  have n (j) : ∀ᶠ y in 𝓝 z, y ∉ (S.chart M j).area :=
    (S.chart M j).compact_area.isClosed.isOpen_compl.mem_nhds (fun b => h (k.area_sub j b))
  filter_upwards [eventually_all.mpr n] with y hy
  rw [← S.mem_exterior_iff_outsideSlots M, exterior_iff]
  exact fun j b => hy j ((S.chart M j).subset_area b)

lemma outsideSlots_ambientCategory {z} (h : z ∈ rim) : ∀ᶠ p in 𝓝 z, S.OutsideSlots (c.f p) :=
  (c.regular h.1).smoothAt.continuous.eventually (k.off (mt (c.mem_slot h.1).mp h.2))

lemma pos (j) {z} (h : z ∈ barrel) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation spaceOrientation (inset j) z := by
  have a := (k j).filter_mono (nhds_le_nhdsSet h)
  have g :
      Manifold.Orientation.PreservesOrientationAt spaceOrientation
        Manifold.Collars.planeCylinder.inside.orientation (chamberPoint ∘ inset j) z := by
    apply (c.place.preservesOrientation.pointwise _).of_comp_left c.place.inj
    exact ((S.chart M j).pos z h).germ (a.mono fun _ hy =>
      ((congrArg c.f (chamberCoords_chamberPoint hy.1)).trans hy.2).symm)
  exact (g.comp (positive_chamberCoords.pointwise _)).germ
    (a.mono fun _ hy => chamberCoords_chamberPoint hy.1)

def localSlot (j : Bool) : Inset where
  f := inset j
  pos _ := k.pos j
  inj := fun _ hx _ hy e => (S.chart M j).inj hx hy
    ((k.factors j hx).symm.trans ((congrArg c.f e).trans (k.factors j hy)))

lemma mem_localExterior_iff {z} (h : z ∈ barrel) :
    z ∈ Disk.Barrel.exterior k.localSlot ↔ S.OutsideSlots (c.f z) := by
  rw [← S.mem_exterior_iff_outsideSlots M, exterior_iff, exterior_iff]
  constructor
  · rintro g j ⟨p, b, e⟩
    have r := bore_subset b
    exact g j ⟨p, b, c.inj (bore_subset (k.lies j r)) h ((k.factors j r).trans e)⟩
  rintro g j ⟨p, b, rfl⟩
  exact g j ⟨p, b, (k.factors j (bore_subset b)).symm⟩

lemma read (j) (w) :
    (k.localSlot j).read (c.read w) =ᶠ[𝓝ˢ barrel] (S.chart M j).read w :=
  (k.localSlot j).read_compare (S.chart M j) c.f
    ((k j).mono fun _ h => h.2)
    (by rintro _ ⟨_, h, rfl⟩; exact c.pos _ (bore_subset (k.lies j h)))
    .rfl

end Fits

variable (M S c) (x : Bool → Entry)

abbrev chartDiagram := c.read (S.filledLink M x)

variable {M S c x} {q : Ends} (h : c.boundaryGerm q (S.filledLink M x))

include h in
lemma enclosingDiagram : DisjointSlots (fun _ : Unit => q) (fun _ => c) (S.filledLink M x) where
  apart := fun _ _ e => (e rfl).elim
  hems _ := h

def outer : Insertion (fun _ : Unit => q.sig) (stage M (m := m)) :=
  DisjointSlots.op (v := S.filling M x) (enclosingDiagram h)

lemma outer_slot : (outer h).placements () = c.place := rfl

namespace Fits
variable (k : S.Fits M c inset)

include h in
lemma nest : Disk.Barrel.Configuration crossingBoundary q k.localSlot (S.chartDiagram M c x) where
  toTangle := DisjointSlots.tangle (v := S.filling M x) (enclosingDiagram h) ()
  apart := by
    intro j l ne
    apply disjoint_left.mpr
    rintro _ ⟨p, b, rfl⟩ ⟨v, d, e⟩
    exact disjoint_left.mp (S.disjoint_slots M ne)
      ⟨p, b, (k.factors j b).symm⟩
      ⟨v, d, (k.factors l d).symm.trans (congrArg c.f e)⟩
  hems j := (boundaryGerm_congr (k.read j _)).mpr (S.hem M x j)
  planar j := by
    rintro _ ⟨p, b, rfl⟩
    exact k.lies j b

lemma core (j) : ((k.nest h).tangle j).actual = x j := by
  apply frame_ext
  rw [← S.cut_slot M]
  apply cut_eq_iff.mpr
  exact fun _ b => ((k.read j _).filter_mono
    (nhds_le_nhdsSet (bore_subset b))).eq_of_nhds

lemma hit :
    (outer h).insert (fun _ => (k.nest h).toTangle.actual) = S.filling M x :=
  DisjointSlots.action_eq (v := S.filling M x) (enclosingDiagram h)

lemma combine :
    (S.op M).pack = (outer h).subst (ports crossingBoundary) splitter_one
      (fun _ => (k.nest h).op) := by
  refine Insertion.insertionSample_ext ?_ x ?_
  · funext j
    refine Eq.trans ?_ ((outer h).placements_subst (ports crossingBoundary) splitter_one
        (fun _ => (k.nest h).op) () j).symm
    apply Manifold.Collars.OrientedEmbedding.ext_fun
    funext z
    rw [RegularOp.pack_e, S.op_slot, ← S.place M, outer_slot]
    exact (k.factors j (chamberCoords_barrel z)).symm.trans
      (congrArg c.f ((k.nest h).projection_commutes j z).symm)
  have t : (k.nest h).op.insert x = (k.nest h).toTangle.actual :=
    (congrArg _ (funext (k.core h)).symm).trans (k.nest h).action_eq
  exact (k.hit h).symm.trans (congrArg (outer h).insert (funext fun _ => t.symm))

end Fits
end State
end CrossingBounds

end

end OAI.Geometry.ExoticSphere
