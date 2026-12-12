import OAI.Geometry.Skein.Lee.ClosedRealization
import OAI.Geometry.Skein.Lee.NormalizedTransport
import OAI.Geometry.Skein.Projection.TiledMap

/-!
Relate compatible pairs of boundary states to Boolean colorings of the surface components.
-/

namespace OAI.Geometry.Skein.Projection.RectangleMap

open Function Set Filter _root_.Topology
open scoped ContDiff Classical Matrix BigOperators
noncomputable section

open Classical Lee Matrix Lee.BasedTangle Lee.Diagram
open Lee.Complexes Lee.Complexes.Matching Lee.Complexes.GradedSum Lee.Contraction Lee.Tangle
  Lee.Tangle.Boundary Lee.BasedTangle.BasedComplex Lee.Complexes.ChainComplex
open Lee.ExtremalSupport Lee.ExtremalSupport.SupportParity
  Lee.ExtremalSupport.SupportParity.FreeCoordinates
open Lee.Khovanov.ClosedTangles
open OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
namespace Colorings.Graph

variable {W : FramedSurface} {A B : OrientedBoundary} {a b c l r : ℝ} {x y : Word A B}
section

local notation "M"=> W.room fst snd l r
local notation "μ"=> colorRelation W a b l r x y
abbrev CompatibleStates (W : FramedSurface) (a b l r : ℝ) {A B} (x y : Word A B) :=
  {p : x.basedComplex.CompatiblePairs y.basedComplex // colorRelation W a b l r x y p}

variable (e : BoundaryReadings W a b l r x y) (t : RectangleEulerCount (W.rectangle a b l r)
    (W.border a b l r))

def coloring (i : CompatibleStates W a b l r x y) : BoolMap (W.rectangle a b l r) :=
  BoolMap.ofContinuousOn i.prop.choose i.prop.choose_spec.cont

include e t
lemma coloring_eqOn {z} {h : SurfaceColoring} (g : ExtendsColors W a b l r x y h z.val.val.1
      z.val.val.2) :
    EqOn (coloring (show CompatibleStates W a b l r x y from z)).extend h
      (W.rectangle a b l r) := by
 intro p P
 rw [BoolMap.extend_apply _ P]
 exact e.uniqueExtension t _ _ _ _ z.prop.choose_spec g P
include e t
private lemma bijective_coloring :
    Bijective (coloring (W := W) (x := x) (y := y) (a := a) (b := b) (l := l) (r := r)) := by
 constructor
 · intro u v k
   let f := u.prop.choose_spec; let g := v.prop.choose_spec
   have H : EqOn u.prop.choose v.prop.choose (W.rectangle a b l r) :=
     fun p P => ContinuousMap.congr_fun k ⟨p, P⟩
   exact Subtype.ext (Subtype.ext (Prod.ext ((f.bottom.full g.bottom (f.cont.mono e.compact_south)
           (g.cont.mono e.compact_south)).mpr (H.mono e.compact_south))
         ((f.top.full g.top (f.cont.mono e.compact_north) (g.cont.mono e.compact_north)).mpr
           (H.mono e.compact_north))))
 intro d
 let f := d.extend
 obtain ⟨i, k, m⟩ := e.states (d.continuousOn_extend.mono sdiff_subset)
 let c : CompatibleStates W a b l r x y := ⟨i, f, d.continuousOn_extend, k, m⟩
 refine ⟨c, ContinuousMap.ext fun z => ?_⟩
 exact (BoolMap.extend_apply _ z.prop).symm.trans
   (((coloring_eqOn e t (z := c) ⟨d.continuousOn_extend, k, m⟩) z.prop).trans
     (BoolMap.extend_apply _ z.prop))

private def coloringEquiv := Equiv.ofBijective _ (bijective_coloring e t)

noncomputable def nandColor (u v : CompatibleStates W a b l r x y) :
    CompatibleStates W a b l r x y :=
 ⟨x.basedComplex.nandPair y.basedComplex u.val v.val, (e.colorRelation_degree t).nand u.prop v.prop⟩

open OAI.Topology.AlexanderSpanier

omit e t in
lemma log_card_subsets {G}[Fintype G] (p : G → Bool) :
 Nat.log 2 (Nat.card (PrincipalInterval (BasedTangle.pointwiseNand (fun _ => false)) p)) =
   (Finset.univ.filter fun i => p i).card := by
 rw [SupportParity.card_interval, Nat.log_pow (by decide : 1 < 2)]
 simp only [flipSet]
 congr 1; ext ; simp

private lemma coloring_nand (i j : CompatibleStates W a b l r x y) :
 letI := BoundaryReadings.finite_surface_colors (W := W) t
 boolMapEquiv (coloring (Graph.nandColor e t i j)) = BasedTangle.pointwiseNand (fun _ => false)
   (boolMapEquiv (coloring i)) (boolMapEquiv (coloring j)) := by
 let := BoundaryReadings.finite_surface_colors t
 funext z
 obtain ⟨p, rfl⟩ := mk_surjective z
 simp only [BasedTangle.pointwiseNand, boolMapEquiv_mk]
 let h := i.prop.choose_spec
 let k := j.prop.choose_spec
 let f (p : SpaceTime) := nand (i.prop.choose p) (j.prop.choose p)
 have u (p : SpaceTime) : f p = nand (i.prop.choose p) (j.prop.choose p) := rfl
 have S (v w : Bool) := (show ∀a b, nand a b = basedNand false a b by decide) v w
 have H :
     ExtendsColors W a b l r x y f (Graph.nandColor e t i j).val.val.1
       (Graph.nandColor e t i j).val.val.2 := by
    refine ⟨(continuous_of_discreteTopology (f := fun p :
            Bool×Bool => nand p.1 p.2)).comp_continuousOn (h.cont.prodMk k.cont),
      e.south.nand h.bottom (continuousOn_band e.wide.le (h.cont.mono e.compact_south)) k.bottom (continuousOn_band e.wide.le (k.cont.mono e.compact_south)),
      e.north.nand h.top (continuousOn_band e.wide.le (h.cont.mono e.compact_north)) k.top (continuousOn_band e.wide.le (k.cont.mono e.compact_north))⟩
 erw [← BoolMap.extend_apply _ p.prop]
 exact ((coloring_eqOn e t H) p.prop).trans (S _ _)

private lemma card_compatibleStates (i : CompatibleStates W a b l r x y) :
 Nat.card (PrincipalInterval (Graph.nandColor e t) i) = Nat.card
   (RestrictedInterval (x.basedComplex.nandPair y.basedComplex) μ i.val) := by
 apply Nat.card_congr
 let u :=
   {j : x.basedComplex.CompatiblePairs y.basedComplex// μ j ∧ x.basedComplex.nandPair y.basedComplex
       (x.basedComplex.nandPair y.basedComplex i.val j) (x.basedComplex.nandPair y.basedComplex
         i.val j) = j}
 change {y // Graph.nandColor _ _ (Graph.nandColor _ _ i y) (Graph.nandColor _ _ i y) = y }≃ _
 refine ⟨fun ⟨j, h⟩ => ⟨j.val, j.prop, congrArg (fun y : CompatibleStates W a b l r x y => y.val)
       h⟩,
    fun j => ⟨⟨j.val, j.prop.1⟩, Subtype.ext j.prop.2⟩,
    fun _ => rfl, fun _ => rfl⟩

def countTrue {U : Set SpaceTime} [Finite (BoolMap U)] (f : BoolMap U) : ℕ :=
  (Finset.univ.filter (fun i => boolMapEquiv f i)).card

lemma turns_eq_countTrue (i : CompatibleStates W a b l r x y) :
  letI := BoundaryReadings.finite_surface_colors (W := W) t
  (supportRank μ i.val) = countTrue (coloring i) := by
 let := BoundaryReadings.finite_surface_colors t
 rw [supportRank, ← card_compatibleStates e t, card_interval_map
     ((coloringEquiv e t).trans boolMapEquiv) (coloring_nand e t) i]
 exact log_card_subsets _

end

variable {x : ClosedWord}

private abbrev emptyWord := Khovanov.ClosedTangles.emptyWord

variable (e : BoundaryReadings W a b l r Graph.emptyWord x)
  (k : BoundaryReadings W b c l r x Graph.emptyWord)

local instance : Subsingleton Graph.emptyWord.basedComplex.IsolatedState := ⟨fun _i _j=>Subtype.ext (Tangle.identity_state_eq_iff.mpr (Subsingleton.elim _ _))⟩

end Colorings.Graph

end

end OAI.Geometry.Skein.Projection.RectangleMap
