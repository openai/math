import OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence
import OAI.CategoryTheory.BigradedDG.Morita.ThickGeneration
import OAI.Geometry.ExoticSphere.Charge.GenerationByRetracts
import OAI.Geometry.ExoticSphere.SlotAction.PolynomialAction

/-!
Torus collars on the ambient pieces define polynomial actions on the subcategory of zero-width
objects.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open Incidence CollarSlots Decomposition Sweep Skein.EnhancedSewing
open CollarSlots.SlotAtlas

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

abbrev ambientPiece (O : WestComplement p) (b : Bool) := chamber O (.ambient b)

structure SlotGeometry (O : WestComplement p) extends SlotAtlas O where
  site (b : Bool) : Slot → TorusCollar AnnularWords.models (nil .lifted (ambientPiece O b))
  precise (b) : site b = toSlotAtlas.slots b

namespace SlotGeometry

variable (W : SlotGeometry O)

lemma foot (s : Slot) :
    O.inclusion.f ∘ (W.site false s).f = (W.site true s).f := by
  rw [W.precise, W.precise]
  exact W.toSlotAtlas.slot_minus _

variable (b : Bool) (D : CylinderOps) (x : VertexWires b p)

def zeroWidthSlice (s : Slot) : Slice D (W.site b s) (W.toSlotAtlas.vertexRow b x) where
  p := 0
  placement := (W.toSlotAtlas.rowSocket b x s D).placement
  image_unit := (W.toSlotAtlas.rowSocket b x s D).image_unit
  site := congrFun (W.precise b).symm s

def zeroWidthWire : ZeroWidth D (W.site b) :=
  ⟨⟨W.toSlotAtlas.vertexRow b x, W.zeroWidthSlice b D x⟩, fun _ => rfl⟩

lemma zeroWidthWire_vacuum (R : PhasedCategories) :
    W.zeroWidthWire b D (fun _ => emptyTangle) = emptyThinWire R D (W.site b) :=
  underlyingWire_inj (W.toSlotAtlas.row_vacuum b)

lemma generates {R : PhasedCategories} (h : Charge.PhasedTangles.GeneratedByRetracts R D
      W.toSlotAtlas) :
    (ZeroWidthSubcategory R D (W.site b)).bundled.Generates (W.zeroWidthWire b D) := by
  obtain ⟨W0, s, hs⟩ := W
  obtain rfl : s = W0.slots := funext hs
  rw [CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff]
  intro x
  obtain ⟨y, ⟨r⟩⟩ := h.exists_retract b x
  exact .retract r (.of ⟨y, rfl⟩)

end SlotGeometry
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000
set_option genInjectivity false

namespace SlotAction

open OAI.Algebra.BigradedComplex Incidence Decomposition Skein.EnhancedSewing Sweep AnnularWords
  OAI.CategoryTheory.BigradedDG

/-- End action at a filling. -/
abbrev send (R : PhasedCategories) {h : PhaseMode} {s u : PhasedSite h} (f : UnaryOp s u)
    {x z} (p : f.obj x = z) (a : (R.C s).cohomHom x x) : (R.C u).cohomHom z z :=
  ((R.one f).toEnd x z p).mapCohomology (i := ()) (i' := ()) a

def DisjointCommute (R : PhasedCategories) : Prop :=
  ∀ {h : PhaseMode} {s t u : PhasedSite h} (f : UnaryOp s u) (g : UnaryOp t u)
    (_ : Disjoint (Set.range f.embedding.f) (Set.range g.embedding.f))
    {x y z} (p : f.obj x = z) (q : g.obj y = z)
    {a : (R.C s).cohomHom x x} {b : (R.C t).cohomHom y y}
    (_ : Morita.Homogeneous 0 a) (_ : Morita.Homogeneous 0 b),
    send R f p a ⋄ send R g q b = send R g q b ⋄ send R f p a

attribute [local irreducible] Cochain.coh

variable {R : PhasedCategories} {D : CylinderOps}

structure SweepCompatibility (D : CylinderOps) (pin : Morita.DegreeZeroClass (vacuumEnd models R)
      ()) where
  sweepSystem : SweepSystem R D models
  vac : sweepSystem.mode 0 0 = pin.val
  disjointCommute : DisjointCommute R
  slidingLaw : SlidingLaw sweepSystem

variable {pin : Morita.DegreeZeroClass (vacuumEnd models R) ()}
variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P}

namespace SlotGeometry
variable (W : SlotGeometry O) (rho : SweepCompatibility D pin) (b : Bool)

abbrev localizedMode (z : ZeroWidth D (W.site b)) (s : Slot) :
    Morita.DegreeZeroEnd (ZeroWidthSubcategory R D (W.site b)) z :=
  let a := z.val.slice s
  ⟨a.operator rho.sweepSystem 0, (a.mapEnd R).map_degree (rho.sweepSystem.gr a.p 0)⟩

lemma localizedMode_commute (z : ZeroWidth D (W.site b)) (s t : Slot) :
    Commute (localizedMode W rho b z s) (localizedMode W rho b z t) := by
  by_cases h : s = t
  · rw [h]
  apply Morita.DegreeZeroEnd.unique
  let a := z.val.slice s
  let c := z.val.slice t
  exact rho.disjointCommute a.placement c.placement
    (by rw [a.site,c.site]
        change Disjoint (Set.range (W.site b s).f) (Set.range (W.site b t).f)
        rw [W.precise]; exact W.slot_disjoint b h)
    a.image_unit c.image_unit (rho.sweepSystem.gr a.p 0) (rho.sweepSystem.gr c.p 0)

def slotAction : PolynomialAction Slot (ZeroWidthSubcategory R D (W.site b)) where
  eval z := Morita.CentralFractions.eval (localizedMode W rho b z) (localizedMode_commute W rho b z)

lemma slotAction_var (z) (s) :
    (W.slotAction rho b).var z s = (z.val.slice s).operator rho.sweepSystem 0 :=
  congrArg Morita.DegreeZeroEnd.cls (Morita.CentralFractions.eval_X _
      (W.localizedMode_commute rho b z) s)

lemma slotAction_almost : (W.slotAction rho b).AlmostCentral := by
  intro p i j
  refine Morita.LocalNilpotence.locallyNilpotentCommutator_polynomial
    ((W.slotAction rho b).action i) ((W.slotAction rho b).action j)
    (fun s => ?_) p
  change (ZeroWidthSubcategory ..).LocallyNilpotentCommutator ((W.slotAction rho b).var i s)
    ((W.slotAction rho b).var j s)
  rw [slotAction_var, slotAction_var]
  exact rho.slidingLaw (i.val.slice s) (j.val.slice s) 0

lemma slotAction_beach (s) :
    (W.slotAction rho b).var (emptyThinWire R D (W.site b)) s =
      (R.post .lifted _ (ambientPiece O b) (W.site b s)).mapCohomology (i := ())
        (i' := ()) pin.val := by
  rw [slotAction_var, ← rho.vac]; rfl

lemma slotAction_zeroWidthWire (y) (s) :
    (W.slotAction rho b).var (W.zeroWidthWire b D y) s =
      send R (W.rowSlot b y s).val (W.rowSlot b y s).property pin.val := by
  rw [slotAction_var, ← rho.vac]; rfl

end SlotGeometry
end SlotAction

end

end OAI.Geometry.ExoticSphere
