import OAI.Geometry.ExoticSphere.SlotAction.AlgebraAction
import OAI.Geometry.ExoticSphere.SlotAction.SlotGeometry

/-!
Ordinary and localized algebra actions are compared on slots, vertices and the ambient category.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace SlotAction

open OAI.CategoryTheory.DG hiding Slot live
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence _root_.CategoryTheory BigradedTrace Charge.Collar
open Skein.EnhancedSewing Sweep Decomposition

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
  {R : PhasedCategories} {D : CylinderOps} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
      (AnnularWords.vacuumEnd AnnularWords.models R) ()}

structure LocalizedAmbient (F : CollarData H D pin p) (W : SlotGeometry O) where
  localization (b) : CategoryTheory.BigradedDG.Morita.PolynomialLocalization (ZeroWidthSubcategory R D (W.site b)) (denominators (SlotAction.live b))
  action (b s) :
    ((localization b).endEval (emptyThinWire R D (W.site b)) (MvPolynomial.X s)).val =
      (R.post .lifted _ (ambientPiece O b) (W.site b s)).mapCohomology (i := ()) (i' := ()) pin.val

abbrev ambientAlgebras (O : WestComplement p) (R : PhasedCategories) (b : Bool) :=
  (R.emptyBoundaryCategory .lifted (ambientPiece O b)).endAlgebra emptyTangle

variable {F : CollarData H D pin p} {W : SlotGeometry O}

namespace LocalizedAmbient
variable (q : LocalizedAmbient F W)

abbrev field (b) := (q.localization b).endAlgebra (emptyThinWire R D (W.site b))

abbrev localizeAmbient (b) :
    CategoryTheory.BigradedDG.Morita.AlgebraMorphism (ambientAlgebras O R b) (q.field b) :=
  (q.localization b).endMap (emptyThinWire R D (W.site b))

structure TensorGenerators where
  tuple (b) : (∀ i : SlotAction.live b, (F.v i).category) → (q.localization b).perfectCategory H
  dense (b) (I : SlotAction.live b → Type) (g : ∀ i, I i → (F.v i).category)
    (gen : ∀ i : SlotAction.live b, (F.v i).category.Generates (g i)) :
    ((q.localization b).perfectCategory H).Generates (fun x : ∀ i, I i => tuple b (fun i => g i (x i)))

end LocalizedAmbient

structure LocalizedAlgebraComparison (st : GenericLocalization F) (q : LocalizedAmbient F W) where
  unlocalized : AlgebraAction (rawTargets F) (ambientAlgebras O R)
  localized : AlgebraAction (genericTargets F) q.field
  anchor : localized.vertexAlgebras = st.generic
  localizationMap : DerivedHom unlocalized.X localized.X
  joint (b s) : DerivedBimodule.Represents (unlocalized.slot b s) (R.post .lifted _ _ (W.site b s))
  pier (b i) : DerivedBimodule.Represents (unlocalized.vertexMap b i) (R.post .lifted _ _ (W.toSlotAtlas.vertexEmb b i i.prop))
  inc : DerivedBimodule.Represents unlocalized.restore (inc R O)
  slotOperation : DerivedBimodule.Represents (unlocalized.dim localized localizationMap .band) (F.annular.slot.endMap emptyTangle)
  placement (i) : DerivedBimodule.Represents (unlocalized.dim localized localizationMap (vertex i)) ((F.v i).vertex.endMap emptyTangle)
  ambient (b) : DerivedBimodule.Represents (unlocalized.ambientMap localized localizationMap b) (q.localizeAmbient b)

namespace LocalizedAlgebraComparison

variable {st : GenericLocalization F} {q : LocalizedAmbient F W}
  (k : LocalizedAlgebraComparison st q) (feed : q.TensorGenerators)

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  PhasedCategories.post

private theorem path {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra} {f g : DerivedHom A B}
    {a c : CategoryTheory.BigradedDG.Morita.AlgebraMorphism A B}
    (e : f = g) (h : DerivedBimodule.Represents f a) (t : DerivedBimodule.Represents g c) :
    Nonempty (a.MarkedIso c) :=
  h.path (e.symm ▸ t)

private theorem turn (u) :
    DerivedBimodule.Represents (k.localized.vertexAlgebras.turn u) (F.annular.turn u) := by
  rw [k.anchor]; exact st.turn _

private theorem placementLocalized (i l) :
    DerivedBimodule.Represents (k.localized.vertexAlgebras.leg i trivial l) ((F.v i).leg l) := by
  rw [k.anchor]; exact st.leg ..

def sideSystem (b) : SewingData F (Y := ambientPiece O b) (W.site b) (SlotAction.live b) where
  full := q.localization b
  weight := q.action b
  slot s := DerivedBimodule.representative (k.localized.slot b s)
  commutes s := path (k.unlocalized.dim_slot k.localized k.localizationMap b s) (k.slotOperation.comp (.representative _))
    ((k.joint b s).comp (k.ambient b))
  v i h := DerivedBimodule.representative (k.localized.vertexMap b ⟨i, h⟩)
  low s _ := path (k.localized.low b s) (.representative _)
    ((k.placementLocalized ..).comp (.representative _))
  high s h := path (k.localized.high b s h) (.representative _)
    (((k.turn _).comp (k.placementLocalized ..)).comp (.representative _))
  tuple := feed.tuple b
  dense := feed.dense b

def matchedSystems : OmissionDiagram F O (W.site true) where
  full := k.sideSystem feed true
  embed i := W.toSlotAtlas.vertexEmb true i trivial
  atVertex := W.toSlotAtlas.vertex_full
  commutesVertex i := path (k.unlocalized.dim_vertexMap k.localized k.localizationMap true ⟨i, trivial⟩)
    ((k.placement _).comp (.representative _)) ((k.pier true _).comp (k.ambient true))
  restrictedSlots := W.site false
  foot := W.foot
  omitted := k.sideSystem feed false
  restore := DerivedBimodule.representative k.localized.restore
  fill := path (k.unlocalized.ambientMap_restore k.localized k.localizationMap) ((k.ambient _).comp (.representative _))
    (k.inc.comp (k.ambient true))
  atSlot s := path (k.localized.slot_restore s)
    ((DerivedBimodule.Represents.representative _).comp (.representative _)) (.representative _)
  atPier i h := path (k.localized.vertexMap_restore ⟨i, h⟩)
    ((DerivedBimodule.Represents.representative _).comp (.representative _)) (.representative _)

/-- Flatten boolean-indexed algebras. -/
def localizedPresentation :
    AlgebraAction (genericTargets F) (InterpretedAction.targets (k.matchedSystems feed)) :=
  { k.localized with
    endomorphismIso := fun
      | true => k.localized.endomorphismIso true
      | false => k.localized.endomorphismIso false
    ambientIso := by
      intro b
      cases b
      · exact k.localized.ambientIso false
      · exact k.localized.ambientIso true }

def interpretedAction : InterpretedAction st (k.matchedSystems feed) where
  algebraAction := k.localizedPresentation feed
  anchor := k.anchor
  slots := by
    rintro (_|_) s
    · exact DerivedBimodule.Represents.representative (k.localized.slot false s)
    · exact DerivedBimodule.Represents.representative (k.localized.slot true s)
  vertices := by
    rintro (_|_) i
    · exact DerivedBimodule.Represents.representative (k.localized.vertexMap false i)
    · exact DerivedBimodule.Represents.representative (k.localized.vertexMap true i)
  restoration := DerivedBimodule.Represents.representative k.localized.restore

theorem edict (s) :
    (Charge.Collar.inc R O).ring ((k.matchedSystems feed).omitted.rawEvaluation (MvPolynomial.X s)) =
      (k.matchedSystems feed).full.rawEvaluation (MvPolynomial.X s) := by
  have h := (path (k.unlocalized.slot_restore s) ((k.joint false s).comp k.inc)
      (k.joint true s)).some.map (i := ()) (i' := ()) pin.val
  erw [CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose_h, ← q.action false s,
      ← q.action true s] at h
  exact h

end LocalizedAlgebraComparison
end SlotAction

end

end OAI.Geometry.ExoticSphere
