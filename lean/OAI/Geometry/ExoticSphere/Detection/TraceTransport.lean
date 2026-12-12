import OAI.CategoryTheory.BigradedDG.Morita.Fractions

/-!
Restriction and change of bimodule transport the pairing and preserve the eastern and western trace
relations.
-/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {I J K : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
variable {i : I} {j : J} {k : K} {f : I → J}

structure Geometry.ExoticSphere.Detection.TracePairing (A : Morita.IndexedCategory I) (i : I) where
  traces : Geometry.ExoticSphere.Detection.Traces A i
  east : Morita.PointedRightModule A i
  west : Morita.PointedLeftModule A i

abbrev Geometry.ExoticSphere.Detection.TracePairing.markedPairing
    (b : Geometry.ExoticSphere.Detection.TracePairing A i) :
    Geometry.ExoticSphere.Detection.MarkedPairing A i :=
  b.traces.markedPairing b.east b.west

structure Geometry.ExoticSphere.Detection.TraceTransport
    (a : Geometry.ExoticSphere.Detection.TracePairing A i)
    (b : Geometry.ExoticSphere.Detection.TracePairing B j) where
  send : Geometry.ExoticSphere.Detection.ClassMap a.markedPairing b.markedPairing
  east : a.traces.EastRelation a.east → b.traces.EastRelation b.east
  west : a.traces.WestRelation a.west → b.traces.WestRelation b.west

namespace Geometry.ExoticSphere.Detection.TraceTransport

def trans {a : TracePairing A i} {b : TracePairing B j} {c : TracePairing C k}
    (u : TraceTransport a b) (v : TraceTransport b c) : TraceTransport a c where
  send := u.send.trans v.send
  east := fun h => v.east (u.east h)
  west := fun h => v.west (u.west h)

def change {t : Traces A i} {n n' : Morita.PointedRightModule A i}
    {k k' : Morita.PointedLeftModule A i}
    (p : Morita.PointedMap n n') (q : Morita.PointedMap k k') :
    TraceTransport ⟨t, n, k⟩ ⟨t, n', k'⟩ where
  send := ClassMap.change (t.slot 10) p q
  east := by
    change t.EastRelation n → t.EastRelation n'
    unfold Traces.EastRelation
    intro e
    rw [← p.map_point, ← Morita.Zigzag.rightAction, ← Morita.Zigzag.rightAction, e]
  west := by
    change t.WestRelation k → t.WestRelation k'
    unfold Traces.WestRelation
    intro e
    rw [← q.map_point, ← Morita.Zigzag.leftAction, ← Morita.Zigzag.leftAction, e]

def move {a : TracePairing A i} {b : TracePairing B (f i)}
    (F : Morita.QuasiFunctor A B f) (h : PreservesTraces F a.traces b.traces)
    (p : Morita.PointedMap (a.east.comp (F.pointedAt i)) b.east) (q : Morita.PointedMap a.west
        ((F.pointedAt i).comp b.west)) :
    TraceTransport a b where
  send := (show PairingTransport F a.markedPairing b.markedPairing from ⟨p, q, h.slot 10⟩).classMap
  east := h.east p
  west := h.west q

end Geometry.ExoticSphere.Detection.TraceTransport

abbrev Geometry.ExoticSphere.Detection.Traces.restrict (f : I → J) (i)
    (t : Geometry.ExoticSphere.Detection.Traces B (f i)) :
    Geometry.ExoticSphere.Detection.Traces (B.restrict f) i :=
  ⟨fun z => Morita.restrictClass f i (t.slot z), fun z => Morita.restrictClass f i (t.seam z)⟩

abbrev Geometry.ExoticSphere.Detection.TracePairing.restrict (f : I → J) (i)
    (b : Geometry.ExoticSphere.Detection.TracePairing B (f i)) :
    Geometry.ExoticSphere.Detection.TracePairing (B.restrict f) i :=
  ⟨b.traces.restrict f i, Morita.restrictRight f i b.east, Morita.restrictLeft f i b.west⟩

def CategoryTheory.BigradedDG.Morita.RestrictionCalculus.transport (p : Morita.RestrictionCalculus)
    (f : I → J) (i) (b : Geometry.ExoticSphere.Detection.TracePairing B (f i))
    (h : Morita.DetectsSupportedKernel f b.east.bimodule) :
      Geometry.ExoticSphere.Detection.TraceTransport b (b.restrict f i) where
  send := (p.pullback f i b.markedPairing h).classMap
  east := fun e => e
  west := fun e => e

def CategoryTheory.BigradedDG.Morita.DegreeZeroClass.map (F : Morita.QuasiFunctor A B f)
    (u : Morita.DegreeZeroClass A i) :
    Morita.DegreeZeroClass B (f i) :=
  ⟨F.mapCohomology u.val, F.mapCohomology.map_degree u.degree⟩

def Geometry.ExoticSphere.Detection.Traces.map (F : Morita.QuasiFunctor A B f)
    (t : Geometry.ExoticSphere.Detection.Traces A i) :
    Geometry.ExoticSphere.Detection.Traces B (f i) :=
  ⟨fun z => (t.slot z).map F, fun z => (t.seam z).map F⟩

lemma Geometry.ExoticSphere.Detection.Traces.preserves (F : Morita.QuasiFunctor A B f)
    (t : Geometry.ExoticSphere.Detection.Traces A i) :
    Geometry.ExoticSphere.Detection.PreservesTraces F t (t.map F) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

end

end OAI
