import OAI.CategoryTheory.BigradedDG.Morita.PointedBimodule
import OAI.Geometry.ExoticSphere.Incidence

/-!
Invertibility of the trace minus a scalar separates the marked class from that multiple of the
vacuum, provided the eastern vacuum survives and the western pairing is injective in degree zero.
-/

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K} {D : Morita.IndexedCategory L}

structure CategoryTheory.BigradedDG.Morita.DegreeZeroClass (A : Morita.IndexedCategory I)
    (i : I) where
  val : A.cohomHom i i
  degree : Morita.Homogeneous 0 val

structure Geometry.ExoticSphere.Detection.MarkedPairing (A : Morita.IndexedCategory I) (i : I) where
  east : Morita.PointedRightModule A i
  west : Morita.PointedLeftModule A i
  trace : Morita.DegreeZeroClass A i

variable {i : I} {j : J} {u : K}
variable {f : I → J}

structure Geometry.ExoticSphere.Detection.PairingTransport (F : Morita.QuasiFunctor A B f)
    (S : Geometry.ExoticSphere.Detection.MarkedPairing A i)
    (T : Geometry.ExoticSphere.Detection.MarkedPairing B (f i)) where
  right : Morita.PointedMap (S.east.comp (F.pointedAt i)) T.east
  left : Morita.PointedMap S.west ((F.pointedAt i).comp T.west)
  map_trace : F.mapCohomology S.trace.val = T.trace.val

namespace Geometry.ExoticSphere.Detection.MarkedPairing
variable (S : MarkedPairing A i)

abbrev bimodule := S.east.bimodule ⊚ S.west.bimodule

abbrev total := S.bimodule.c () ()

def vacuum : Morita.Cohomology S.total := S.east.point ⋈ S.west.point

def marked : Morita.Cohomology S.total := (S.east.point ◁ S.trace.val) ⋈ S.west.point

end Geometry.ExoticSphere.Detection.MarkedPairing

/-- Simultaneous forward transport of both readings. -/
structure Geometry.ExoticSphere.Detection.ClassMap
    (S : Geometry.ExoticSphere.Detection.MarkedPairing A i)
    (T : Geometry.ExoticSphere.Detection.MarkedPairing B j) where
  map : Morita.CohomologyMap S.total T.total
  map_vacuum : map S.vacuum = T.vacuum
  map_marked : map S.marked = T.marked

def Geometry.ExoticSphere.Detection.ClassMap.trans
    {S : Geometry.ExoticSphere.Detection.MarkedPairing A i}
    {T : Geometry.ExoticSphere.Detection.MarkedPairing B j}
    {U : Geometry.ExoticSphere.Detection.MarkedPairing C u}
    (p : Geometry.ExoticSphere.Detection.ClassMap S T) (q : Geometry.ExoticSphere.Detection.ClassMap
        T U) : Geometry.ExoticSphere.Detection.ClassMap S U where
  map := q.map.comp p.map
  map_vacuum := by rw [Morita.CohomologyMap.comp_apply,p.map_vacuum,q.map_vacuum]
  map_marked := by rw [Morita.CohomologyMap.comp_apply,p.map_marked,q.map_marked]

namespace Geometry.ExoticSphere.Detection.PairingTransport
variable {S : MarkedPairing A i} {T : MarkedPairing B (f i)}
variable {F : Morita.QuasiFunctor A B f} (m : PairingTransport F S T)

def pairingMap : Morita.DerivedMap S.bimodule T.bimodule :=
  (m.left.map.prepend S.east.bimodule).trans <|
    (Morita.barAssociator S.east.bimodule F.bimodule T.west.bimodule).toDerivedMap.trans
      (m.right.map.append T.west.bimodule)

lemma pairingMap_apply {a : I} (x : S.east.bimodule.cohomology () a)
    (y : S.west.bimodule.cohomology a ()) (z : T.west.bimodule.cohomology (f a) ())
    (hy : m.left.map.cohomMap y = F.mark a ⋈ z) :
    m.pairingMap.cohomMap (x ⋈ y) = m.right.map.cohomMap (x ⋈ F.mark a) ⋈ z := by
  rw [pairingMap, Morita.Zigzag.trans_cohomMap, Morita.Zigzag.trans_cohomMap,
      Morita.Zigzag.prepend_barPairing, hy, Morita.Zigzag.toDerivedMap_cohomMap,
    Morita.barAssociator_pair, Morita.Zigzag.append_barPairing]

lemma map_right {a b : I} (x : S.east.bimodule.cohomology () a) (y : A.cohomHom b a) :
    m.right.map.cohomMap ((x ◁ y) ⋈ F.mark b) = m.right.map.cohomMap
      (x ⋈ F.mark a) ◁ F.mapCohomology y := by
  rw [← Morita.Zigzag.rightAction, Morita.barPairing_rightAction, F.lift_mark,
      Morita.barPairing_balance]

lemma map_point : m.right.map.cohomMap (S.east.point ⋈ F.mark i) = T.east.point := m.right.map_point

def classMap : ClassMap S T where
  map := m.pairingMap.cohomMap
  map_vacuum := by
    unfold MarkedPairing.vacuum
    rw [m.pairingMap_apply _ _ T.west.point m.left.map_point, map_point]
  map_marked := by
    unfold MarkedPairing.marked
    rw [m.pairingMap_apply _ _ T.west.point m.left.map_point, map_right, map_point, m.map_trace]

end Geometry.ExoticSphere.Detection.PairingTransport

def Geometry.ExoticSphere.Detection.ClassMap.change {n n' : Morita.PointedRightModule A i}
    {k k' : Morita.PointedLeftModule A i}
    (pin : Morita.DegreeZeroClass A i) (p : Morita.PointedMap n n') (q : Morita.PointedMap k k') :
    Geometry.ExoticSphere.Detection.ClassMap (A := A) (B := A) ⟨n, k, pin⟩ ⟨n', k', pin⟩ where
  map := ((p.map.append k.bimodule).trans (q.map.prepend n'.bimodule)).cohomMap
  map_vacuum := by
    dsimp only [Geometry.ExoticSphere.Detection.MarkedPairing.vacuum,
        Geometry.ExoticSphere.Detection.MarkedPairing.total,
        Geometry.ExoticSphere.Detection.MarkedPairing.bimodule]
    rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.append_barPairing,
        Morita.Zigzag.prepend_barPairing, p.map_point, q.map_point]
  map_marked := by
    dsimp only [Geometry.ExoticSphere.Detection.MarkedPairing.marked,
        Geometry.ExoticSphere.Detection.MarkedPairing.total,
        Geometry.ExoticSphere.Detection.MarkedPairing.bimodule]
    rw [Morita.Zigzag.trans_cohomMap, Morita.Zigzag.append_barPairing,
        Morita.Zigzag.prepend_barPairing, Morita.Zigzag.rightAction, p.map_point, q.map_point]

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i : I} {j : J}

def Survives (n : Morita.PointedRightModule A i) := n.bimodule.VanishesBelow 0 ∧ n.point ≠ 0

namespace MarkedPairing
variable (S : MarkedPairing A i)

def Separates (z : ℂ) := S.marked - z • S.vacuum ≠ 0

theorem separates_of_invertible (v : Survives S.east) (p : S.west.CofiberBound 0)
    {z : ℂ} (u : Morita.IsInvertible (S.trace.val - z • A.one i)) :
    S.Separates z := by
  intro e
  have gr : Morita.Homogeneous 0 (S.east.point ◁ (S.trace.val - z • A.one i)) :=
    zero_add (0 : Degree) ▸ S.east.point_degree.rightAction (S.trace.degree.sub ((A.one_degree _).smul _))
  have h : S.east.point ◁ (S.trace.val - z • A.one i) = 0 := by
    apply (p.zero v.1).inj le_rfl gr
    rw [map_sub, map_smul, Morita.rightAction_one, map_sub, map_smul]
    exact e
  obtain ⟨w, r, _⟩ := u
  apply v.2
  rw [← Morita.rightAction_one S.east.point, ← r, ← Morita.rightAction_assoc, h, map_zero,
      LinearMap.zero_apply]

end MarkedPairing

theorem ClassMap.reflects_separation {S : MarkedPairing A i} {T : MarkedPairing B j}
    (p : ClassMap S T) {z : ℂ} (d : T.Separates z) : S.Separates z :=
  fun h => d (by rw [← p.map_marked, ← p.map_vacuum, ← map_smul, ← map_sub, h, map_zero])

end Detection

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

/-! ## Systems with the 8 and 11 torus marks -/

open OAI.Geometry.ExoticSphere.Incidence

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {i : I}
  {f : I → J}

structure Geometry.ExoticSphere.Detection.Traces (A : Morita.IndexedCategory I) (i : I) where
  slot : Slot → Morita.DegreeZeroClass A i
  seam : Seam → Morita.DegreeZeroClass A i

abbrev CategoryTheory.BigradedDG.Morita.DegreeZeroClass.toEnd (p : Morita.DegreeZeroClass A i) :=
  Morita.toEnd p.val

namespace Geometry.ExoticSphere.Detection.Traces
variable (T : Traces A i)

abbrev markedPairing (n : Morita.PointedRightModule A i) (k : Morita.PointedLeftModule A i) :
    MarkedPairing A i :=
  ⟨n, k, T.slot 10⟩

def seamProduct : Morita.CohomologyEnd A i := OrderedProduct.word seams (fun j => (T.seam j).toEnd)

def slotProduct : Morita.CohomologyEnd A i := OrderedProduct.word slots (fun j => (T.slot j).toEnd)

def EastRelation (n : Morita.PointedRightModule A i) : Prop :=
  n.point ◁ T.seamProduct.val = n.point ◁ T.slotProduct.val

def WestRelation (k : Morita.PointedLeftModule A i) : Prop :=
  T.seamProduct.val ▷ k.point = T.slotProduct.val ▷ k.point

end Geometry.ExoticSphere.Detection.Traces

structure Geometry.ExoticSphere.Detection.PreservesTraces (F : Morita.QuasiFunctor A B f)
    (T : Geometry.ExoticSphere.Detection.Traces A i) (U : Geometry.ExoticSphere.Detection.Traces B
      (f i)) :
    Prop where
  slot (j) : F.mapCohomology (T.slot j).val = (U.slot j).val
  seam (j) : F.mapCohomology (T.seam j).val = (U.seam j).val

namespace Geometry.ExoticSphere.Detection.PreservesTraces
variable {F : Morita.QuasiFunctor A B f} {T : Traces A i} {U : Traces B (f i)}
variable {n : Morita.PointedRightModule A i} {k : Morita.PointedLeftModule A i}
  {n' : Morita.PointedRightModule B (f i)} {k' : Morita.PointedLeftModule B (f i)}

variable (h : PreservesTraces F T U)
include h

lemma seamProduct : F.mapCohomology T.seamProduct.val = U.seamProduct.val := by
  change F.onEnd i T.seamProduct = U.seamProduct
  unfold Traces.seamProduct
  rw [OrderedProduct.word_map]
  exact OrderedProduct.word_congr _ (fun j _ => h.seam j)

lemma slotProduct : F.mapCohomology T.slotProduct.val = U.slotProduct.val := by
  change F.onEnd i T.slotProduct = U.slotProduct
  unfold Traces.slotProduct
  rw [OrderedProduct.word_map]
  exact OrderedProduct.word_congr _ (fun j _ => h.slot j)

lemma east (p : Morita.PointedMap (n.comp (F.pointedAt i)) n') (east : T.EastRelation n) :
    U.EastRelation n' := by
  have m : p.map.cohomMap (n.point ⋈ F.mark i) = n'.point := p.map_point
  unfold Traces.EastRelation
  rw [← m, ← h.seamProduct, ← h.slotProduct,
    ← Morita.Zigzag.rightAction, ← Morita.Zigzag.rightAction, Morita.barPairing_rightAction, Morita.barPairing_rightAction, F.lift_mark, F.lift_mark,
    ← Morita.barPairing_balance, ← Morita.barPairing_balance, east]

lemma west (p : Morita.PointedMap k ((F.pointedAt i).comp k')) (west : T.WestRelation k) :
    U.WestRelation k' := by
  have m : p.map.cohomMap k.point = F.mark i ⋈ k'.point := p.map_point
  have s (x : A.cohomHom i i) :
      F.mark i ⋈ (F.mapCohomology x ▷ k'.point) = p.map.cohomMap (x ▷ k.point) := by
    rw [← Morita.barPairing_balance, F.lift_mark, Morita.Zigzag.leftAction, m,
        Morita.barPairing_leftAction]
  unfold Traces.WestRelation
  apply (F.barPairing_bij _ _ _).injective
  dsimp only
  rw [← h.seamProduct, ← h.slotProduct, s, s, west]

end Geometry.ExoticSphere.Detection.PreservesTraces

end

end OAI
