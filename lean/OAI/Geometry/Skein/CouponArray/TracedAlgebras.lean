import OAI.Geometry.Skein.CouponArray.BarAlgebra
import OAI.Geometry.Skein.SpatialAlgebra.CohomologicalTrace

/-!
A trace records the effect of bar operations on cohomology. Comparison on test bars determines which
algebras are recognized.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SpatialAlgebra OAI.CategoryTheory.DG CylinderMovie _root_.CategoryTheory Category
  MonoidalCategory

variable {v : ArrayAction} {A : CylinderAlgebra .bare} {o : PrismExtension A}

def PreservesBarTrace (X : BarAlgebra v) (E : Trace o X.toEnhancedFamily) : Prop :=
  ∀ {P a b} {f : BarFamily P a b} {x y} (e : v.Acts f x y) (j : Cell b)
    (s : x.Cast) {i : Cell a} (p : i ∈ (v.induce e j).used),
    ((X.barAction e j).specialize s (i := i) (by rw [X.scope]; rwa [v.used] at p)).cohomology ≫
        E.link (y.edgeColor j) =
      E.link (x.edgeColor i) ≫ o.unary ((v.induce e j).partialApply s p).out

structure TracedAlgebra (v : ArrayAction) (o : PrismExtension A) where
  image : BarAlgebra v
  trace : Trace o image.toEnhancedFamily
  preservesBarTrace : PreservesBarTrace image trace

abbrev TestBars := ∀ {a b}, BarFamily Topology.Prism.unit a b → Prop

structure TestIso (t : TestBars) (X Y : TracedAlgebra v o) where
  app (c : EdgeColor Topology.Prism.unit) : X.image.cat c ⟶ Y.image.cat c
  «over» (c : EdgeColor Topology.Prism.unit) : (app c).cohomology ≫ Y.trace.link c = X.trace.link c
  barAction_sq {a b} {f : BarFamily Topology.Prism.unit a b} {x y} (h : t f)
    (e : v.Acts f x y) (j : Cell b) :
    (X.image.barAction e j).CommSquare (Y.image.barAction e j) (fun i => app (x.edgeColor i)) (app (y.edgeColor j))

attribute [reassoc] TestIso.over

def PreservesTrace (X Y : TracedAlgebra v o) (f : X.image ⟶ Y.image) : Prop :=
  X.trace.PreservedBy Y.trace f.lower

structure Recognizable (t : TestBars) (X : TracedAlgebra v o) : Prop where
  rigid (n : TestIso t X X) (c : EdgeColor Topology.Prism.unit) : n.app c = 𝟙 _
  extends_to (Y : TracedAlgebra v o) : TestIso t X Y → ∃ f, PreservesTrace X Y f

section
variable {t : TestBars} {X Y Z : TracedAlgebra v o}

namespace PreservesTrace

lemma comp {f : X.image ⟶ Y.image} {g : Y.image ⟶ Z.image}
    (h : PreservesTrace X Y f) (k : PreservesTrace Y Z g) :
    PreservesTrace X Z (f ≫ g) := Trace.PreservedBy.comp h k

lemma iso {f : X.image ⟶ Y.image} (h : PreservesTrace X Y f) : IsIso f := by
  have : IsIso f.lower := Trace.PreservedBy.iso h
  exact f.isIso (fun c => inferInstanceAs (IsIso (f.lower.app c)))

def testIso (t : TestBars) {f : X.image ⟶ Y.image} (h : PreservesTrace X Y f) :
    TestIso t X Y := {
  app c := f.app c
  «over» c := Trace.PreservedBy.sq h c
  barAction_sq _ e j := f.barAction_sq e j
}

end PreservesTrace

namespace TestIso

lemma ext {m n : TestIso t X Y} (e : ∀ c, m.app c = n.app c) : m = n := by
  cases m; cases n; congr; exact funext e

lemma obj (n : TestIso t X Y) (c : EdgeColor Topology.Prism.unit) (x : ObjectFamily c) :
    (n.app c).obj x = x :=
  ObjectFamily.out.injective (congrArg (fun f => f.obj x) (n.over c))

instance (n : TestIso t X Y) (c : EdgeColor Topology.Prism.unit) : IsIso (n.app c) := by
  have d : MarkedDG.DKEquivalence (n.app c) := by
    apply (MarkedDG.cohomology_dk_iff _).mp
    apply (CohomologyCat.dk_of_iso (Y.trace.link c)).of_comp_left
    erw [n.over]
    exact CohomologyCat.dk_of_iso _
  apply d.qff.isIso
  rw [show (n.app c).obj = id from funext (n.obj c)]
  exact Function.bijective_id

def seq (m : TestIso t X Y) (n : TestIso t Y Z) : TestIso t X Z where
  app c := m.app c ≫ n.app c
  «over» c := by erw [MarkedDG.comp_cohomology,assoc,n.over,m.over]
  barAction_sq h e j := (m.barAction_sq h e j).comp (n.barAction_sq h e j)

def symm (m : TestIso t X Y) : TestIso t Y X where
  app c := inv (m.app c)
  «over» c := by
    erw [← m.over, ← assoc, ← MarkedDG.comp_cohomology, IsIso.inv_hom_id, MarkedDG.id_cohomology,
        id_comp]
  barAction_sq h e j := (m.barAction_sq h e j).inv

end TestIso

namespace Recognizable

lemma testIso (r : Recognizable t X) (m n : TestIso t X Y) : m = n := by
  apply TestIso.ext
  intro c
  rw [← cancel_mono (inv (n.app c)), IsIso.hom_inv_id]
  exact r.rigid (m.seq n.symm) c

lemma unique (r : Recognizable t X) {f g : X.image ⟶ Y.image}
    (h : PreservesTrace X Y f) (k : PreservesTrace X Y g) : f = g := by
  have d := r.testIso (h.testIso t) (k.testIso t)
  have vertex (c : EdgeColor Topology.Prism.unit) : f.app c = g.app c :=
    congrArg (fun n => n.app c) d
  apply BarAlgebra.Hom.ext
  intro P c
  let i := Topology.Prism.const Topology.Prism.unit P.point
  apply (Y.trace.dk_pull c i).qff.cancel
  · intro x; rw [f.obj, g.obj]
  rw [← f.natural, ← g.natural, vertex]

lemma trivial (r : Recognizable t X) (m : TestIso t X Y) (n : TestIso t Y Y)
    (c : EdgeColor Topology.Prism.unit) :
    n.app c = 𝟙 _ := by
  rw [← cancel_epi (m.app c), comp_id]
  exact congrArg (fun z => z.app c) (r.testIso (m.seq n) m)

end Recognizable
end

variable {X Y : BarAlgebra v} {E : Trace o X.toEnhancedFamily} {D : Trace o Y.toEnhancedFamily}

lemma preservesBarTrace_iff (f : X ⟶ Y) (h : E.PreservedBy D f.lower) :
    PreservesBarTrace X E ↔ PreservesBarTrace Y D := by
  have : IsIso f.lower := h.iso
  unfold PreservesBarTrace
  apply forall_congr' fun P => forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun g => forall_congr' fun x => forall_congr' fun y =>
    forall_congr' fun e => forall_congr' fun j => forall_congr' fun s =>
    forall_congr' fun i => forall_congr' fun p => ?_
  have ep : IsIso (f.lower.app (x.edgeColor i)).cohomology :=
    inferInstanceAs (IsIso (MarkedDG.cohomology.map (f.lower.app (x.edgeColor i))))
  have d := (f.barAction_sq e j).specialize s (i := i) (by rw [X.scope]; rwa [v.used] at p)
  rw [show (fun k => (f.app (x.edgeColor k)).obj (s k)) = s from funext (fun k => f.obj ..)] at d
  erw [← h.sq (y.edgeColor j), ← h.sq (x.edgeColor i), ← assoc, ← MarkedDG.comp_cohomology,
    d, MarkedDG.comp_cohomology, assoc, assoc, cancel_epi]

end

end OAI.Geometry.Skein.CouponArray
