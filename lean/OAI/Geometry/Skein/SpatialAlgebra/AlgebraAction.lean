import OAI.CategoryTheory.DG.Specialization
import OAI.Geometry.Skein.SpatialAlgebra.EnhancedFamilies
import OAI.Geometry.Skein.SpatialAlgebra.UnaryTests

/-!
A spatial algebra acts on enhanced categories with fixed labels. Supplying the remaining inputs
recovers its unary action.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

open PhasedTangle (InputPartition)

structure Algebra (T : Decorations U) extends EnhancedFamily T where
  action {P : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P} :
    OperationFamily u c → Multimap (fun i => (dg (u i)).indexed) (dg c).indexed
  action_obj {P : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P}
    (m : OperationFamily u c) (x : ∀ i, ObjectFamily (u i)) :
    (action m).obj x = m.evaluate x
  action_unit {P : Topology.Prism} {I : Type} [Finite I] [Subsingleton I]
    (u : I → Color T P) (i : I) :
    action (.unit u i) = .var _ i
  action_subst {P : Topology.Prism} {I K : Type} [Finite I] [Finite K]
    {u : I → Color T P} {c : Color T P}
    {L : I → Type} [∀ i, Finite (L i)] {r : ∀ i, L i → K}
    (m : OperationFamily u c) (v : K → Color T P) (hr : InputPartition r)
    (w : ∀ i, OperationFamily (fun j => v (r i j)) (u i)) :
    action (m.subst v hr w) = (action m).subst r (fun i => action (w i)) hr
  action_pull {P Q : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P}
    (m : OperationFamily u c) (r : Q ⟶ P) :
    (action m).CommSquare (action (m.pull r)) (fun i => pull (u i) r) (pull c r)

namespace Algebra

variable {A B D : SpatialAlgebra.Algebra T}

structure Hom (A B : SpatialAlgebra.Algebra
      T) extends EnhancedFamily.Hom A.toEnhancedFamily B.toEnhancedFamily where
  action_sq {P : Topology.Prism} {I : Type} [Finite I] {u : I → Color T P} {c : Color T P}
    (m : OperationFamily u c) :
    (A.action m).CommSquare (B.action m) (fun i => app (u i)) (app c)

lemma Hom.ext {f g : Hom A B}
    (e : ∀ {P : Topology.Prism} (c : Color T P), f.app c = g.app c) : f = g := by
  cases f; cases g
  congr
  exact EnhancedFamily.Hom.ext e

abbrev Hom.lower (f : Hom A B) : A.toEnhancedFamily ⟶ B.toEnhancedFamily := f.toHom

instance : Category (SpatialAlgebra.Algebra T) where
  Hom := Hom
  id A := ⟨𝟙 A.toEnhancedFamily, fun m => .id (A.action m)⟩
  comp f g := ⟨f.lower ≫ g.lower, fun m => (f.action_sq m).comp (g.action_sq m)⟩
  id_comp _ := Hom.ext (fun _ => id_comp _)
  comp_id _ := Hom.ext (fun _ => comp_id _)
  assoc _ _ _ := Hom.ext (fun _ => assoc ..)

def base (T : Decorations U) : SpatialAlgebra.Algebra T ⥤ EnhancedFamily T where
  obj := toEnhancedFamily
  map f := f.toHom

instance (f : A ⟶ B) [IsIso f] (c : Color T P) : IsIso (f.app c) :=
  inferInstanceAs (IsIso (((base T).map f).app c))

end Algebra

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

namespace Algebra

open scoped OAI.CategoryTheory.DG.Multimap

variable {A B : SpatialAlgebra.Algebra T} {I K : Type} [Finite I] [Finite K]
  {u : I → Color T P} {v : K → Color T P} {F : LaxLabels.{w} MarkedDG}

section
variable (A)

abbrev tensorInputs (u : I → Color T P) : IndexedTensor (fun i => A.cat (u i)) :=
  .choose _

/-- Action on notes (slots may be unused). -/
def partialAction (n : Operation u c) : SupportedMap (A.tensorInputs u).diagram (A.cat c) :=
  (A.action n.operationFamily).localize _ Subtype.val_injective

lemma partialAction_eval (n : Operation u c) (a : F.Input (A.tensorInputs u).diagram) :
    (A.partialAction n).eval a = (A.action n.operationFamily).eval F
      (fun i => ((A.tensorInputs u).var i.val).eval a) :=
  Multimap.localize_eval ..

lemma partialAction_toArrow (n : Operation u c) (F : LaxLabels.{w} MarkedDG)
    (x : ∀ i, F.obj (A.cat (u i))) :
    (A.partialAction n).evalLabels F x = (A.action n.operationFamily).eval F (fun i => x i) := by
  simp [SupportedMap.evalLabels, partialAction_eval]

lemma partialAction_evaluate (n : Operation u c) (x : ∀ i, ObjectFamily (u i)) :
    (A.partialAction n).evalLabels MarkedDG.objectLabels x = n.evaluate x := by
  rw [partialAction_toArrow]
  exact A.action_obj n.operationFamily _

@[scoped simp] lemma partialAction_scope (n : Operation u c) :
    (A.partialAction n).support = n.used := by
  rw [partialAction, Multimap.localize_support]
  exact Subtype.range_coe

lemma partialAction_pull (n : Operation u c) (r : Q ⟶ P) :
    (A.partialAction n).CommSquare (A.partialAction (n.pull r)) (fun i => A.pull (u i) r)
      (A.pull c r) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F x
  rw [partialAction_toArrow, partialAction_toArrow]
  exact (A.action_pull n.operationFamily r).eval F _

omit [Finite I] in
lemma partialAction_disjointUses (w : ∀ i, Operation v (u i)) (h : DisjointUses w) :
    SupportedMap.DisjointSupports (fun i => A.partialAction (w i)) := by
  intro i j hij
  rw [partialAction_scope, partialAction_scope, Set.disjoint_left]
  exact fun _ p q => hij (h p q)

@[scoped simp] lemma partialAction_var (u : I → Color T P) (i : I) :
    A.partialAction (.var u i) = (A.tensorInputs u).var i := by
  apply SupportedMap.ext_eval
  intro F a
  rw [partialAction_eval]
  unfold Operation.var
  simp only [action_unit, Multimap.var_eval]

lemma partialAction_useOperations (m : OperationFamily u c) (w : ∀ i, Operation v (u i))
    (h : DisjointUses w) :
    A.partialAction (m.useOperations w h) = (A.action m).substituteSupported _
      (A.partialAction_disjointUses w h) := by
  apply SupportedMap.ext_eval
  intro F a
  rw [partialAction_eval, Multimap.substituteSupported_eval]
  unfold OperationFamily.useOperations
  simp only [action_subst, Multimap.subst_eval, partialAction_eval]

lemma partialAction_sub (n : Operation u c) (w : ∀ i, Operation v (u i)) (h : DisjointUses w) :
    A.partialAction (n.sub w h) =
      (A.tensorInputs u).substitute (fun i => A.partialAction (w i))
        (A.partialAction_disjointUses w h) (A.partialAction n) := by
  apply SupportedMap.ext_eval
  intro F a
  rw [Operation.sub, Operation.part, partialAction_useOperations, Multimap.substituteSupported_eval,
      IndexedTensor.substitute_eval, partialAction_eval]
  simp

lemma partialAction_operation (v : K → Color T P) (r : I → K) (hr : Function.Injective r)
    (m : OperationFamily (fun i => v (r i)) c) :
    A.partialAction (m.operation v r hr) = (A.action m).localize r hr := by
  apply SupportedMap.ext_eval
  intro F a
  simp [OperationFamily.operation, partialAction_useOperations]

/-- Unary action. -/
def unary (s : Unary a b) : A.cat a ⟶ A.cat b :=
  (A.action s).unary

lemma unary_obj (s : Unary a b) (x : ObjectFamily a) : (A.unary s).obj x = s.apply x := by
  rw [Algebra.unary, Multimap.unary_obj, action_obj]; rfl

@[reassoc] lemma unary_pull (s : Unary a b) (r : Q ⟶ P) :
    A.unary s ≫ A.pull b r = A.pull a r ≫ A.unary (s.pull r) :=
  (A.action_pull s r).unary

@[reassoc] lemma unary_id (a : Color T P) : A.unary (.id a) = 𝟙 _ := by
  apply Multimap.atom_ext
  intro F x
  simp [Algebra.unary, Unary.id, action_unit]

@[reassoc] lemma unary_seq (s : Unary a b) (t : Unary b c) :
    A.unary (s.seq t) = A.unary s ≫ A.unary t := by
  apply Multimap.atom_ext
  intro F x
  simp [Algebra.unary, Unary.seq, action_subst]

lemma partialAction_atInput (u : I → Color T P) (i : I) (s : Unary (u i) c) :
    A.partialAction (s.atInput u i) = ((A.tensorInputs u).var i).post (A.unary s) := by
  apply SupportedMap.ext_eval
  intro F a
  simp [Unary.atInput, partialAction_operation, Algebra.unary]

variable {d : Bool → Color T P}

/-- Binary action. -/
def binaryAction (m : OperationFamily d c) :
    A.cat (d false) ⊗ A.cat (d true) ⟶ A.cat c :=
  (A.action m).binary

end

namespace Hom

lemma partialAction_sq (f : A ⟶ B) (n : Operation u c) :
    (A.partialAction n).CommSquare (B.partialAction n) (fun i => f.app (u i)) (f.app c) := by
  apply SupportedMap.CommSquare.of_evalLabels
  intro F x
  rw [partialAction_toArrow, partialAction_toArrow]
  exact (f.action_sq n.operationFamily).eval F _

end Hom
end Algebra

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open PhasedTangle EnhancedSewing Set Function OAI.CategoryTheory.DG

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q : Topology.Prism}
variable {I J K : Type} {u : I → Color T P} {c : Color T P} {v : J → Color T P}

namespace Algebra

variable (A : SpatialAlgebra.Algebra T)

lemma partialAction_null [Finite I] (u : I → Color T P) (n : ObjectFamily c) :
    A.partialAction (Operation.null u n) = SupportedMap.constObj _ n := by
  apply SupportedMap.ext_evalLabels
  intro F x
  rw [partialAction_toArrow, SupportedMap.constObj_evalLabels]
  let z := (Operation.null u n).operationFamily
  let y : ∀ i : (Operation.null u n).used, ObjectFamily (u i) :=
    fun i => (show False from i.prop).elim
  have d : (A.action z).supportedMap.evalLabels MarkedDG.objectLabels y = n :=
    A.action_obj z y
  refine Eq.trans ?_ (congrArg F.labelOfObj d)
  rw [← SupportedMap.evalLabels_constObj]
  exact congrArg ((A.action z).eval F) (funext (fun i => (show False from i.prop).elim))

lemma partialAction_variableSpecialization (x : ∀ i, ObjectFamily (u i)) (i k : I) :
    A.partialAction (variableSpecialization x i k) = SupportedMap.slotInput
      (u := fun i => A.cat (u i)) x i k := by
  obtain rfl|ne := eq_or_ne k i
  · rw [variableSpecialization_self, partialAction_var, SupportedMap.slotInput_self]
  · rw [variableSpecialization_of_ne _ ne, partialAction_null, SupportedMap.slotInput_of_ne _ ne]

variable [Finite I]

lemma partialAction_partialOperation (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) (i : I) :
    A.partialAction (z.partialOperation x i) = (A.partialAction z).withSlot x i := by
  rw [Operation.partialOperation, partialAction_sub, SupportedMap.withSlot]
  apply SupportedMap.ext_evalLabels
  intro F t
  rw [SupportedMap.sub_evalLabels, SupportedMap.sub_evalLabels]
  simp only [A.partialAction_variableSpecialization]

lemma unary_partialApply (z : Operation u c) (x : ∀ i, ObjectFamily (u i)) {i : I}
    (m : i ∈ z.used) :
    A.unary (z.partialApply x m) = (A.partialAction z).specialize x
      ((A.partialAction_scope z).symm ▸ m) := by
  apply Multimap.atom_ext
  intro F t
  rw [SupportedMap.specialize, Multimap.unary_eval, Multimap.ofSupportedMap_eval]
  change _ = ((A.partialAction z).withSlot x i).evalLabels F (fun _ => t)
  rw [← partialAction_partialOperation, ← z.atInput_partialApply x m, partialAction_atInput,
      SupportedMap.post_evalLabels, SupportedMap.var_evalLabels]

end Algebra

end

end OAI.Geometry.Skein.SpatialAlgebra
