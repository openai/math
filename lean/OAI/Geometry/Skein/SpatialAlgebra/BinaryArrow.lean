import OAI.Geometry.Skein.SpatialAlgebra.Restriction

/-!
A two-input spatial operation gives an arrow from the ordered pair of input colors.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle CylinderMovie Set Function
open Index

variable {h : PhaseMode} {P : Topology.Prism} {U : Signatures h} {T : Decorations U}
variable {ι : Type} {a : ι → Color T P} {b : Bool → Color T P} {c : Color T P}

abbrev OperationFamily.total [Finite ι] (w : OperationFamily a c) :=
  w.operation a id injective_id

lemma OperationFamily.used_total [Finite ι] (w : OperationFamily a c) :
    w.total.used = univ := (w.used_operation ..).trans range_id

lemma OperationFamily.leg_total [Finite ι] (w : OperationFamily a c) (p : P) (i : ι) :
    w.total.leg p (i := i) (w.used_total.symm ▸ mem_univ _) = w.leg p i :=
  w.leg_operation ..

def binaryArrow (b : Bool → Color T P) : Index T :=
  atCell ⟨2, fun i => b (i == 1)⟩

namespace BinaryArrow

def lhs (b : Bool → Color T P) : binaryArrow b ⟶ singleton (b false) :=
  projectComponent (binaryArrow b) (0 : Fin 2)

def rhs (b : Bool → Color T P) : binaryArrow b ⟶ singleton (b true) :=
  projectComponent (binaryArrow b) (1 : Fin 2)

lemma cuts (b : Bool → Color T P) : Cuts (lhs b) (rhs b) := by
  refine ⟨projects_projectComponent .., projects_projectComponent .., ?_⟩
  unfold lhs rhs
  rw [hasField_projectComponent, hasField_projectComponent]
  change ({1} : Set (Fin 2)) = {0}ᶜ
  ext i
  fin_cases i <;> simp

def inputVar (b : Bool → Color T P) :
    (i : Bool) → Operation (binaryArrow b).colors (b i) :=
  both (Operation.var _ (0 : Fin 2)) (Operation.var _ (1 : Fin 2))

lemma disjointUses (b : Bool → Color T P) : DisjointUses (inputVar b) := by
  rintro (_|_) (_|_) j h k
  · rfl
  · exact absurd ((mem_singleton_iff.mp h).symm.trans (mem_singleton_iff.mp k)) (show (0 : Fin 2) ≠
        1 by decide)
  · exact absurd ((mem_singleton_iff.mp k).symm.trans (mem_singleton_iff.mp h)) (show (0 : Fin 2) ≠
        1 by decide)
  · rfl

def binaryOp (w : OperationFamily b c) : Operation (binaryArrow b).colors c :=
  w.total.sub (inputVar b) (BinaryArrow.disjointUses b)

lemma used (w : OperationFamily b c) : (binaryOp w).used = univ := by
  unfold binaryOp
  rw [Operation.used_sub]
  refine eq_univ_of_forall fun (i : Fin 2) => ?_
  fin_cases i
  · exact ⟨false, w.used_total.symm ▸ mem_univ _, rfl⟩
  · exact ⟨true, w.used_total.symm ▸ mem_univ _, rfl⟩

def arrow (w : OperationFamily b c) : binaryArrow b ⟶ singleton c :=
  intoSingleton _ (𝟙 P) (binaryOp w)

lemma active (w : OperationFamily b c) :
    Active (arrow w) :=
  active_intoSingleton _ _ _ (used w)

lemma actOnObjects_arrow (w : OperationFamily b c) (n : ObjectTuple (binaryArrow b)) :
    actOnObjects (arrow w) n =
      (w.evaluate (both (n (0 : Fin 2)) (n (1 : Fin 2)))).singleton := by
  funext i
  let vals (k : Bool) := (inputVar b k).evaluate n
  have e : vals = both (n (0 : Fin 2)) (n (1 : Fin 2)) :=
    funext (both rfl rfl)
  rw [←e]
  rfl

end BinaryArrow

namespace ForgetfulDomain

variable (s : ForgetfulDomain U)

lemma map_projectComponent (x : Index T) (i : x.Pos) :
    (s.syntaxMap T).totalMap.map (projectComponent x i) =
      projectComponent ((s.syntaxMap T).totalMap.obj x) i :=
  Index.ext rfl fun _ => s.var x.colors i

lemma total [Finite ι] (w : OperationFamily a c) :
    s.operation w.total = (s.operationFamily w).total := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg ((s.operationFamily w).op p).insertRaw (funext fun i =>
      e i (w.used_total.symm ▸ mem_univ _) ((s.operationFamily w).used_total.symm ▸ mem_univ _))
  · intro p _ _ e
    apply DecoratedTangle.unphased_ext
    rw [Insertion.underlying_insert, Insertion.underlying_insert]
    exact congrArg ((s.operationFamily w).op p).insertRaw (funext fun i =>
      congrArg DecoratedTangle.tangle (e i (w.used_total.symm ▸ mem_univ _) ((s.operationFamily w).used_total.symm ▸ mem_univ _)))
  · intro p i _ _
    rw [OperationFamily.leg_total]
    exact congrArg s.leg (w.leg_total ..)

open BinaryArrow

lemma pin (b : Bool → Color T P) (i : Bool) :
    s.operation (inputVar b i) = inputVar (s.color ∘ b) i := by
  cases i <;> exact s.var (binaryArrow b).colors _

lemma chord (w : OperationFamily b c) :
    s.operation (binaryOp w) = binaryOp (s.operationFamily w) := by
  unfold BinaryArrow.binaryOp
  rw [s.sub, s.total]
  simp only [s.pin]

lemma map_arrow (w : OperationFamily b c) :
    (s.syntaxMap T).totalMap.map (arrow w) = arrow (s.operationFamily w) :=
  Index.ext rfl fun _ => s.chord w

end ForgetfulDomain

namespace BinaryArrow

variable {b : Bool → Color (allSignatures h) P} {c : Color (allSignatures h) P}

lemma dim_lhs (b : Bool → Color (allSignatures h) P) :
    (dim h).map (lhs b) = lhs (Color.dim ∘ b) :=
  ForgetfulDomain.map_projectComponent ..

lemma dim_rhs (b : Bool → Color (allSignatures h) P) :
    (dim h).map (rhs b) = rhs (Color.dim ∘ b) :=
  ForgetfulDomain.map_projectComponent ..

lemma dim_arrow (w : OperationFamily b c) :
    (dim h).map (arrow w) = arrow ((ForgetfulDomain.all _).operationFamily w) :=
  ForgetfulDomain.map_arrow ..

end BinaryArrow

namespace DecorationMap

variable {T' : Decorations U} (s : DecorationMap T T')

lemma map_projectComponent (x : Index T) (i : x.Pos) :
    s.change.map (projectComponent x i) =
      projectComponent (s.change.obj x) i :=
  Index.ext rfl fun _ => s.var x.colors i

lemma total [Finite ι] (w : OperationFamily a c) :
    s.operation w.total = (s.operationFamily w).total := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg ((s.operationFamily w).op p).insertRaw (funext fun i =>
      e i (w.used_total.symm ▸ mem_univ _) ((s.operationFamily w).used_total.symm ▸ mem_univ _))
  · intro p _ _ e
    exact congrArg ((s.operationFamily w).op p).insert (funext fun i =>
      e i (w.used_total.symm ▸ mem_univ _) ((s.operationFamily w).used_total.symm ▸ mem_univ _))
  · intro p i _ _
    rw [OperationFamily.leg_total]
    exact congrArg s.leg (w.leg_total ..)

end DecorationMap

namespace Shade

variable {a : ι → Color (allSignatures h) P} {b : Bool → Color (allSignatures h) P}
  {c : Color (allSignatures h) P}

lemma map_projectComponent (x : Index (allSignatures h)) (i : x.Pos) :
    (minus h).map (projectComponent x i) =
      projectComponent ((minus h).obj x) i :=
  Index.ext rfl fun _ => Operation.minus_var x.colors i

lemma total [Finite ι] (w : OperationFamily a c) :
    Operation.minus w.total = w.minus.total := by
  refine Operation.ext rfl ?_ ?_ ?_
  · intro p _ _ e
    exact congrArg (w.minus.op p).insertRaw (funext fun i =>
      e i (w.used_total.symm ▸ mem_univ _) (w.minus.used_total.symm ▸ mem_univ _))
  · intro p _ _ e
    exact congrArg (w.minus.op p).insert (funext fun i =>
      e i (w.used_total.symm ▸ mem_univ _) (w.minus.used_total.symm ▸ mem_univ _))
  · intro p i _ _
    rw [OperationFamily.leg_total]
    exact congrArg Leg.minus (w.leg_total ..)

open BinaryArrow

lemma pin (b : Bool → Color (allSignatures h) P) (i : Bool) :
    Operation.minus (inputVar b i) = inputVar (Color.minus ∘ b) i := by
  cases i <;> exact Operation.minus_var (binaryArrow b).colors _

lemma chord (w : OperationFamily b c) :
    Operation.minus (binaryOp w) = binaryOp w.minus := by
  unfold BinaryArrow.binaryOp
  rw [Operation.minus_sub, total]
  simp only [Shade.pin]
  rfl

lemma map_arrow (w : OperationFamily b c) :
    (minus h).map (arrow w) = arrow w.minus :=
  Index.ext rfl fun _ => Shade.chord w

end Shade

end

end OAI.Geometry.Skein.SpatialAlgebra
