import OAI.Geometry.Skein.GaugeShifts
import OAI.Geometry.Skein.SpatialAlgebra.Envelope

/-!
A placement admits a phase lift precisely when a single object label lifts. Coordinate shifts
transport such lifts.
-/

/-! Placement lift is equivalent to lifting a single name. -/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle OAI.Topology.HermitianLine OAI.CategoryTheory.DG EnhancedSewing
  _root_.CategoryTheory Category

variable {P Q : Topology.Prism}

section
variable {ι : Type} [Finite ι] {u : ι → Color (allSignatures .lifted) P}
  {c : Color (allSignatures .lifted) P}

abbrev operationFamily (z : OperationFamily u c) : OperationFamily (fun i => (u i).dim) c.dim :=
  (ForgetfulDomain.all _).operationFamily z

lemma operationFamily_lift (n : ∀ i, ObjectFamily (u i))
    (z : OperationFamily (fun i => (u i).dim) c.dim)
    (v : ObjectFamily c)
    (e : z.evaluate (fun i => (n i).dim) = v.dim) :
    ∃! w : OperationFamily u c, operationFamily w = z ∧ w.evaluate n = v := by
  obtain ⟨F, ⟨pp, hF⟩, uniq⟩ := z.pp.lift
    (fun p i => (n i).get p)
    (fun i => (n i).pp) v.pp
    (fun p => congrArg (fun a => ObjectFamily.get a p) e)
  refine ⟨plainOperationFamily F pp,
    ⟨OperationFamily.ext (fun p => (hF p).1) rfl, ObjectFamily.ext fun p => (hF p).2⟩,
    fun w hw => ?_⟩
  have hop := uniq w.op ⟨w.pp, fun p =>
    ⟨congrArg (fun z => OperationFamily.op z p) hw.1,
      congrArg (fun a => ObjectFamily.get a p) hw.2⟩⟩
  exact OperationFamily.ext (fun p => congrFun hop p) rfl

abbrev operation (z : Operation u c) : Operation (fun i => (u i).dim) c.dim :=
  (ForgetfulDomain.all _).operation z

lemma operation_lift (n : ∀ i, ObjectFamily (u i))
    (z : Operation (fun i => (u i).dim) c.dim)
    (v : ObjectFamily c)
    (e : z.evaluate (fun i => (n i).dim) = v.dim) :
    ∃! w : Operation u c, operation w = z ∧ w.evaluate n = v := by
  rcases z with ⟨s, z⟩
  obtain ⟨w, ⟨m, h⟩, uniq⟩ := operationFamily_lift (fun i : s => n i) z v e

  refine ⟨⟨s, w⟩, ⟨congrArg (Operation.mk s) m, h⟩, ?_⟩
  rintro ⟨t, w'⟩ ⟨m', h'⟩
  have : t = s := congrArg Operation.used m'
  subst t
  change Operation.mk (b := fun i => (u i).dim) s (operationFamily w') = _ at m'
  exact congrArg (Operation.mk s) (uniq w' ⟨by injection m', h'⟩)

end

section
open Index
variable {x y : Index (allSignatures .lifted)}

abbrev objectTuple (n : ObjectTuple x) : ObjectTuple ((dim .lifted).obj x) :=
  (ForgetfulDomain.all _).objectTuple n

lemma objectTuple_actOnObjects (f : x ⟶ y) (n : ObjectTuple x) :
    objectTuple (actOnObjects f n) = actOnObjects ((dim .lifted).map f) (objectTuple n) :=
  ((ForgetfulDomain.all _).actOnObjects f n).symm

lemma index_lift (n : ObjectTuple x)
    (g : (dim .lifted).obj x ⟶ (dim .lifted).obj y)
    (v : ObjectTuple y)
    (e : actOnObjects g (objectTuple n) = objectTuple v) :
    ∃! f : x ⟶ y, (dim .lifted).map f = g ∧ actOnObjects f n = v := by
  rcases g with ⟨r, g⟩
  choose w hw uq using fun i : y.Pos =>
    operation_lift (u := (x.pull r.unop).colors) (fun j => (n j).pull r.unop)
      (g.term i) (v i) (congrFun e i)
  have apart : DisjointUses w := by
    change DisjointUses (fun i => operation (w i))
    rw [funext fun i => (hw i).1]
    exact g.apart
  refine ⟨event r.unop w apart, ⟨Index.ext rfl (fun i => (hw i).1),
    funext fun i => (hw i).2⟩, ?_⟩
  rintro ⟨_, _⟩ ⟨k, h⟩
  cases k
  exact Index.ext rfl (fun i => uq i _ ⟨rfl, congrFun h i⟩)

end

abbrev GlobalEnvelope (h : PhaseMode) := Envelope (allSignatures h)

abbrev forgetFunctor : GlobalEnvelope .lifted ⥤ GlobalEnvelope .bare :=
  (tight_dim .lifted).activeCat

theorem forgetFunctor_step (x : GlobalEnvelope .lifted) (r : P ⟶ x.cell) :
    forgetFunctor.map (x.step r) = (forgetFunctor.obj x).step r :=
  ActiveCat.Hom.ext (dim_step ..)

variable {x y z : GlobalEnvelope .lifted}

theorem lift_place (n : ObjectTuple x.underlying)
    (g : forgetFunctor.obj x ⟶ forgetFunctor.obj y)
    (v : ObjectTuple y.underlying)
    (e : actOnObjects g.underlying (objectTuple n) = objectTuple v) :
    ∃! f : x ⟶ y, forgetFunctor.map f = g ∧ actOnObjects f.underlying n = v := by
  obtain ⟨f, ⟨k, h⟩, uniq⟩ := index_lift n g.underlying v e
  have a : Active f := by
    apply (Index.active_iff _).mpr
    have : Active ((dim .lifted).map f) := k.symm ▸ g.active
    exact (Index.active_iff _).mp this
  exact ⟨⟨f, a⟩, ⟨ActiveCat.Hom.ext k, h⟩, fun f' hf' =>
    ActiveCat.Hom.ext (uniq f'.underlying ⟨congrArg ActiveCat.Hom.underlying hf'.1, hf'.2⟩)⟩

theorem lift_ext (n : ObjectTuple x.underlying) {f g : x ⟶ y} (h : forgetFunctor.map f =
      forgetFunctor.map g)
    (e : actOnObjects f.underlying n = actOnObjects g.underlying n) :
    f = g :=
  (lift_place n (forgetFunctor.map f) _ (objectTuple_actOnObjects f.underlying n).symm).unique
    ⟨rfl, rfl⟩ ⟨h.symm, e.symm⟩

/-- A bare placement between erased objects is positive iff it admits some lift. -/
def IsLiftable (g : forgetFunctor.obj x ⟶ forgetFunctor.obj y) : Prop :=
  ∃ f : x ⟶ y, forgetFunctor.map f = g

lemma isLiftable_forgetFunctor (f : x ⟶ y) : IsLiftable (forgetFunctor.map f) := ⟨f, rfl⟩

lemma isLiftable_actOnObjects (n : ObjectTuple x.underlying) (g : forgetFunctor.obj x ⟶
      forgetFunctor.obj y) :
    IsLiftable g ↔ ∃ v, objectTuple v = actOnObjects g.underlying (objectTuple n) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, objectTuple_actOnObjects f.underlying n⟩
  · rintro ⟨v, h⟩
    obtain ⟨f, ⟨e, _⟩, _⟩ := lift_place n g v h.symm
    exact ⟨_, e⟩

lemma isLiftable_at (n : ObjectTuple x.underlying) (g : forgetFunctor.obj x ⟶ forgetFunctor.obj y)
    (p : y.cell) :
    IsLiftable g ↔ ∀ i, ((actOnObjects g.underlying (objectTuple n)) i).get p ∈
      PhasePair.lifts ((y.underlying.colors i).signature p) := by
  rw [isLiftable_actOnObjects n]
  constructor
  · rintro ⟨v, h⟩ i
    exact ⟨(v i).get p, congrArg (fun a => ObjectFamily.get a p) (congrFun h i)⟩
  · intro h
    let t := actOnObjects g.underlying (objectTuple n)
    choose a ha using h
    choose w wp h_w _ using (fun i =>
      DecoratedTanglePlot.lift y.cell.cell (y.underlying.colors i).pp (t i).pp p (a i) (ha i))
    exact ⟨fun i => ⟨_, wp i⟩, funext fun i => ObjectFamily.ext (h_w i)⟩

lemma isLiftable_thenStep (n : ObjectTuple x.underlying) (g : forgetFunctor.obj x ⟶
      forgetFunctor.obj y) (r : P ⟶ y.cell) :
    IsLiftable (y := y.pull r) (g ≫ (forgetFunctor.obj y).step r) ↔ IsLiftable g :=
  (isLiftable_at n _ P.point).trans (isLiftable_at n g (r P.point)).symm

lemma IsLiftable.leads (n : ObjectTuple x.underlying) {g : forgetFunctor.obj x ⟶
      forgetFunctor.obj y}
    (p : IsLiftable g) (h : forgetFunctor.obj y ⟶ forgetFunctor.obj z) :
    IsLiftable (g ≫ h) ↔ IsLiftable h := by
  obtain ⟨v, e⟩ := (isLiftable_actOnObjects n g).mp p
  rw [isLiftable_actOnObjects n, isLiftable_actOnObjects v, e]
  rfl

lemma isLiftable_all (n : ObjectTuple x.underlying) (g : forgetFunctor.obj x ⟶ forgetFunctor.obj y)
    (h : ∀ i p, Function.Surjective (DecoratedTangle.forget
          (c := (y.underlying.colors i).signature p))) :
    IsLiftable g :=
  (isLiftable_at n _ y.cell.point).mpr fun _ => h _ _ _

variable {h : PhaseMode}

open Opposite

structure SignatureList (h : PhaseMode) where
  n : ℕ
  chamber : Fin n → Manifold.Collars.CollaredPiece 2
  background : ∀ i, Background h (chamber i)

namespace SignatureList

/-- Steady output context diagram. -/
abbrev row (B : SignatureList h) (p : Topology.Prismᵒᵖ) : GlobalEnvelope h :=
  ⟨Index.atCell ⟨B.n, fun i => constantFamily p.unop (B.background i)⟩⟩

def constantRow (B : SignatureList h) : Topology.Prismᵒᵖ ⥤ GlobalEnvelope h where
  obj := B.row
  map r := Envelope.step _ r.unop
  map_id _ := rfl
  map_comp {i _ _} f g := ActiveCat.Hom.ext (Index.step_comp (B.row i).underlying f.unop g.unop)

lemma hasPrismExtension (B : SignatureList h) : Envelope.HasPrismExtension B.constantRow :=
  ⟨_, PrismAction.compatibleJoin_standardAction, Envelope.commutesWithPrisms_plain _ rfl
      (fun _ _ => Envelope.cocart_step ..)⟩

def forgetPhase (B : SignatureList .lifted) : SignatureList .bare :=
  ⟨_, _, fun i => (B.background i).forget⟩

lemma forgetFunctor_map (B : SignatureList .lifted) {p q : Topology.Prismᵒᵖ} (r : p ⟶ q) :
    forgetFunctor.map (B.constantRow.map r) = B.forgetPhase.constantRow.map r :=
  forgetFunctor_step ..

def single {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) : SignatureList h :=
  ⟨1, _, fun _ => b⟩

end SignatureList

abbrev underlyingList (a : DiskTest h) : SignatureList h :=
  ⟨_, _, a.signature⟩

lemma lifts_signatureList (a : DiskTest .bare) :
    ∃ b : DiskTest .lifted, (underlyingList b).forgetPhase = underlyingList a := by
  let b : DiskTest .lifted :=
    ⟨a.n, fun i => addBackground (a.fill i).tangle, fun i => addBackgroundDecoratedTangle (a.fill i).tangle⟩
  exact ⟨b, congrArg (SignatureList.mk a.n (fun _ => diskCylinder))
      (funext fun _ => Background.unphased_ext rfl)⟩

lemma lifts_pan (a : DiskTest .bare) :
    ∃ b : DiskTest .lifted, forgetFunctor.obj b.testObject = a.testObject :=
  (lifts_signatureList a).imp fun _ e => congrArg (fun s => s.row (op Topology.Prism.unit)) e

abbrev diskList : (h : PhaseMode) → DiskTest .lifted → SignatureList h
  | .lifted => underlyingList
  | .bare => fun a => (underlyingList a).forgetPhase

lemma all_diskList (a : DiskTest h) : ∃ b, diskList h b = underlyingList a := by
  cases h
  · exact lifts_signatureList a
  · exact ⟨_, rfl⟩

def rest : DiskTest .lifted :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i⟩

abbrev constantTuple (a : DiskTest h) (p : Topology.Prismᵒᵖ) :
    ObjectTuple ((underlyingList a).row p).underlying :=
  fun i => constantFamilyObjectFamily _ (a.fill i)

lemma isLiftable_underlyingList (n : ObjectTuple x.underlying) (a : DiskTest .lifted)
    (p : Topology.Prismᵒᵖ)
    (g : forgetFunctor.obj x ⟶ forgetFunctor.obj ((underlyingList a).row p)) :
    IsLiftable g :=
  isLiftable_all n g (fun _ _ => diskCylinder_lifts _)

theorem dk_underlyingList {S : PhasePair} (t : S.DiskGenerated) (a : DiskTest .lifted)
    (p : Topology.Prismᵒᵖ) :
    DGCat.DKEquivalence (S.forgetPhase.diagramArrow ((underlyingList a).row p).underlying) :=
  t.labelledDiagram_forgetDiskEquivalence (a.small.pull
      (Topology.Prism.const p.unop Topology.Prism.unit.point))

structure SingleObject (A : Type) where

namespace SingleObject

instance (A : Type) : Unique (SingleObject A) where
  default := ⟨⟩
  uniq _ := rfl

instance {A : Type} [AddGroup A] : Groupoid (SingleObject A) where
  Hom _ _ := A
  id _ := 0
  comp f g := f + g
  id_comp _ := zero_add _
  comp_id _ := add_zero _
  assoc _ _ _ := add_assoc ..
  inv f := -f
  inv_comp _ := neg_add_cancel _
  comp_inv _ := add_neg_cancel _

end SingleObject

namespace SignatureList

variable (B : SignatureList .lifted)

abbrev ShiftGroup := ∀ i, Hc (B.chamber i).inside.X 1

abbrev ShiftCategory := SingleObject B.ShiftGroup

variable (p q : Topology.Prismᵒᵖ)

abbrev coordinateShift (g : B.ShiftGroup) (i : Fin B.n) :
    SpatialAlgebra.Unary (constantFamily p.unop (B.background i)) (constantFamily p.unop
        (B.background i)) :=
  constantFamilyOperationFamily _ (gaugeShiftInsertion (GaugeShift.representative (g i)) _)

def shiftEndomorphism (g : B.ShiftGroup) : B.row p ⟶ B.row p :=
  ⟨_, Index.active_unaryTuple (v := (B.row p).underlying.colors) (B.coordinateShift p g)⟩

lemma forgetFunctor_shiftEndomorphism (g : B.ShiftGroup) :
    forgetFunctor.map (B.shiftEndomorphism p g) = 𝟙 _ := by
  have e (i : Fin B.n) : (B.coordinateShift p g i).dim = Unary.id _ :=
    OperationFamily.ext (fun _ => PhasePair.shiftOp_forget ..) rfl
  refine ActiveCat.Hom.ext (Index.ext rfl (fun i => ?_))
  refine (ForgetfulDomain.operation_atInput (ForgetfulDomain.all _)
      (u := (B.row p).underlying.colors) i (B.coordinateShift p g i)).trans ?_
  change Unary.atInput ((forgetFunctor.obj (B.row p)).underlying.colors) i
    ((B.coordinateShift p g i).dim) = _
  erw [e, Unary.atInput_id]
  rfl

lemma shiftEndomorphism_zero : B.shiftEndomorphism p 0 = 𝟙 _ := by
  refine ActiveCat.Hom.ext ?_
  have e : B.coordinateShift p 0 = fun _ => Unary.id _ :=
    funext fun i => OperationFamily.ext (fun _ => by
      erw [show (B.coordinateShift p 0 i).op _ = gaugeShiftInsertion (GaugeShift.representative 0)
          (B.background i) from rfl,
        GaugeShift.representative_zero, PhasePair.shiftOp_one]
      rfl) rfl
  exact (congrArg (Index.unaryTuple (x := (B.row p).underlying) (v := (B.row p).underlying.colors))
      e).trans
    (Index.unaryTuple_id _)

lemma shiftEndomorphism_add (g h : B.ShiftGroup) :
    B.shiftEndomorphism p (g+h) = B.shiftEndomorphism p g ≫ B.shiftEndomorphism p h := by
  refine ActiveCat.Hom.ext ?_
  have e :
      B.coordinateShift p (g+h) = fun i => (B.coordinateShift p g i).seq
        (B.coordinateShift p h i) :=
    funext fun i => OperationFamily.ext (fun _ => by
      change gaugeShiftInsertion (GaugeShift.representative (g i + h i)) _ = _
      rw [add_comm, GaugeShift.representative_add, PhasePair.shiftOp_mul]
      rfl) rfl
  exact (congrArg (Index.unaryTuple (x := (B.row p).underlying) (v := (B.row p).underlying.colors))
      e).trans
    (Index.unaryTuple_seq _ _)

@[reassoc] lemma shiftEndomorphism_constantRow (g : B.ShiftGroup) (r : p ⟶ q) :
    B.shiftEndomorphism p g ≫ B.constantRow.map r = B.constantRow.map r ≫ B.shiftEndomorphism q g :=
  ActiveCat.Hom.ext (Index.unaryTuple_step (x := (B.row p).underlying)
    (v := (B.row p).underlying.colors) (B.coordinateShift p g) r.unop)

abbrev ShiftPrisms := B.ShiftCategory × Topology.Prismᵒᵖ

open _root_.CategoryTheory.Prod

def twistedRow : B.ShiftPrisms ⥤ GlobalEnvelope .lifted where
  obj z := B.row z.2
  map {i j} f := B.constantRow.map f.2 ≫ B.shiftEndomorphism j.2 f.1
  map_id _ := by
    erw [prod_id_snd, B.constantRow.map_id, id_comp]
    exact B.shiftEndomorphism_zero _
  map_comp {i j k} f g := by
    change B.constantRow.map (f.2 ≫ g.2) ≫
      B.shiftEndomorphism k.2 (Add.add (α := B.ShiftGroup) f.1 g.1) = _
    erw [B.constantRow.map_comp, assoc, assoc, shiftEndomorphism_constantRow_assoc,
        shiftEndomorphism_add]

lemma twistedRow_plain (j : B.ShiftCategory) (r : p ⟶ q) :
    B.twistedRow.map ((𝟙 j) ×ₘ r) = B.constantRow.map r := by
  change B.constantRow.map r ≫ B.shiftEndomorphism q 0 = _
  erw [shiftEndomorphism_zero, comp_id]

lemma twistedRow_forgetFunctor {i j : B.ShiftPrisms} (f : i ⟶ j) :
    forgetFunctor.map (B.twistedRow.map f) =
      B.forgetPhase.constantRow.map f.2 := by
  change forgetFunctor.map (_ ≫ B.shiftEndomorphism j.2 f.1) = _
  rw [forgetFunctor.map_comp, forgetFunctor_shiftEndomorphism, comp_id, forgetFunctor_map]

open OAI.CategoryTheory.DG.PrismAction

private def hoist :
    CocartesianLift PrismAction.standardAction (snd B.ShiftCategory Topology.Prismᵒᵖ) where
  obj z := (z.1.1, join.obj (z.1.2, z.2))
  insertion z := 𝟙 _ ×ₘ inL z.1.2 z.2
  cocart _ := {
    exists_lift g a e := ⟨g.1 ×ₘ a, Prod.hom_ext (id_comp _) e, rfl⟩
    ext e d := Prod.hom_ext ((cancel_epi (𝟙 _)).mp (congrArg (fun f => f.1) e)) d }
  «over» _ := Iso.refl _
  fac _ := rfl

theorem hasPrismExtension_twistedRow : Envelope.HasPrismExtension B.twistedRow := by
  refine ⟨_, B.hoist.preservesLift.compatibleJoin compatibleJoin_standardAction,
      (Envelope.commutesWithPrisms_iff ..).mpr
    ⟨B.hoist.preservesLift.commutes, fun i q => ?_⟩⟩
  change Cocart _ (B.twistedRow.map (𝟙 i.1 ×ₘ inL i.2 q))
  rw [twistedRow_plain]
  exact Envelope.cocart_step ..

end SignatureList

end

end OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit
