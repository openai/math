module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Telegram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Dials
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Fleet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Layers
public import OAI.NumberTheory.BirchSwinnertonDyer.HomologicalComplex.Sub
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Finite interface of graph stabilization

Short API decoupling arithmetic graph elimination from the prime-wise theory.
See `Pre`, `Delivery`.
“Lattices” here need only be subobjects. In particular we can
use a blank one for the padding degree.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat
open P3.Vol P3.Paired Rec Landing

abbrev Strong (P : Probe.{0}) [P.Saturated] :=
  Depth.SCat (Lat.tameSys P) .H

variable {P : Probe.{0}} [P.Saturated]

/-- Before graph reduction: strong lattice-depth slots. -/
structure Pre (R : Slots (Strong P)) where
  D : Slots (Strong P)
  X : Slots (Strong P)
  base : Layers D R X
  d : ∀ i, X.term i ⟶ X.term (i+1)
  sq : ∀ i, d i ≫ d (i+1) = 0
  zero : IsZero (D.term 0)

variable {R : Slots (Strong P)} (a : Pre R)
  {p : Nat.Primes} (K : Fleet P p .H)

namespace Pre

abbrev frame := (a.base.image K.rev).seat

@[instance_reducible]
def cx : CochainComplex P.RAb ℤ :=
  CochainComplex.of (fun i => K.rev.obj (a.X.term i))
    (fun i => K.rev.map (a.d i))
    (fun i => by rw [← K.rev.map_comp, a.sq, K.rev.map_zero])

lemma cx_d (i : ℤ) : (a.cx K).d i (i+1) = K.rev.map (a.d i) :=
  CochainComplex.of_d _ (fun i => K.rev.map (a.d i)) i

lemma inr_isIso : IsIso (a.frame K 0).inr :=
  (a.frame K 0).isIso_inr (K.rev.map_isZero a.zero)

/-- Pre-lattice assembled from the port and low lattices. -/
def lat (M : K.toKeel.Floor R.term) : ∀ i, Subobject ((a.cx K).X i) :=
  fun i => (a.frame K i).bin.subobj (K.wt (a.D.term i)) (M i)

end Pre

/-- Comparing pairs of lattices (reference, actual): the pairs before
and after attaching a new summand with a single common lattice. -/
structure Matched {C : Type*} [Category C] [Abelian C] {X Y : C}
    (f : X ⟶ Y) (J M : Subobject X) (B L : Subobject Y) : Prop where
  mono : Mono f
  ref : J = B.pull f
  act : M = L.pull f
  joint : ∃ Z, B = J.push f ⊔ Z ∧ L = M.push f ⊔ Z

/-- Delivered at a place, after assuming stability of a pre-lattice `Q`.
Each index `n` is a lane; each `i` a degree slot.
`J` is the family of references on residue slots, `M` the actuals. -/
structure Delivery (t : Inland P p) (J M : K.toKeel.Floor R.term)
    {Q : ∀ i, Subobject ((a.cx K).X i)} (h : (a.cx K).IsSub Q) where
  N : Slots P.RAb
  d : Parity.Diff N.sum
  sq : ∀ i, d i ≫ d (i+1) = 0
  nonneg : ∀ i, i < 0 → IsZero (N.term i)
  /-- Attaching residue slots (in our construction: direct summands). -/
  attachment : ∀ i, (R.image K.rev).term i ⟶ N.term i
  attach_zero : IsIso (attachment 0)
  /-- Calibration to the actual arithmetic output. -/
  calib : ∀ n, (Lat.adicFunctor P p).obj (t.x.R n) ≅ N.lane n
  inter : Inter t.loud
    (Blocks.ofD N.sum d) (fun n => (calib n).hom)
  B : ∀ n, Subobject (N.lane n)
  B_eq : ∀ n, B n = imageSubobject ((t.x.R n).unitι p ≫ (calib n).hom)
  /-- The post-lattice. -/
  L : Parity.Jars N.sum
  stable : (CochainComplex.of _ d sq).IsSub L
  blank : L 0 = ⊥
  matched (i) : Matched (attachment i) (J i) (M i) ((N.sum i).subobj (B (i-1)) (B i)) (L i)
  move : HomotopyEquiv h.complex stable.complex
  atOne : (a.cx K).X 1 ⟶ N.term 1
  map_one : move.hom.f 1 ≫ (L 1).arrow = (Q 1).arrow ≫ atOne

namespace Delivery

variable {a K} {t : Inland P p} {J M : K.toKeel.Floor R.term}
  {Q : ∀ i, Subobject ((a.cx K).X i)} {h : (a.cx K).IsSub Q}
  (D : Delivery a K t J M h)

variable (s : Sums t.x.R)

def calibrate (i : ℤ) : (s i).pt.adic p ≅ D.N.term i :=
  ((s i).image (Lat.adicFunctor P p)).mapIso (D.N.sum i) (D.calib _) (D.calib _)

lemma inter_d (i : ℤ) :
    (D.calibrate s i).hom ≫ D.d i =
      t.loud.d (fun j => (s j).image (Lat.adicFunctor P p)) i ≫
        (D.calibrate s (i+1)).hom := by
  have w := D.inter.d (fun j => (s j).image (Lat.adicFunctor P p)) D.N.sum i
  rw [Blocks.d_ofD] at w
  exact w

end Delivery

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
