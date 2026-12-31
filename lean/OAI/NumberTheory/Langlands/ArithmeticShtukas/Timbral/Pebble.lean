module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.Stencil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream

/-!
# Slot signatures

Using internality of the display. At a slot read even after a
reindex of the cabin, a point of the new cabin influences washed cuts
only through its address in the old cabin, endpoint, padding and thickness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter LatticeModifications
open scoped Ac

open LatticeModifications.Place Display Vista

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} (t : Timbral m)

variable (a : Band (chart p)) (c : Cabin)

abbrev pebbleSea := t.V.brew fun _ => m.A

abbrev pebbleLens : Lens where
  A := t.pebbleSea.op
  qLinear := by
    let : QLinear t.pebbleSea.N := (m.emb.seq (t.V.bconst m.A)).qLinear_codomain
    let := t.pebbleSea.qLinear
    exact inferInstanceAs (QLinear t.pebbleSea.C.op)

/-- Single-slot data together with the cabin address. -/
@[ext]
structure Pebble where
  addr : c.J
  pad : t.pebbleSea.N
  point : a.End
  thick : {r : ℝ // 0 < r}

namespace Pebble

variable {t a c}

def plus (x : t.Pebble a c) : AF (t.actor a c).N t.pebbleSea.N :=
  (c.V.pass (fun _ => m.A) x.addr).seq
    ((t.V.bconst m.A).toAF.seq (tLeft (x.pad ⊗ₒ t.slots.T x.thick)))

abbrev minus (x : t.Pebble a c) :
    AF (t.yearLens a c).A.N t.pebbleLens.A.N := x.plus.op

end Pebble

/-- Single-year slot sample inputs. -/
structure Pebbling (k : Cabin) where
  r : k.Reindex c
  K : t.Pad k
  shot : t.Exposure a k K

namespace Pebbling

variable {t a c} {k : Cabin} (s : t.Pebbling a c k)

def atPoint (j : k.J) : t.Pebble a c where
  addr := s.r j
  pad := s.K j
  point := s.shot.z j
  thick := ⟨_, s.shot.tpos j⟩

abbrev probe (v) := t.slotProbe v a c k s.r s.shot

abbrev address (t : Timbral m) (k : Cabin) (j : k.J) :
    AF (t.slotLens k).A.N t.pebbleLens.A.N :=
  (k.V.pass (fun _ => t.pebbleSea) j).op

lemma point_map (v) (j) {X Y} (f : Mor X Y) :
    (address t k j).map ((s.probe v).F.map f) = ((s.atPoint j).minus).map f :=
  rfl

end Pebbling

/-- Internality: the varying-slot readings of any input cut are realized
by a fixed pointwise rule `picture`, in all cabins reindexing c. -/
structure Polite where
  picture (d : ℝ) (X : (t.actor a c).N) (q : Sb ((t.actor a c).W.eval d X))
    (x : t.Pebble a c) : Sb (t.pebbleSea.W.eval d (x.plus X))
  raw {k : Cabin} (s : t.Pebbling a c k) (d X q) :
    (((t.slide a).rig k.V).slot s.shot).sp (((t.slide a).incl s.r).sub q) =
      k.V.bsub (fun _ => t.pebbleSea) d _
        (fun j => picture d X q (s.atPoint j))

namespace Polite

variable {t a c}
variable (h : t.Polite a c)

def stencil (W : Width) : Stencil (t.yearLens a c).A W t.pebbleLens.A.C where
  Point := t.Pebble a c
  F x := x.minus.seq (t.pebbleLens.A.W.eval W)
  wash x X q :=
    (h.picture W X.unop (((t.yearLens a c).A.spread W X q).unop) x).op

variable (v : t.Valid) {k : Cabin} (s : t.Pebbling a c k)

lemma op (d : ℝ) (X : (t.yearLens a c).A.N) (q : Sb ((t.yearLens a c).A.W.eval d X)) :
    (s.probe v).readout.sp q =
      (k.V.bsub (fun _ => t.pebbleSea) d ((s.probe v).F X).unop
        (fun j => h.picture d X.unop q.unop (s.atPoint j))).op := by
  let e := (t.slide a).incl s.r
  let w := ((t.slide a).rig k.V).slot s.shot
  refine Eq.trans ?_ (congrArg Sb.op (h.raw s d X.unop q.unop))
  change (w.sp ((e.op.sub q).unop)).op = (w.sp (e.sub q.unop)).op
  erw [← q.op_unop, Cloud.Emb.op_sub_op, Sb.unop_op, Sb.unop_op]

  rfl

lemma spread (W : Width) (X : (t.yearLens a c).A.N) (q) :
    (t.slotLens k).A.spread W _
        ((s.probe v).readout.tintWash W X q) =
      (k.V.bsub (fun _ => t.pebbleSea) W ((s.probe v).F X).unop
        (fun j => ((h.stencil W).wash (s.atPoint j) X q).unop)).op := by
  erw [Cloud.Spree.spread_tintWash, h.op v s]
  refine congrArg Sb.op (congrArg (k.V.bsub (fun _ => t.pebbleSea) W _)
    (funext fun j => ?_))
  dsimp only [stencil]
  erw [Sb.unop_op]

end Polite
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
