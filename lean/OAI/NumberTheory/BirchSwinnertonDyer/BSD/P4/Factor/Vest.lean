module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Trail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SeenTensor

/-!
# Trails for factorization

The trails indexed by spots. The auxiliary factor on a spare axis is
constant along the trail; the background varies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory ShelfSpot

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞} {α β I : Type}
    {b : Budget α} {b' : Budget β}

universe u v w h
variable {S : Drapery.{u,v,w,h} R} (j : Job R M n b I S)

def Job.Contractible : Prop :=
  ∃ h, j.δ * h + h * j.δ = 1

/-- Spare unary factor and its compatibility with δ. -/
structure Vest where
  U : Seen R b j.Y
  rig : Rig (saw R b j.Y) U
  d : U ⟶ U
  represented : rig.Represented
  sq : d ≫ d = 0
  lift : rig.Lift rig d
  contract (h : j.Contractible) : ∃ k, rig.Lift rig k ∧ d ≫ k + k ≫ d = 𝟙 U

namespace Job

lemma fork (i) : Forked (j.Y i).s (j.A i).s (j.B i).s :=
  ⟨(j.trio i).subY, (j.trio i).subA.1, (j.trio i).disjointAY.symm⟩

def box : BiAdd (Seen R b j.Y) (Seen R b j.A) (Seen R b j.B) :=
  Seen.tensor j.fork

variable [Finite I] [LinearOrder I]

/-- Inserted trail P in sensors. -/
def p : Trail (ShelfSpot b I) (Seen R b j.B) :=
  seats R j.B j.P

/-- Background with half-shift. -/
def o : Trail (ShelfSpot b I) (Seen R b j.A) :=
  (seats R j.A j.O).along (shift j.Δ.val)

end Job

namespace Vest
variable {j} (v : Vest j)

@[instance_reducible]
def reindex (r : β → α) (le : (b.comp r).LinLe b') : Vest (j.reindex r le) where
  U := (Seen.pull b' r).obj v.U
  rig := v.rig.pull r le.le
  d := (Seen.pull b' r).map v.d
  represented := v.represented.pull r le.le
  sq := by
    exact (Functor.map_comp ..).symm.trans
      ((congrArg _ v.sq).trans ((Seen.pull b' r).map_zero _ _))
  lift := v.lift.pull r le.le
  contract h := by
    obtain ⟨k,hk,e⟩ := v.contract h
    refine ⟨_, hk.pull r le.le, ?_⟩
    set K := Seen.pull (R := R) (b := b) (B := j.Y) b' r
    change K.map v.d ≫ K.map k + K.map k ≫ K.map v.d = 𝟙 _
    rw [← K.map_comp, ← K.map_comp, ← K.map_add, e, K.map_id]

/-- Reindex a bumped auxiliary factor along a map of ordinary plots. -/
@[instance_reducible]
def pull (v' : Vest j.bump) (r : β → α) : Vest (j.pull r).bump :=
  v'.reindex (Prod.map r id) .rfl

def ext : Seen R b j.A ⥤ Seen R b j.B := j.box.left v.U

variable [Finite I] [LinearOrder I]

/-- Trail W factoring the shift: background × auxiliary factor. -/
def w : Trail (ShelfSpot b I) (Seen R b j.B) :=
  j.o.map v.ext

def dw : v.w.Hom v.w where
  app s := j.box.map v.d (𝟙 (j.o s))
  nat h := by
    change j.box.map (𝟙 _) (j.o.hop h) ≫ _ = _ ≫ j.box.map (𝟙 _) _
    simp [BiAdd.comp_map]

end Vest

/-! The trails commute strictly with reindexing. -/

variable [Finite I] [LinearOrder I] (r : β → α) (le : (b.comp r).LinLe b')

lemma Job.pull_p :
    j.p.map (Seen.pull b' r) = (j.reindex r le).p.along (ShelfSpot.reindex r le) :=
  rfl

lemma Job.pull_o :
    j.o.map (Seen.pull b' r) = (j.reindex r le).o.along (ShelfSpot.reindex r le) :=
  rfl

lemma Vest.pull_w (v : Vest j) :
    v.w.map (Seen.pull b' r) = (v.reindex r le).w.along (ShelfSpot.reindex r le) :=
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
