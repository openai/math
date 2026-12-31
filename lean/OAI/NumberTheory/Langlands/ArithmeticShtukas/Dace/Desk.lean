module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Sea
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Keeper

/-!
# Desk: canonical readings giving sensor and recovering κ
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

variable {t : Twin}

abbrev canon (a : Room K r) (t : Twin) := (a.stamp t.face).batch

abbrev lot (s : LotBatch a) (p : JointTest a t) (v : JointCell a t) : LotBatch a :=
  (s.mul (a.bow.grain v.y v.X).box).mul p.val.box

abbrev move (s : LotBatch a) (p : JointTest a t) {v w : JointCell a t}
    (f : a.bow.Arrow _ _ v w) : Tape a.bow.M (lot s p v) (lot s p w) :=
  (f.shoot.tape.wl s).wr p.val.box

abbrev day (p : JointTest a t) (v : JointCell a t) :=
  t.face.White (price p v)

structure Desk (s : LotBatch a) (p : JointTest a t) where
  lens : Enh (jointDock a t).D a.br.C
  read {v} : day p v → (lens.ob (cell v) ≅ receipt (lot s p v))

structure Chest (M : Type) (v : JointWord a t) where
  tgt : (jointDock a t).D.Obj
  cash : M → (cell (header v) ⟶ tgt)
  tap : M → (tgt ⟶ tgt)

variable {s : LotBatch a} {p : JointTest a t} {v : JointWord a t}

abbrev Chest.row (k : Chest M v) : Row M (jointDock a t).D.Obj :=
  ⟨cell (header v), k.tgt, k.cash⟩

structure Desk.Fast (d : Desk s p) : Prop where
  bounded {z} : z ∈ (Lab.orthant t.face).tube →
    ((jointDock a t).price z).MapBounded a.br.metal.price d.lens.h
  buoy {v : _} : day p v → Buoyant t.face (price p v) (lot s p v)
  comm {v w : _} (f : a.bow.Arrow t.face (joint r) v w) (hv : day p v) (hw : day p w) :
    d.lens.h.map ((jointDock a t).send f) ≫ (d.read hw).hom =
      (d.read hv).hom ≫ arrow (move s p f)

def Desk.Reads (d : Desk s p) (ρ : Jacquard a M) (Ω : M)
    (k : Chest M v) : Prop :=
  ∃ h, (k.row.map d.lens.h).Visa
    (medal ρ Ω (price p (header v)) (lot s p (header v))) (d.read h).hom

structure Chest.Full (k : Chest M v) (s : LotBatch a) (σ : Strait t)
    (ρ : Jacquard a M) (Ω : M) : Prop where
  taps : Pelican.Taps Ω k.row k.tap
  desk (p : JointTest a t) :
    ∃ d : Desk s p, d.Fast ∧
      (σ.Wide (price p (header v)) → d.Reads ρ Ω k)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
