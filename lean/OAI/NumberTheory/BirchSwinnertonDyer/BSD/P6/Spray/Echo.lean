module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Vet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Nibble
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology

/-!
# Hearing a Betti class in a degree-one cocycle

On lifts joined by a path, replace a nibble by another hearing
the same class. See the [edge version](Return.lean).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function
open BSD.Common BSD.Plate

namespace BSD.P6.Spray
open scoped Analytic

variable {k : Type} [Field k] {B : Vista k}
variable {X X' : QP k} {P : Canopy B X} {Q : Canopy B X'}
variable {f : X ⟶ X'} {x : B.pt X} {x' : B.pt X'}
variable {A : Type} [CommRing A]

open Sing
variable {y : B.pt X}

namespace Vet

def project (v : Vet P x) (w : Vet P y) (p : Path v.v w.v) : Path x y :=
  (p.map P.continuous).cast v.eqn.symm w.eqn.symm

lemma project_send (l : P.Lift Q f) (v : Vet P x) (w : Vet P y) (p : Path v.v w.v) :
    (v.send l).project (w.send l) (p.map l.continuous) =
      (v.project w p).map (f.hom.continuous_app _) :=
  Path.ext (funext fun _ => l.w _)

lemma exists_project (v : Vet P x) (p : Path x y) :
    ∃ (w : Vet P y) (q : Path v.v w.v), v.project w q = p := by
  obtain ⟨q,h,h0⟩ := P.top.isCoveringMap.exists_path_lifts p v.v
    (p.source.trans v.eqn.symm)
  exact ⟨⟨q 1, (congrFun h 1).trans p.target⟩, ⟨q,h0,rfl⟩, Path.ext h⟩

lemma exists_joined (conn : ConnectedSpace (B.pt X)) (v : Vet P x) (y : B.pt X) :
    ∃ w : Vet P y, Joined v.v w.v := by
  have : PathConnectedSpace (B.pt X) := X.space.pathConnected_pt _
  obtain ⟨w,q,-⟩ := v.exists_project (PathConnectedSpace.somePath x y)
  exact ⟨w,⟨q⟩⟩

def echo (v w : Vet P x) (T : Nibble B P.p A) : A :=
  T.val v.v w.v (v.pair_ok w)

lemma echo_add (v w u : Vet P x) (T : Nibble B P.p A) :
    v.echo w T + w.echo u T = v.echo u T :=
  T.cocycle _ _

lemma echo_ofCycle (a : P.net A) (ha) (v w : Vet P x) :
    v.echo w (.ofCycle a ha) = v.V₁ a w := rfl

lemma echo_pull (v w : Vet P x) (l : P.Lift Q f) (T : Nibble B Q.p A) :
    v.echo w (T.pull l.box) = (v.send l).echo (w.send l) T := rfl

lemma echo_path (v w : Vet P x) (v' w' : Vet P y) (p : Path v.v v'.v) (q : Path w.v w'.v)
    (h : v.project v' p = w.project w' q) (T : Nibble B P.p A) :
    v.echo w T = v'.echo w' T :=
  T.path p q (fun t => DFunLike.congr_fun h t)

end Vet

namespace Canopy

/-- The nibble computes loop evaluation (minus its value on lifts). -/
def Hears (P : Canopy B X) (T : Nibble B P.p A) (e : Betti (B.pt X) A) : Prop :=
  ∀ x (v w : Vet P x) (p : Path v.v w.v),
    evalLoop (.mk (v.project w p)) e = -v.echo w T

namespace Hears
variable {T U : Nibble B P.p A} {e e' : Betti (B.pt X) A}

lemma of_path
    (h : ∀ (x : B.pt X) (y z) (hy : P.map y = x) (hz : P.map z = x) (p : Path y z),
      evalLoop (.mk ((p.map P.continuous).cast hy.symm hz.symm)) e =
        -T.val y z (hy.trans hz.symm)) :
    P.Hears T e := fun x v w p => h x _ _ v.eqn w.eqn p

lemma zero (P : Canopy B X) : P.Hears (0 : Nibble B P.p A) 0 := by
  intro x v w p
  rw [map_zero, Vet.echo, Nibble.zero_val, neg_zero]

lemma sub (h : P.Hears T e) (h' : P.Hears U e') : P.Hears (T-U) (e-e') := by
  intro x v w p
  rw [map_sub, h, h']
  rw [Vet.echo, Vet.echo, Vet.echo, Nibble.sub_val]
  abel

lemma pull {T : Nibble B Q.p A} {e} (h : Q.Hears T e) (l : P.Lift Q f) :
    P.Hears (T.pull l.box) (bPull (f.hom.continuous_app _) A e) := by
  intro x v w p
  rw [evalLoop_bPull, Vet.echo_pull, ← h _ (v.send l) (w.send l) (p.map l.continuous),
    Vet.project_send]
  rfl

lemma echo_zero (h : P.Hears T 0) (v w : Vet P x) (p : Joined v.v w.v) :
    v.echo w T = 0 := by
  rw [← neg_eq_zero, ← h _ v w p.some, map_zero]

/-- A nibble evaluating zero on all loops depends only on the path components. -/
lemma echo_rigid (h : P.Hears T 0) (v w : Vet P x) (v' w' : Vet P y)
    (p : Joined v.v v'.v) (j : Joined w.v w'.v) :
    v.echo w T = v'.echo w' T := by
  obtain ⟨p⟩ := p
  obtain ⟨u,q,e⟩ := w.exists_project (v.project v' p)
  have ju : Joined u.v w'.v := (show Joined w.v u.v from ⟨q⟩).symm.trans j
  rw [Vet.echo_path v w v' u p q e.symm, ← Vet.echo_add v' u w', h.echo_zero u w' ju, add_zero]

end Hears

end Canopy
end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
