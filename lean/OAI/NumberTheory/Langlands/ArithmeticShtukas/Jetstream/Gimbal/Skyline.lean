module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.Sq.SqSquare

/-! Assembling a reader from episode pictures. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ} {i : I}

variable {C : I → Ac.{0}} [∀ i, Abel (C i)]
namespace Gimbal
variable (p : Gimbal M D C)

@[instance_reducible]
def bay (u : Pkt (M.N i) Grade) := bipro fun j => p.room (u.term j)

def Takes {u v : Pkt (M.N i) Grade}
    (a : Mat (M.R i) (M.bench i).A u v) (f : Mor (p.bay u) (p.bay v)) :=
  ∀ j k, p.takes (a.at j k) (bipro.entry f k j)

@[instance_reducible]
def roof (u : Pkt (M.N i) Grade) (d : D) : Sb (p.bay u) :=
  Sb.prodPi fun j => p.high d (u.term j)

@[instance_reducible]
def floor (u : Pkt (M.N i) Grade) (d : D) : Sb (p.bay u) :=
  Sb.prodPi fun j => p.low d (u.term j)

variable [∀ i, Measured (C i)] [Serre.Available.{0}]

/-- Episode picture and actuator at every lit packet. -/
structure Skyline (e : Edict M D ι) (l : Passage M D)
    (m : Bulk e.st.U C) (r : Reader M D) where
  F : AF r.heart.C m.plan.cat
  exactF : F.Exact
  length (Z) : elen _ (F Z) = ENNReal.ofReal (len _ Z)
  pic (x) (hx : Lit e.st e.head x) :
    Sq (m.obj fun i => p.bay (x.box i)) (F (r.obj x))
  high (x) (hx) : (pic x hx).hi = m.plan.sub _ (fun i => p.roof (x.box i) x.tag.yaw)
  low (x) (hx) : (pic x hx).lo = m.plan.sub _ (fun i => p.floor (x.box i) x.tag.yaw)
  actuator (x y) (hx hy) (a) :
    l.pass false x y a → e.guard.OK e.st.U a →
    ∀ f, (∀ᶠ i in e.st.U.f, p.Takes (a i (p.mask i)) (f i)) →
      (pic x hx).Square (pic y hy) (m.plan.map _ _ f) (F.map (r.map _ _ a))

end Gimbal
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
