module

public import OAI.NumberTheory.Langlands.BlochKato.Landing
public import OAI.NumberTheory.Langlands.MarkerGraph

/-!
# Circuit gates become actuators

The graphs of the gates are array predicates represented inside
the space, since each gate is the insertion of a register gate.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open Mark ArithmeticIntersections Packet

variable {R S : Arith} {X Y : R.Bundle} {a b : Mat}

namespace ArithmeticIntersections.Arith.Bundle

variable (X)

def gateGraph (f : IsoA X.inB X.inB) (a : Mat) : X.arrayPP.pred (Langlands.bip a a) :=
  R.gen.pp.arrayGraph X.arrays f.hom a

variable (f g : IsoA X.inB X.inB)

theorem gateGraph_refl (a : Mat) : X.gateGraph (.refl _) a = X.arrayPP.graph (aid a) :=
  R.gen.pp.arrayGraph_aid X.arrays a

theorem gateGraph_trans (a : Mat) :
    X.gateGraph (f.trans g) a = X.arrayPP.seq (X.gateGraph f a) (X.gateGraph g a) :=
  R.gen.pp.arrayGraph_seq X.arrays f.hom g.hom a

theorem gateGraph_nat (d : Mor a b) :
    X.arrayPP.seq (X.gateGraph f a) (X.arrayPP.graph d) =
      X.arrayPP.seq (X.arrayPP.graph d) (X.gateGraph f b) :=
  R.gen.pp.arrayGraph_nat X.arrays f.hom d

theorem image_gateGraph (x : X.arrayPP.pred a) :
    X.arrayPP.image (X.gateGraph f a) x = (Port.ofIso f).arrayPP x :=
  R.genTensor.image_arrayGraph_iso X.arrays f x

end ArithmeticIntersections.Arith.Bundle

theorem Port.arrayPP_gateGraph (p : BPort X Y) (f : IsoA X.inB X.inB) (a) :
    p.arrayPP (X.gateGraph f a) = Y.gateGraph (p.insertIso f) a :=
  R.genTensor.arrayPort_arrayGraph X.arrays Y.arrays p f.hom a

theorem ArithmeticIntersections.Arith.AddMap.arrayPP_gateGraph (m : Arith.AddMap R S) (X : R.Bundle)
    (f : IsoA X.inB X.inB) (a) :
    m.arrayPP X (X.gateGraph f a) = (m.bundle X).gateGraph (m.bundleAF.iso f) a := by
  let H := X.arrays.seq m.bundleAF
  have : m.genPP (X.gateGraph f a) = S.gen.pp.arrayGraph H (m.bundleAF.map f.hom) a :=
    R.gen.pp.app_arrayGraph X.arrays f.hom (T := S.gen.pp) m.bundleAF m.genPP.toHom a
  rw [m.arrayPP_apply, this]
  exact S.gen.pp.iso_arrayGraph H (m.bundleAF.map f.hom) (G := (m.bundle X).arrays)
    (.refl _) (m.bundleAF.map f.hom)
    ((Mor.seq_aid _).trans (Mor.aid_seq _).symm) _

namespace BlochKato.MarkerGate

/-- Every circuit can be located at some Place. -/
def AllLocated : Prop :=
  ∀ c : Circuit, ∃ (A : Lab finiteKit) (p : Place A) (f : A.Gate A), c = p.gate f.toEquiv

variable {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
  (m : MarkerGate r M) (hl : AllLocated)

include hl in
theorem representable (c : Circuit) (a : Mat) :
    ∃ x, M.rep x = M.hub.gateGraph (m.gate c) a := by
  obtain ⟨A,p,f,rfl⟩ := hl c
  refine ⟨m.put p ((r.bundle A).gateGraph (r.bGate f) a), ?_⟩
  rw [m.rep_put, m.gate_place, M.m.arrayPP_gateGraph, Port.arrayPP_gateGraph]
  rfl

def graph (c : Circuit) (a : Mat) :=
  (representable m hl c a).choose

theorem rep_graph (c : Circuit) (a : Mat) :
    M.rep (graph m hl c a) = M.hub.gateGraph (m.gate c) a :=
  (representable m hl c a).choose_spec

def actuate : Actuator M.space where
  graph := graph m hl
  one a := by
    apply m.valid.rep_injective
    rw [rep_graph, M.rep.app_graph, m.gate_one, M.hub.gateGraph_refl]
  mul c d a := by
    apply m.valid.rep_injective
    rw [M.rep.app_seq, rep_graph, rep_graph, rep_graph, m.gate_mul, M.hub.gateGraph_trans]
  nat c {_ _} f := by
    apply m.valid.rep_injective
    rw [M.rep.app_seq, M.rep.app_seq, rep_graph, rep_graph, M.rep.app_graph, M.hub.gateGraph_nat]
  conj g c d h a := by
    obtain ⟨u, hu⟩ := m.valid.lifts g
    apply m.valid.rep_injective
    rw [← hu.app, rep_graph, rep_graph, Port.arrayPP_gateGraph, Port.insertIso_ofIso,
      m.gate_conj hu c d h]
    congr 1
    apply IsoA.ext; simp

theorem rep_actuate_graph (c : Circuit) (a : Mat) :
    M.rep ((m.actuate hl).graph c a) = M.hub.gateGraph (m.gate c) a :=
  m.rep_graph hl c a

theorem rep_actuate_act (c : Circuit) (x : M.space.pred a) :
    M.rep ((m.actuate hl).act c x) = (Port.ofIso (m.gate c)).arrayPP (M.rep x) := by
  rw [Actuator.act_eq, M.rep.app_image, rep_actuate_graph, M.hub.image_gateGraph]

end BlochKato.MarkerGate
end OAI.NumberTheory.Langlands
