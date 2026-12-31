module

public import OAI.NumberTheory.Langlands.ArithPort
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.MegaLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus

/-!
# Matching two families of cuts after passive extension

We call a family of cuts a stack. Ultimately the cuts will be the slot
cuts of each of two candidate epoch systems.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith

theorem cut_map {R S : Arith} (m : Map R S) {A B} (p : BPort A B) (x : A.Cut) :
    (p.map m.bundleT).cut (A := m.bundle A) (B := m.bundle B) (m.g.sub x) =
      m.g.sub (p.cut x) := by
  rw [← genTensor_cut, ← genTensor_cut]
  exact (m.genPP_port p x).symm

end OAI.NumberTheory.Langlands.Port

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Arith

structure Stack (R : Arith) (I : Type) where
  bundle : R.Bundle
  x : I → bundle.Cut

namespace Stack

open scoped Ac

variable {R S T : Arith} {I : Type}

def Link (a b : Stack R I) : Prop :=
  ∃ (C : R.Bundle) (p : BPort a.bundle C) (q : BPort b.bundle C),
    C.Neutral ∧ C.rank = 1 ∧ ∀ i, p.cut (a.x i) = q.cut (b.x i)

def map (m : Map R S) (a : Stack R I) : Stack S I where
  bundle := m.bundle a.bundle
  x i := m.g.sub (a.x i)

theorem map_seq (m : Map R S) (n : Map S T) (a : Stack R I) :
    a.map (m.seq n) = (a.map m).map n := by
  unfold map
  rw [mk.injEq]
  exact ⟨m.seq_bundle n.toAddMap _, heq_of_eq (funext fun i => m.exactG.seq_sub n.g _)⟩

variable {m : Map R S} {a b : Stack R I}

theorem Link.image (h : a.Link b) (hm : m.Strong) : (a.map m).Link (b.map m) := by
  obtain ⟨C,p,q,n,r,H⟩ := h
  refine ⟨m.bundle C,p.map m.bundleT,q.map m.bundleT,
    (hm.neutral_iff _).mpr n,(m.rank_eq _).trans r,?_⟩
  exact fun i => (p.cut_map m _).trans ((congrArg m.g.sub (H i)).trans (q.cut_map m _).symm)

/-- Precomparison; passports through ports can be concatenated. -/
def Runs (a c : Stack R I) : Prop :=
  ∃ p : BPort a.bundle c.bundle, ∀ i, p.cut (a.x i) = c.x i

theorem Link.runs {c d : Stack R I} (h : c.Link d) (l : a.Runs c) (r : b.Runs d) :
    a.Link b := by
  obtain ⟨C,p,q,n,r',H⟩ := h
  obtain ⟨u,hu⟩ := l
  obtain ⟨v,hv⟩ := r
  refine ⟨C,u.trans p,v.trans q,n,r',fun i => ?_⟩
  rw [u.cut_trans p _, v.cut_trans q _, hu, hv]
  exact H i

theorem lift_link (hm : m.Strong) {C : R.Bundle}
    {p : BPort (a.map m).bundle (m.bundle C)}
    {q : BPort (b.map m).bundle (m.bundle C)}
    (hp : ∃ u : BPort a.bundle C, u.map m.bundleT = p)
    (hq : ∃ v : BPort b.bundle C, v.map m.bundleT = q)
    (n : (m.bundle C).Neutral) (r : (m.bundle C).rank = 1)
    (H : ∀ i, p.cut ((a.map m).x i) = q.cut ((b.map m).x i)) :
    a.Link b := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨v,rfl⟩ := hq
  refine ⟨C,u,v,(hm.neutral_iff _).mp n,(m.rank_eq _).symm.trans r,fun i => ?_⟩
  apply m.faithfulG.sub_injective
  exact (u.cut_map m _).symm.trans ((H i).trans (v.cut_map m _))

end Stack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
