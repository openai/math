module
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Surface
public import OAI.NumberTheory.EllipticRank.ANG.Crossing

@[expose] public section
set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Wind Set Filter
open LEX.Env
open Flow (Test)

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {E : ANG.Studio ι} {B : Beacon A E.a} {C : B.Coast}

open ANG hiding tap
namespace Ping

variable {f : A.Wire → E.Ω → ZMod 2}

def Typed (f : A.Wire → E.Ω → ZMod 2) := ∀ i, ANG.Typed (A.color i) (f i)

/-- Input tuple. -/
def wire (f : A.Wire → E.Ω → ZMod 2) (u : E.Ω) := fun i => f i u

def sum (f : A.Wire → E.Ω → ZMod 2) (z : A.Z) :=
  ∑ᶠ x, ∑ᶠ y, if A.edge x y z
    then proj (A.sz z) (f (.inl x) * f (.inr y))
    else 0

/-- Binary output tuple. -/
def gate (f : A.Wire → E.Ω → ZMod 2) (u : E.Ω) := fun z => sum f z u

variable [Fintype A.X] [Fintype A.Y]

/-- Raw (no projection) output associated with a probe. -/
def call (B : Beacon A E.a) (f : A.Wire → E.Ω → ZMod 2) (j) :=
  chord (B.joins j) f

lemma Typed.color (h : Typed f) (j) : Colorful (call B f j) :=
  .sum fun _ _ => (h _).color.mul (h _).color

lemma held {R : Realm E} {p} (h : R.Holds (wire f) p) (j) : R.Holds (call B f j) p :=
  .sum fun pair _ => (h.map (· pair.1)).mul (h.map (· pair.2))

/-- The raw bit for a probe projects to the relevant output wires. -/
lemma agrees (g : B.Good) (h : Typed f) (j) (z) (eq : B.G.gz z = B.point j) :
    Agree (proj (A.sz z) (call B f j)) (sum f z) := by
  refine (proj_sum _ (fun pair _ => (h pair.1).color.mul (h pair.2).color)).trans (.of_eq ?_)
  rw [pairs, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Beacon.joins,g.edge,Grouping.mark,Sum.map_inl,Sum.map_inr,
    Grouping.parses,ite_false, Finset.sum_const_zero,add_zero,zero_add]
  simp only [sum, finsum_eq_sum_of_fintype, g.groups _ _ z,eq]

end Ping
end OAI.NumberTheory.EllipticRank.Apex
