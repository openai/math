module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DerivedGroup
public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentAction

/-!
# Derived group stride
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped commutatorElement RealApproximation

lemma QGrp.ex_diff_der {G : QGrp} (hc : G.Conn) (g : G) (X : G.lie) :
    G.ex (X - G.ad g X) ∈ commutator G := by
  obtain ⟨R,q,h⟩ := (G.normal_der hc).quotient
  have e (x) : q x = 1 ↔ x ∈ commutator G := by
    rw [← G.inside_der hc]
    exact h.2 x
  have c : q g ∈ Subgroup.center R := by
    rw [Subgroup.mem_center_iff]
    intro y
    obtain ⟨x,rfl⟩ := h.1 y
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,e,
      commutator_def]
    exact Subgroup.commutator_mem_commutator trivial trivial
  rw [← e,q.map_ex,map_sub,q.d_ad,(center_iff (q.conn h.1 hc) _).mp c,
    sub_self,R.ex_zero]

namespace PointedDomain
variable (m : PointedDomain)

/-- Interactive group: acting and in the abstract (also algebraic) derived group. -/
abbrev spring := m.actionGroup ⊓ commutator m.P

lemma spring_moves : m.spring ≤ m.moves := fun _ h => m.warm_moves h.1

lemma spring_charter : m.spring ≤ m.P.charter.inside := by
  rw [spring, ← m.P.inside_der m.D.conn]
  exact fun _ h => m.P.der_le_charter m.D.conn h.2

lemma stride_spring (x y : m.dom) : stride x y ∈ m.spring := by
  let p := m.D.pace (m.D.armature x.val) y.val
  obtain ⟨z,-,e⟩ := ((m.h x).axis_bij m.D.steam
    (m.D.score_mem _) (m.D.types _)).surjOn p.property
  refine ⟨stride_warm x y,show m.P.ex p.val ∈ _ from ?_⟩
  rw [← e]
  exact ex_diff_der m.D.conn _ _

lemma spring_transitive (x y : m.dom) : y ∈ trail m.spring x :=
  trail_of_stride m.spring_moves m.stride_spring x y
