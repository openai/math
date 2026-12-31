module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.FactoryDefs
public import Mathlib.NumberTheory.Real.Irrational
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Transverse -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.StarGate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Grid

-- internal

/-! # Gate kinematics factories

* Collision genericity.
* Constructors via specification (see `FactoryDefs`): copies of a
  generic collision around a common leg; grid; print frequency
  tweaking. Here we prove the specs and give projections under their
  own names (using `type_of%` to copy signatures).
* Single and disjoint pair.
* Transverse triples.

Proofs in
`Generic`, `Sampler`, `Grid`, `Star`, `Transverse`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far

set_option autoImplicit false

variable {n : ℕ}

/-- Collision-generic regularity can be arranged while respecting any
open conditions on a regular cubic or quartic configuration. -/
theorem dense_generic {P : Collision n} (h : P.Ok) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Collision n, Q.Generic ∧ dist Q P < ε := /-impl-/
  Density.dense_generic h hε

/-- Center-of-momentum cubic, irrational collision cosine, is generic. -/
theorem generic_of_cubic_com (P : Collision 3) (h : P.Ok)
    (freq : ∀ i, (P.atLeg i).freq = 1)
    (leaves : (P.leaf 1).dir = -(P.leaf 0).dir)
    (out : P.out.dir = -(P.leaf 2).dir)
    (irr : Irrational ((P.leaf 0).dir ⬝ᵥ (P.leaf 2).dir)) : P.Generic := /-impl-/
  COM.generic P h freq leaves out irr

theorem exists_cubic : ∃ P : Collision 3, P.Generic := /-impl-/ by
  obtain ⟨P, h, _⟩ := dense_generic (Rect.row_ok one_ne_zero one_ne_zero) zero_lt_one
  exact ⟨P, h⟩

namespace StarGate

theorem copies_spec : CopiesSpec (@copies) := /-impl-/
  copies_result

theorem dist_copies : type_of% @copies_spec.dist_copies := @copies_spec.dist_copies
theorem copies_anchor : type_of% @copies_spec.copies_anchor := @copies_spec.copies_anchor
theorem clear_copies : type_of% @copies_spec.clear_copies := @copies_spec.clear_copies
theorem pairGap_copies : type_of% @copies_spec.pairGap_copies := @copies_spec.pairGap_copies

/-- Single cubic: null and pair gaps without perturbation. -/
theorem singleton {K : Scale} {s : ℋ (StarGate 3)} {P : Collision 3}
    (hp : P.Generic) {L : ℋ (Addr → Label)}
    (hone : Ev (∃ i, s.keys = {i} ∧ s.collision L i = P)) :
    Clear K s.recipe s.ins s.outs L ∧
    ∀ a b : ℋ Addr, Ev (a ∈ s.ins) → Ev (b ∈ s.outs) →
      PairGap K s.recipe (s.ins ∪ s.outs) L a b := /-impl-/
  single_result hp hone

/-- Detector: two disjoint cubics. -/
theorem dense_pair {P Q : Collision 3} (hp : P.Ok) (hq : Q.Ok)
    (sep : ∀ i j, (P.atLeg i).dir ≠ (Q.atLeg j).dir)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Addr → Label, dist (pair.collision L [0]) P < ε ∧
      dist (pair.collision L [1]) Q < ε ∧
      ∀ K : Scale, Clear K pair.recipe pair.ins pair.outs L := /-impl-/
  Detector.result hp hq sep hε

end StarGate

namespace Grid

theorem grid_spec : Spec model labels := /-impl-/
  result

theorem model_ok : type_of% @grid_spec.model_ok := @grid_spec.model_ok
theorem dist_labels : type_of% @grid_spec.dist_labels := @grid_spec.dist_labels
theorem clear_labels : type_of% @grid_spec.clear_labels := @grid_spec.clear_labels

end Grid

theorem tweak_spec : TweakSpec tweak := /-impl-/
  Tuner.spec

theorem tweak_range : type_of% @tweak_spec.tweak_range := @tweak_spec.tweak_range
theorem printGap_tweak : type_of% @tweak_spec.printGap_tweak := @tweak_spec.printGap_tweak

/-- Simultaneous transversality using the same two link maps for each
triple in a finite family. -/
theorem exists_transv (s : Finset Step) (hok : ∀ p ∈ s, p.Ok) :
    ∃ U V : Mat 3, (U 2 = Mat.one 3 2 ∧ U.det = 1) ∧
      (V 2 = Mat.one 3 2 ∧ V.det = 1) ∧
      ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, ∀ pq qr : Tx, pq.A = U → qr.A = V →
        Triple.det ⟨p, q, r, pq, qr⟩ ≠ 0 := /-impl-/
  Transverse.exists_transv s hok

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far
