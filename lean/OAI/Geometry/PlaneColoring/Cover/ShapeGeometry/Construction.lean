module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.PodCells
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.ConvexWheel
public import OAI.Geometry.PlaneColoring.Cover.WheelBase.LabelPeriod
public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.BoundaryPropagation
public import OAI.Geometry.PlaneColoring.Cover.CellTangents

/-!
Constructing wheels and pods along chains of knots.
-/

public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

open Set Filter _root_.Topology

/-!
## Extracting a pod from a mixed chain

Three-step comparisons force sign period three on this six-cycle, with two
possible sign patterns up to shift.
-/

section

open OAI.Combinatorics.DegreeTwo

private lemma normalize {s : ℤ → Prop} (mix : ¬ ∀ i j, s i ↔ s j)
    (per : ∀ i, s (i+3) ↔ s i) :
    ∃ i, (s (i+2) ↔ s i) ∧ (s (i+1) ↔ ¬s i) := by
  have : ∃ i, ¬(s i ↔ s (i+1)) := by
    by_contra! h
    exact mix fun i j => ⟨fun hi => step_ind h hi j, fun hj => step_ind h hj i⟩
  obtain ⟨i,h⟩ := this
  by_cases g : s (i+2) ↔ s i
  · exact ⟨i,g,by tauto⟩
  refine ⟨i+2,?_,?_⟩
  · rw [show i+2+2 = i+1+3 by omega, per]
    tauto
  · rw [show i+2+1 = i+3 by omega, per]
    tauto

variable {H : Cover} [H.Knots] [H.Ribbon] (g : H.Chain)

omit [H.Knots] in
private lemma pos_iff (i : ℤ) :
    g.pos (i+1) ↔ dist (g i).x (g (i+3)).x < 1 := by
  obtain ⟨_,_,hp,hn⟩ := Ribbon.triple_dists g i
  exact ⟨hp,fun h => by_contra fun n => h.not_ge (hn n).le⟩

private lemma period_three (six : g.period = 6) (i : ℤ) :
    g.pos (i+3) ↔ g.pos i := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  rw [show k+1+3 = k+3+1 by omega, pos_iff, pos_iff,
    show k+3+3 = k+g.period by rw [six]; omega, g.periodic, dist_comm]

private lemma pattern (six : g.period = 6) (h₂ : g.pos 2 ↔ g.pos 0)
    (h₁ : g.pos 1 ↔ ¬g.pos 0) : ∃ P : Pattern H, P.root = g 0 := by
  classical
  let ear := fun b : Bool => cond b (g 4) (g 2)
  let leg := fun b : Bool => cond b (g 5) (g 1)
  let i := decide (g.pos 0)
  have hi : g.pos 0 ↔ i = true := decide_eq_true_iff.symm
  have neg : g.pos 1 ↔ i ≠ true := h₁.trans hi.not
  have e : g 6 = g 0 := (g.eq_iff_modEq ..).mpr (by rw [six]; decide)
  refine ⟨⟨g 0,g 3,ear,leg,i,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · exact Bool.injective_iff.mpr (g.nonbacktracking 3)
  · refine Bool.injective_iff.mpr ?_
    exact show g 1 ≠ g 5 from (g.eq_iff_modEq ..).not.mpr (by rw [six]; decide)
  · rintro (_|_)
    · exact g.adj 0
    · rw [← e]; exact (g.adj 5).symm
  · rintro (_|_)
    · exact g.adj 1
    · exact (g.adj 4).symm
  · rintro (_|_)
    · exact g.adj 2
    · exact (g.adj 3).symm
  · rintro (_|_)
    · exact hi
    · rw [← e]
      exact (g.adj 5).ntie.toCTie.npos_symm.symm.trans
        ((period_three g six 2).trans (h₂.trans hi))
  · rintro (_|_)
    · exact neg
    · exact (g.adj 4).ntie.toCTie.npos_symm.symm.trans ((period_three g six 1).trans neg)
  · rintro (_|_)
    · exact h₂.trans hi
    · exact (g.adj 3).ntie.toCTie.npos_symm.symm.trans ((period_three g six 0).trans hi)

lemma exists_pod_mixed (mix : ¬ ∀ i j, g.pos i ↔ g.pos j) :
    ∃ (Q : PodCore H) (i : ℤ), Q.root = g i := by
  have six := (Ribbon.ribbon g).resolve_right mix
  obtain ⟨i,h₂,h₁⟩ := normalize mix (period_three g six)
  have p (k) : Cover.Chain.pos (g.shift i) k ↔ g.pos (i+k) := by
    simp only [Cover.Chain.pos,Walk.shift_apply,← add_assoc]
  obtain ⟨P,hp⟩ := pattern (g.shift i) (by rw [Walk.shift_period,six])
    (by rwa [p,p,add_zero]) (by rwa [p,p,add_zero])
  obtain ⟨Q,hq⟩ := P.exists_pair
  exact ⟨Q,i+0,hq.trans hp⟩

end

/-!
## Each knot is a vertex
-/

theorem mkTiled (H : Cover) [H.Good] [H.HasParity] [H.Knots] [H.Ribbon] : Tiled H := by
  apply sh_from_chain
  intro g
  by_cases h : ∀ i j, g.pos i ↔ g.pos j
  · obtain ⟨S,rfl⟩ := Spokes.make g h
    obtain ⟨W,e⟩ := S.wheel.sh_upgrade
    refine ⟨.inl W,0,?_⟩
    change S.g 0 ∈ W.verts
    rw [e]
    exact S.wheel.vert_mem 0
  · obtain ⟨P,i,e⟩ := exists_pod_mixed g h
    exact ⟨.inr P,i,e ▸ (show P.root ∈ P.verts ∪ P.mate.verts from .inl P.root_mem)⟩

/-!
## Assembly of shape laws
-/

section

variable {H : Cover} [H.Knots] {P Q : Pod H}

private lemma roots_unique (e : P.root.x = Q.root.x)
    (e' : P.partner.root.x = Q.partner.root.x) : P = Q := by
  by_contra ne
  have j := pair_junction e ne
  have f : P.foot = Q.foot := by rw [Pod.foot,e,e']
  obtain ⟨pos,_,_,t,_⟩ := P.sh_foot (P.double_typeI j.double)
  obtain ⟨_,_,_,t',_⟩ := Q.sh_foot (Q.double_typeI j.symm.double)
  rw [← f] at t'
  exact (dist_pos.mp pos).symm (j.singleton
    (P.side_K P.base_mem (P.base.sh_body_trace t))
    (Q.side_K Q.base_mem (Q.base.sh_body_trace t')))

variable [H.Good] [H.HasParity]

private lemma kept_transfer (e : P.root.x = Q.root.x) (kp : P.Kept) : Q.Kept := by
  by_contra nq
  obtain ⟨W,s⟩ := Q.not_kept.mp nq
  exact disjoint_left.mp (disjoint_kept (Shape.kept_wheel W) kp Shape.wheel_ne_pod)
    (s (Q.sh_vertex Q.root_mem)) (e ▸ P.sh_vertex P.root_mem)

private lemma same_root (e : P.root.x = Q.root.x) (ne : P ≠ Q) :
    H.Double P.root.x ∧ P.center = Q.fill ∧ (P.Kept ↔ Q.Kept) :=
  let j := pair_junction e ne
  ⟨j.double, j.symm.read Q.root_narrow, kept_transfer e, kept_transfer e.symm⟩

variable (H)

private theorem laws [Tiled H] : H.Shapes where
  vertex := Tiled.exists_unique_vertex
  side := Tiled.side
  locallyFinite := locallyFinite H
  vertex_front := fun s => s.sh_vertex_front
  crown_vertex := fun s => s.sh_crown_vertex
  center_front := fun s => s.sh_center_front
  confined := fun s => s.sh_confined
  diameter := fun s => s.sh_diam
  tangent := fun s => s.sh_tangent
  side_open := Shape.sh_side_open
  spindle_near := fun s => s.sh_spindle_near
  spindle_far := fun S {_ _} h => S.sh_spindle_far h
  spindle_one := fun s => s.sh_spindle_one
  wheel_convex := fun W => W.sh_convex
  wheel_isolation := fun W {_} hy out _ hx => W.sh_isolation hy out hx
  wheel_single := wheel_single
  wheel_test := wheel_test
  wheel_neighbor := fun W {_ _} five => neighbor W five
  pod_no_crown := fun s => s.sh_no_crown
  pod_foot := fun s => s.sh_foot
  pod_nearest := fun s => s.sh_nearest
  pod_roots_unique := roots_unique
  interior_pod := disjoint_pod
  pod_front_ne := pod_front_ne
  disjoint := disjoint_kept
  finite_contact := Shape.sh_finite_contact
  contact_side := fun ks kt side t => contact_side ks kt side t
  contact_open := contact_open
  arc_no_blocker := fun k {_ _} t hp => k.sh_no_blocker t hp
  double_root := double_root
  vertex_eq := Shape.sh_vertex_eq
  root_exists := root_exists
  double_mate := double_mate
  same_root := same_root

theorem models [H.Ribbon] : H.Shapes :=
  letI := mkTiled H
  laws H

end

end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
