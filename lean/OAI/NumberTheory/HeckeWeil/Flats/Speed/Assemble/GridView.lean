module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Lengths
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Hide

/-!
# Viewing cell inputs on the splice layout
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
variable {c : Scale} {s : Stage c}

/-- View each trail with
* direct variable at owner center
* opposite-path variables on edge points
* plus the innermost (index zero) also seen at owner center.
-/
def hidden (s : Stage c) : View (Point c.k) (Hidden s) :=
  View.pi fun l =>
    (View.atom (center l.1) _).prod (View.pi fun j =>
      joint (edge l j) (if j = 0 then center l.1 else edge l j) _)

def tailFee (l : Line s) : ℝ := X l * s.src.B

lemma bits (s : Stage c) : Nat.clog 2 (Nat.card s.Bundle) = s.src.B := by
  rw [Nat.card_fun, show Nat.card Bool = 2 by simp, Nat.clog_pow _ _ (by decide)]
  oom

/-- Cost allowance for summing over segment variables. Only the innermost
variable on each line needs joint visibility at distinct points; for
segments incident with terminals we'll pay separately for equality checks. -/
lemma hide (s : Stage c) :
    Hide (hidden s) (∑ l : Line s, tailFee l) := by
  apply Hide.pi; intro l
  rw [← zero_add (tailFee l)]
  apply Hide.prod (Hide.atom _ _)
  refine (Hide.pi (fun _ => Hide.edge _ _ _)).mono ?_
  rw [Fintype.sum_eq_single 0]
  · rw [ite_eq_left rfl, edge_center, bits, tailFee]
  · intro i ne
    rw [ite_eq_right ne, dist_self, zero_mul]

lemma output_read (a : s.Pos) (t : Tip c.k) :
    (hidden s).Has (center a) (fun h => output h a t) := by
  intro h h' rel
  have r := rel (a, t.2)
  simp only [output]
  split
  · exact r.1 rfl
  · exact (r.2 0).2 (ite_eq_left rfl).symm

lemma edge_read (l : Line s) (j : Fin (s.Q + 1)) :
    (hidden s).Has (edge l j) (fun h => (h l).2 j) := by
  intro h h' rel
  exact ((rel l).2 j).1 rfl

lemma port_read (a : s.Pos) (t : Tip c.k) :
    (hidden s).Has (s.layout.contact t + center a) (fun h => ports h a t) := by
  intro h h' rel
  funext q
  apply edge_read
  rw [edge_contact]
  exact rel

variable (π : c.Partition) {r : Rep s.src}
  (cmd : s.Pos → Command s.src r.key) (z : c.Tick → c.Setting)

def gather (x : c.Tick → c.Socket) : s.GridInput r :=
  fun a => (cmd a).frame (populate z x)

lemma input_read (a : s.Pos) (t : Tip c.k) :
    (s.farView π).Has (s.terminal t) (fun x => input π (gather cmd z x) a t) := by
  intro x x' rel
  funext m
  exact congrFun (rel (pole t) rfl ((cmd a).read m.1) (π.symm (t, m.2.1), m.2.2.1)
    (by simp [Scale.slotPole])) m.2.2.2

/-- The cell inputs are read when translated to the cell center. -/
lemma cell_read (a : s.Pos) :
    ((s.cellView r).map (fun y => y + center a)).comap
      (fun p : (c.Tick → c.Socket) × Hidden s => image π (gather cmd z p.1) p.2 a) ≤
      (s.farView π).prod (hidden s) := by
  intro _ p p' rel y e
  subst e
  constructor
  · rintro rfl
    simp only [zero_add] at rel
    refine Prod.ext rfl (funext fun u => Prod.ext rfl (funext fun i => funext fun j => ?_))
    exact congrFun (output_read a (π i.1).1 rel.2) _
  · rintro t rfl
    exact port_read a t rel.2

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
