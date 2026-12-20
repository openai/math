module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble.Grid

/-!
# Splicing through the opposite half-row
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble

open scoped Classical

namespace Splice
variable {c : Scale}

/-- A pair of rail bundles: owner and axis -/
@[oom_inline] abbrev Line (s : Stage c) := s.Pos × Fin c.k

/-- Variables to contract for one pair:
direct from the same-side terminal; and the path
`0, 1, ..., Q` to the opposite terminal via Q catalyst cells.
Variable `j+1` is tied to variable `j` if the corresponding
catalyst cell returns its catalyst. -/
@[oom_inline] abbrev Trail (s : Stage c) :=
  s.Bundle × (Fin (s.Q + 1) → s.Bundle)

@[oom_inline] abbrev Hidden (s : Stage c) := Line s → Trail s

variable {s : Stage c}

def side (l : Line s) := (l.1 l.2).1
def friend (l : Line s) : Tip c.k := (side l, l.2)
def other (l : Line s) : Tip c.k := (!(side l), l.2)

/-- Opposite position, used in both directions:
* from owner to catalyst cell in the path at index q
* at a catalyst cell indexing the owners visiting it -/
def across (a : s.Pos) (i : Fin c.k) (q : Fin s.Q) : s.Pos :=
  Function.update a i (!(a i).1, q)

lemma across_eq (a : s.Pos) (i : Fin c.k) (q : Fin s.Q) :
    across a i q i = (!(a i).1, q) := Function.update_self ..

lemma across_back (a : s.Pos) (i : Fin c.k) (q : Fin s.Q) :
    across (across a i q) i (a i).2 = a := by
  simp [across]

/-- Outer tip takes `j+1`, inner takes `j` -/
def edgeIndex (a : s.Pos) (t : Tip c.k) : Fin (s.Q + 1) :=
  let j := (a t.2).2
  if t.1 = (a t.2).1 then j.succ else j.castSucc

/-- Filling catalysts at position a -/
@[wire_rule] def ports (h : Hidden s) (a : s.Pos) : s.Ports :=
  fun t q => (h (across a t.2 q, t.2)).2 (edgeIndex a t)

lemma path_constant (h : Hidden s)
    (returning : ∀ a i, ports h a (false, i) = ports h a (true, i))
    (l : Line s) (j : Fin (s.Q + 1)) :
    (h l).2 j = (h l).2 (Fin.last s.Q) := by
  induction j using Fin.reverseInduction with
  | last => rfl
  | cast i ih =>
    refine Eq.trans ?_ ih
    rcases l with ⟨a, k⟩
    have e := congrFun (returning (across a k i) k) (a k).2
    simp only [ports, edgeIndex, across_eq, across_back] at e
    cases e' : (a k).1
    · simpa [e'] using e
    · simpa [e'] using e.symm

variable (π : c.Partition) {r : Rep s.src}

/-- A terminal's bundle belonging to a -/
@[wire_rule] def input (y : s.GridInput r) (a : s.Pos) (t : Tip c.k) : s.Bundle :=
  fun m => ((y a).2 m.1).2 (π.symm (t, m.2.1), m.2.2.1) m.2.2.2

/-- Owner's substituted bundle: direct copy for this side,
innermost edge for the other -/
@[wire_rule] def output (h : Hidden s) (a : s.Pos) (t : Tip c.k) : s.Bundle :=
  if t.1 = (a t.2).1 then (h (a, t.2)).1 else (h (a, t.2)).2 0

/-- All inputs assembled for evaluating a cell coefficient -/
@[wire_rule] def image (y : s.GridInput r) (h : Hidden s) (a : s.Pos) :
    s.CellInput r :=
  let f : Frame s.src r.key := ((y a).1, fun u =>
    (((y a).2 u).1, fun i j =>
      output h a (π i.1).1 (u, (π i.1).2, i.2, j)))
  (f, ports h a)

/-- Segment assignment under perfect routing -/
def expected (y : s.GridInput r) : Hidden s :=
  fun l => (input π y l.1 (friend l), fun _ => input π y l.1 (other l))

lemma output_expected (y : s.GridInput r) (a : s.Pos) (t : Tip c.k) :
    output (expected π y) a t = input π y a t := by
  cases t with | mk b i =>
  cases b <;> cases e : (a i).1 <;>
    simp [output, expected, friend, side, other, e]

lemma image_expected (y : s.GridInput r) (a : s.Pos) :
    (image π y (expected π y) a).1 = y a := by
  exact Prod.ext rfl (funext fun u => Prod.ext rfl (funext fun i => funext fun j => by
    simp [image, output_expected, input]))

lemma return_expected (y : s.GridInput r) (a : s.Pos) :
    returnRail (ports (expected π y) a) = 1 := by
  apply ite_eq_left
  intro i
  rfl

/-- Check both endpoints at the terminals -/
@[wire_rule] def link (y : s.GridInput r) (h : Hidden s) (l : Line s) : SignType :=
  (if input π y l.1 (friend l) = (h l).1 then 1 else 0) *
  (if input π y l.1 (other l) = (h l).2 (Fin.last s.Q) then 1 else 0)

def check (y : s.GridInput r) (h : Hidden s) : SignType :=
  ∏ l, link π y h l

lemma check_expected (y : s.GridInput r) : check π y (expected π y) = 1 := by
  simp [check, link, expected]

lemma forced (y : s.GridInput r) (h : Hidden s)
    (nz : (check π y h : ℚ) ≠ 0)
    (ret : ∀ a, returnRail (ports h a) ≠ 0) :
    h = expected π y := by
  funext l
  rw [check, cast_sign_prod] at nz
  have ends := Finset.prod_ne_zero_iff.mp nz l (Finset.mem_univ _)
  unfold link at ends
  split_ifs at ends with f o
  · exact Prod.ext f.symm (funext fun j =>
      (path_constant h (by simpa [returnRail] using ret) l j).trans o.symm)
  all_goals simp at ends

-- large instance terms for the sum over `Hidden`
set_option synthInstance.maxSize 512 in
/-- Wiring identity when returning catalysts -/
lemma collapse (y : s.GridInput r) :
    (∑ h : Hidden s, (check π y h : ℚ) *
      ∏ a, (r.block (image π y h a).1 * returnRail (image π y h a).2))
      = ∏ a, r.block (y a) := by
  rw [Fintype.sum_eq_single (expected π y)]
  · rw [check_expected, SignType.coe_one, one_mul]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [image_expected]
    exact (congrArg (r.block (y a) * ·) (return_expected π y a)).trans (mul_one _)
  · intro h ne
    by_contra nz
    exact ne <| forced π y h (left_ne_zero_of_mul nz) fun a =>
      right_ne_zero_of_mul
        (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) a (Finset.mem_univ _))

end Splice
end OAI.NumberTheory.HeckeWeil.Flats.Speed.Assemble
