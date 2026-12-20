module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Realize
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Upper
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Price
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Pair
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Full

/-!
# Constraint system

There are three kinds of checks in the feasibility problem.

* `cross`: for each ordered pair of distinct slots, undo the twist in
  one slot, and ask for membership in a horizontal strip there plus a
  vertical strip in the other, modulo tail. This is the analogue of
  compatibility on the cross.
* `pair`: the pair diagonal with thin spectator probes.
* `full`: the Frobenius graph on all slots.

The latter two use `Hplus`, and only apply at distribution order zero.

`systemTest` realizes a single uniform test whose rank reads off, up to
corrections, *minus* the dimension of the feasible space `answers`.
For the corrections we have added some padding. Thus the particularly
useful feature is that, in rank comparisons, we will only have to study
the difference

  `dim answers - padH - padV + padTail`.

This will come out nonnegative when charged, and at most minus the
dimension of the tensor of section spaces in vacuum.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable (s : Stage k C q)

inductive Check where
  | cross (i : Pos q) (j : Off i) (a : s.D)
  | pair (j : NegSlot q) (t u : s.Twist)
  | full (t : Pos q → s.Twist)

instance : Fintype s.Check := derive_fintype% _

def read : s.Check → (s.W ι →ₗ[k] U k C q ι)
  | .cross i _ a => (LinearMap.proj a).comp (s.undo i)
  | .pair j t u => (scale (s.pairScale j t u)).comp (LinearMap.proj 0)
  | .full t => (scale (s.fullScale t)).comp (LinearMap.proj 0)

variable (S : Slots k C q ι)

def rel : s.Check → Submodule k (U k C q ι)
  | .cross i j a => s.strips S i j a.room
  | .pair j _ _ => s.pairR j S
  | .full _ => s.fullR S

/-- Feasible space for the constraint system. -/
def answers : Submodule k (s.W ι) :=
  feasible (LinearMap.pi s.read) (s.rel S)

lemma mem_answers {w} : w ∈ s.answers S ↔ ∀ c, s.read c w ∈ s.rel S c :=
  mem_feasible

variable {s S} in
lemma answer_cross {w} (hw : w ∈ s.answers S) {i j : Pos q} (h : i ≠ j) (a : s.D) :
    s.undo i w a ∈ s.strips S i j a.room :=
  (s.mem_answers S).mp hw (.cross i ⟨j,h.symm⟩ a)

def padH (a : s.D) : Submodule k (U k C q ι) :=
  box (fun i => (S i).H) ⊔ s.tail a.room

def padV (a : s.D) : Submodule k (U k C q ι) :=
  box (fun i => (S i).V) ⊔ s.tail a.room

def padding : ℕ :=
  (∑ a, finrank k (s.padH S a)) + ∑ a, finrank k (s.padV S a)

variable (ι) in
def tailDim : ℕ := ∑ a : s.D, finrank k (s.tail (ι := ι) a.room)

def raw : ℕ :=
  finrank k (s.W ι) + ∑ c, finrank k (s.rel S c)

lemma generated_rel (c : s.Check) : Generated (fun t : Scene k C q => s.rel t.S c) := by
  cases c with
  | cross i j a =>
    exact ((Generated.tag_strip i .H).sup (Generated.tag_strip j.val .V)).sup
      (s.tail_generated a.room)
  | pair j _ _ => exact s.pairR_generated j
  | full _ => exact s.fullR_generated

lemma read_plug (v : Pos q → ι → C) (c : s.Check) (w : s.W Unit) :
    plug v (s.read c w) = s.read c (plugAll v w) := by
  have leg (x : s.W Unit) (a) : plugAll v x a = plug v (x a) := rfl
  have bag (x : s.W Unit) (a) :
      plug v (s.atBag a x) = s.atBag a (plugAll v x) := by
    unfold atBag; split
    · rfl
    · simp
  have unit (i) (x : s.W Unit) :
      plugAll v (s.unitShift i x) = s.unitShift i (plugAll v x) := by
    funext a
    simp only [leg, unit_apply, Pi.add_apply, lower_apply, map_add, map_sum, plug_scale, bag]
  cases c with
  | cross i _ a =>
    have pw (n : ℕ) : plugAll v ((s.unitShift i ^ n) w) = (s.unitShift i ^ n) (plugAll v w) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', End.mul_apply, unit, ih, End.mul_apply]
    exact congrFun (pw _) a
  | pair _ _ _ => exact plug_scale _ _ _
  | full _ => exact plug_scale _ _ _

theorem systemTest [FiniteDimensional k C] :
    ∃ T : Test C q, ∀ {ι : Type} [Fintype ι] (S : Slots k C q ι),
      T.rank S + finrank k (s.answers S) = s.raw S + s.padding S := by
  let f (ι : Type) : s.W ι →ₗ[k] (s.Check ⊕ (s.D ⊕ s.D) → U k C q ι) :=
    LinearMap.pi (Sum.elim s.read (fun _ => 0))
  let R (t : Scene k C q) :=
    Sum.elim (s.rel t.S) (Sum.elim (s.padH t.S) (s.padV t.S))
  have hp (ι : Type) (v : Pos q → ι → C) (x) :
      plugAll v (f Unit x) = f ι (plugAll v x) := by
    funext c
    cases c with
    | inl c => exact s.read_plug v c x
    | inr _ => exact (plug v).map_zero
  have hr (c) : Generated (fun t => R t c) := by
    rcases c with c | (a | a)
    · exact s.generated_rel c
    · exact (Generated.tags (fun _ => .H)).sup (s.tail_generated a.room)
    · exact (Generated.tags (fun _ => .V)).sup (s.tail_generated a.room)
  obtain ⟨T, hT⟩ := realize f R hp hr
  refine ⟨T, ?_⟩
  intro ι _ S
  let t : Scene k C q := ⟨ι, S⟩
  have e : s.answers S = feasible (f ι) (R t) := by
    ext
    simp [mem_answers, mem_feasible, f, R, t]
  rw [e, hT t, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]
  rfl

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
