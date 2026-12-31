module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Splice

/-!
# Splicing recipes

Constructing a composite step from the first step (`a`) and later step (`b`),
as in K budget splitting. Ultimate inputs:
`count` copies of the inputs to step a; the other inputs to step b.
Shorthands local to the construction (e.g., `x.a`, `x.b`, `x.K`, `x.I`).

The routes of records to the result are `sendA` (one per copy), `sendB`
(from the step b result); to send all copies of an A record, use `many`.
The composite result is exactly the B result after sending by `sendB`,
plus the extra writes; `combine_q`, `combine_cap`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

/-!
## Substitution and synchronization of recipes

Construction of the combined step in K's splitting argument.
The extra writes `Addon` are left arbitrary here.
-/

section

namespace Law.Splice

variable {l : Law special} (x : Splice l)

abbrev count := x.later.count
abbrev K := Fin x.count
abbrev a := x.base.step
abbrev b := x.later.step

/-! ## Inputs and projections -/

abbrev I := (x.K × x.base.I) ⊕ x.later.I
abbrev inp : x.I → Bundle V :=
  Sum.rec (fun p => x.base.u p.2) x.later.other

lemma gen : ∀ i, Generated special (x.inp i).file :=
  Sum.rec (fun p => x.base.generated p.2) x.later.generated

def peek (b : x.b.L) (k : x.K) : x.a.L :=
  x.b.pr (.inl k) b

lemma full : Function.Surjective x.peek := by
  intro f
  obtain ⟨b, h⟩ := x.b.proj.surjective (Sum.rec f (fun _ => Classical.ofNonempty))
  exact ⟨b, funext fun k => congrFun h (.inl k)⟩

def proj : x.b.L ≃ ∀ i, (x.inp i).file.L where
  toFun b :=
    Sum.rec (fun p => x.a.pr p.2 (x.peek b p.1)) (fun j => x.b.pr (.inr j) b)
  invFun f :=
    x.b.proj.symm (Sum.rec
      (fun k => x.a.proj.symm (fun i => f (.inl (k, i))))
      (fun j => f (.inr j)))
  left_inv b := by
    apply x.b.proj.injective
    rw [Equiv.apply_symm_apply]
    apply funext
    rintro (k|j)
    · exact x.a.proj.symm_apply_apply (x.peek b k)
    rfl
  right_inv f := by
    apply funext
    rintro (⟨k, i⟩|j) <;>
      simp [Step.pr, peek]

/-- Information available in the composite recipe. -/
def funds : Code x.b.L :=
  ⨆ i, (x.inp i).port.code.pull (fun b => x.proj b i)

lemma funds_a (k : x.K) : x.a.credit.pull (fun b => x.peek b k) ≤ x.funds := by
  rw [Step.credit, code_pull_iSup]
  exact iSup_le fun i => le_iSup (fun i =>
    (x.inp i).port.code.pull (fun b => x.proj b i)) (.inl (k, i))

lemma funds_b : x.b.credit ≤ x.funds := by
  apply iSup_le
  rintro (k|j)
  · exact (Code.pull_mono (x.base.reads _ x.mem) _).trans (x.funds_a k)
  · exact le_iSup (fun i => (x.inp i).port.code.pull (fun b => x.proj b i)) (.inr j)

/-! ## Scales

All ultimate inputs parallel; the first recipe's fresh scales once
(synchronizing its copies), then the second recipe's fresh scales,
then a final fresh scale.
-/

abbrev tip := x.b.tail.before (Frame.seq 1)
abbrev tail := x.a.tail.before x.tip
abbrev frame := (Step.base x.inp).before x.tail

def ta : x.a.tail.C → x.tail.C := Sum.inl
def tb (c : x.b.tail.C) : x.tail.C := .inr (.inl c)

def new : x.tail.C → x.frame.C := Sum.inr
def old (i : x.I) (c : (x.inp i).file.A.C) : x.frame.C := .inl ⟨i, c⟩

def oldA (k : x.K) : x.a.frame.C → x.frame.C :=
  Sum.elim (fun p => x.old (.inl (k, p.1)) p.2) (x.new ∘ x.ta)

lemma strict_old (i : x.I) (c d) (h : (x.inp i).file.A.lt c d) :
    x.frame.lt (x.old i c) (x.old i d) :=
  Frame.Parallel.earlier i h

lemma injective_oldA (k : x.K) : Function.Injective (x.oldA k) := by
  rintro (⟨i, c⟩|c) (⟨j, d⟩|d) h
  · cases h; rfl
  · cases h
  · cases h
  · cases h; rfl

lemma strict_oldA (k : x.K) (c d) (h : x.a.frame.lt c d) :
    x.frame.lt (x.oldA k c) (x.oldA k d) := by
  cases c <;> cases d
  · obtain ⟨i, h⟩ := h
    exact x.strict_old (.inl (k, i)) _ _ h
  · trivial
  · exact False.elim h
  · exact h

def oldB (i : x.outer.I) : (x.outer.u i).file.A.C → x.frame.C :=
  Sum.rec x.oldA (fun j => x.old (.inr j)) i

/-- Even tip scales are later than all copied inputs. -/
lemma late (i : x.outer.I) (c) (d : x.tip.C) :
    x.frame.lt (x.oldB i c) (x.new (.inr d)) := by
  cases i
  · cases c <;> trivial
  · trivial

def wire : x.b.frame.C → x.frame.C :=
  Sum.elim (fun p => x.oldB p.1 p.2) (x.new ∘ x.tb)

lemma strict_wire (c d) (h : x.b.frame.lt c d) :
    x.frame.lt (x.wire c) (x.wire d) := by
  cases c <;> cases d
  · obtain ⟨i, h⟩ := h
    cases i with
    | inl k => exact x.strict_oldA k _ _ h
    | inr j => exact x.strict_old (.inr j) _ _ h
  · exact x.late _ _ _
  · exact False.elim h
  · exact h

/-! ## Routes -/

def cutLoc : Dial x.a.tail.C :=
  x.base.loc _ x.mem

/-- Net translation to apply to the first result in this copy. -/
def target (k : x.K) : Dial x.tail.C :=
  Dial.wire x.tb (x.b.pos (.inl k)) - Dial.wire x.ta x.cutLoc

def freshA (k : x.K) : Route x.a.tail.C x.a.L x.tail.C x.b.L :=
  ⟨x.ta, fun b => x.peek b k, x.target k⟩

def freshB : Route x.b.tail.C x.b.L x.tail.C x.b.L :=
  ⟨x.tb, id, 0⟩

def sendA (k : x.K) : Route x.a.frame.C x.a.L x.frame.C x.b.L :=
  ⟨x.oldA k, fun b => x.peek b k, Dial.wire x.new (x.target k)⟩

def sendB : Route x.b.frame.C x.b.L x.frame.C x.b.L :=
  ⟨x.wire, id, 0⟩

lemma sendAB (k : x.K) :
    (x.b.leg (.inl k)).via x.sendB = x.sendA k := by
  unfold Route.via sendA
  congr 1
  change Dial.wire x.wire (x.b.offset (.inl k)) + 0 = _
  rw [add_zero, Step.offset]
  change Dial.wire x.wire (_ - Dial.wire _ x.cut.rod.y) = _
  rw [← x.base.loc_eq _ x.mem]
  rfl

def edge : Route x.tail.C x.b.L x.frame.C x.b.L :=
  ⟨x.new, id, 0⟩

lemma edgeA (k : x.K) :
    (x.freshA k).via x.edge = x.a.edge.via (x.sendA k) := by
  unfold Route.via
  congr 1
  exact add_comm _ 0

lemma edgeB : x.freshB.via x.edge = x.b.edge.via x.sendB := rfl

/-! ## The combined recipe -/

structure Addon where
  extras : Quiver V x.tail.C x.b.L
  reads : extras.Reads x.funds

def positions : x.I → Dial x.tail.C :=
  Sum.elim (fun p => Dial.wire x.ta (x.a.pos p.2) + x.target p.1)
    (fun j => Dial.wire x.tb (x.b.pos (.inr j)))

abbrev combine (z : x.Addon) : Step x.inp where
  L := x.b.L
  proj := x.proj
  tail := x.tail
  total := x.a.total.before (x.b.total.before (Frame.total_seq _))
  pos := x.positions
  added := (∑ᶠ k, (x.freshA k).route x.a.added) + x.freshB.route x.b.added + z.extras
  reads := by
    refine reads_both (reads_both ?_ ?_) z.reads
    · exact reads_fin _ _ fun k => (x.freshA k).reads x.a.reads (x.funds_a k)
    · exact x.freshB.reads x.b.reads x.funds_b

lemma legA (z : x.Addon) (k : x.K) (i) :
    (x.combine z).leg (.inl (k, i)) = (x.a.leg i).via (x.sendA k) := by
  unfold Route.via Step.leg
  congr 1
  -- Displacement through the fresh-slot block.
  change Dial.wire x.new (Dial.wire x.ta (x.a.pos i)) +
    Dial.wire x.new (x.target k) - _ = _
  rw [add_sub_right_comm]
  rfl

lemma legB (z : x.Addon) (j : x.later.I) :
    (x.combine z).leg (.inr j) = (x.b.leg (.inr j)).via x.sendB := by
  unfold Route.via Step.leg
  congr 1
  exact (add_zero _).symm

end Law.Splice

end

/-!
## Accounting for the records in a splice
-/

section

namespace Law.Splice

variable {l : Law special} (x : Splice l) (z : x.Addon)

/-- Send all copies to the result. -/
def many : Quiver V x.a.frame.C x.a.L →+ Quiver V x.frame.C x.b.L where
  toFun q := ∑ᶠ k, (x.sendA k).route q
  map_zero' := by simp
  map_add' p q := by simp_rw [map_add]; exact fin_both _ _

lemma many_mono : Monotone x.many :=
  fun _ _ h => fin_mono (fun k => (x.sendA k).mono h)

lemma part_many (k) (q) : (x.sendA k).route q ≤ x.many q :=
  part_fin (fun k => (x.sendA k).route q) k

lemma combine_added :
    (x.combine z).added =
      (∑ᶠ k, (x.freshA k).route x.a.added) + x.freshB.route x.b.added + z.extras := rfl

lemma outputs :
    (x.combine z).outputs =
      x.many x.a.outputs + x.sendB.route x.b.outputs + x.edge.route z.extras := by
  change x.edge.route (x.combine z).added = _
  rw [combine_added, map_add, map_add, Route.finsum, Step.outputs_route, Step.outputs_route]
  apply congrArg (· + _)
  refine congrArg₂ (· + ·) (finsum_congr fun k => ?_) ?_
  · rw [Route.route_route, edgeA, Route.route_route]
  · rw [Route.route_route, edgeB, Route.route_route]

/-- Records passing through the right inputs. -/
def throughR (f : ∀ b : Bundle V, Quiver V b.file.A.C b.file.L) :=
  ∑ᶠ i, x.sendB.route ((x.b.leg (.inr i)).route (f (x.later.other i)))

lemma combine_legs (f : ∀ b : Bundle V, Quiver V b.file.A.C b.file.L) :
    (∑ᶠ i, ((x.combine z).leg i).route (f (x.inp i))) =
      x.many (∑ᶠ i, (x.a.leg i).route (f (x.base.u i))) + x.throughR f := by
  rw [fin_split, finsum_prod]
  refine congrArg₂ (· + ·) (finsum_congr fun k => ?_) (finsum_congr fun i => ?_)
  · rw [Route.finsum]
    refine finsum_congr fun i => ?_
    rw [legA, Route.route_route]
  · rw [legB, Route.route_route]

lemma outer_legs (f : ∀ b : Bundle V, Quiver V b.file.A.C b.file.L) :
    x.sendB.route (∑ᶠ i, (x.b.leg i).route (f (x.outer.u i))) =
      x.many (f x.cut.bundle) + x.throughR f := by
  rw [Route.finsum, fin_split]
  apply congrArg (· + _)
  refine finsum_congr fun k => ?_
  rw [Route.route_route, sendAB]

/-- Step file is exactly the later step re-wired + extras. -/
lemma combine_q :
    (x.combine z).file.q = x.sendB.route x.b.file.q + x.edge.route z.extras := by
  have a : (x.combine z).incoming = x.many x.a.incoming + x.throughR (fun b => b.file.q) :=
    x.combine_legs z (fun b => b.file.q)
  have b : x.sendB.route x.b.incoming = x.many x.a.file.q + x.throughR (fun b => b.file.q) :=
    x.outer_legs (fun b => b.file.q)
  rw [Step.file_q, a, outputs, Step.file_q, map_add, b, Step.file_q, map_add]
  ac_rfl

lemma sendB_le : x.sendB.route x.b.file.q ≤ (x.combine z).file.q := by
  rw [combine_q]
  exact le_self_add

lemma send_pass (k : x.K) (r : Rod V x.a.frame.C x.a.L) :
    x.sendB.pass ((x.b.leg (.inl k)).pass r) = (x.sendA k).pass r := by
  rw [Route.pass_pass, sendAB]

lemma many_le : x.many x.a.file.q ≤ (x.combine z).file.q := by
  refine le_trans ?_ ((x.sendB.mono x.b.incoming_le).trans (x.sendB_le z))
  rw [Step.cargo, x.outer_legs (fun b => b.file.q)]
  exact le_self_add

lemma sendA_le (k) : (x.sendA k).route x.a.file.q ≤ (x.combine z).file.q :=
  (x.part_many k _).trans (x.many_le z)

def portsR := x.throughR (fun b => {b.port})

lemma ports :
    (x.combine z).ports = x.many x.a.ports + x.portsR := by
  rw [Step.ports_eq, Step.ports_eq]
  exact x.combine_legs z (fun b => {b.port})

lemma portsB :
    x.sendB.route x.b.ports = x.many {x.cut.rod} + x.portsR := by
  rw [Step.ports_eq]
  exact x.outer_legs (fun b => {b.port})

lemma total_inp (h : Bundle V → ℝ) :
    (∑ᶠ i, h (x.inp i)) = x.count * (∑ᶠ i, h (x.base.u i)) + ∑ᶠ i, h (x.later.other i) := by
  rw [fin_split, finsum_prod, ← fin_rep]

lemma total_outer (h : Bundle V → ℝ) :
    (∑ᶠ i, h (x.outer.u i)) = x.count * h x.cut.bundle + ∑ᶠ i, h (x.later.other i) := by
  rw [fin_split, ← fin_rep]

lemma combine_cap :
    (x.combine z).file.cap = x.b.file.cap + z.extras.cost := by
  have b : x.b.file.cap =
      (x.count * x.a.file.cap + _) + x.b.added.cost :=
    congrArg (· + _) (x.total_outer fun b => b.file.cap)
  rw [b]
  simp only [Step.file]
  rw [x.total_inp (fun b => b.file.cap), Quiver.cost_add, Quiver.cost_add, Quiver.cost_finsum]
  simp_rw [Route.cost]
  rw [fin_rep, mul_add]
  ac_rfl

lemma combine_expense (phi : (x.combine z).file.phi = x.b.file.phi) :
    (x.combine z).expense = x.count * x.a.expense + x.b.expense := by
  simp only [Step.expense]
  rw [phi, x.total_inp (fun b => b.file.phi), x.total_outer (fun b => b.file.phi), mul_sub]
  change _ = _ + (x.b.file.phi - (x.count * x.a.file.phi + _))
  abel

end Law.Splice

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
