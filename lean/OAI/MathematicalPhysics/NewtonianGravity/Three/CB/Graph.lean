module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

/-- Branch separation requirements for instructions in `α`. -/
class Sep (α : Type) where
  split : α → α → Prop
  join : α → α → Prop

/-- A finite graph with input and output ports `I`, `O`. At each node
(or port) outgoing edges are separated; similarly incoming edges.

`N` is the set of internal nodes. No edge points to an input or
comes from an output. Here finiteness concerns the internal nodes
and edges (external port types will also be finite in applications). -/
structure Graph (α : Type) [Sep α] (I O : Type) where
  N : Type
  E : Type
  [finN : Finite N]
  [finE : Finite E]
  src : E → I ⊕ N
  dst : E → O ⊕ N
  lab : E → α
  split : ∀ ⦃e e'⦄, e ≠ e' → src e = src e' → Sep.split (lab e) (lab e')
  join : ∀ ⦃e e'⦄, e ≠ e' → dst e = dst e' → Sep.join (lab e) (lab e')

namespace Graph

attribute [instance] finN finE

variable {α β : Type} [Sep α] [Sep β] {I O I' O' M J : Type}

/-- Nonempty paths. -/
inductive Trace (g : Graph α I O) : I ⊕ g.N → O ⊕ g.N → List α → Prop
  | edge (e : g.E) : g.Trace (g.src e) (g.dst e) [g.lab e]
  | join {x y u v n} (h : g.Trace x (.inr n) u) (h' : g.Trace (.inr n) y v) :
      g.Trace x y (u ++ v)

/-- Path from input to output. -/
@[expose] def Path (g : Graph α I O) (i : I) (o : O) (u : List α) : Prop :=
  g.Trace (.inl i) (.inl o) u

/-! ## One-step graphs -/

/-- Instructions with no internal nodes. -/
@[expose] def atom {E : Type} [Finite E]
    (src : E → I) (dst : E → O) (lab : E → α)
    (split : ∀ ⦃e e'⦄, e ≠ e' → src e = src e' → Sep.split (lab e) (lab e'))
    (join : ∀ ⦃e e'⦄, e ≠ e' → dst e = dst e' → Sep.join (lab e) (lab e')) :
    Graph α I O where
  N := Empty
  E := E
  src := .inl ∘ src
  dst := .inl ∘ dst
  lab := lab
  split _ _ ne h := split ne (Sum.inl.inj h)
  join _ _ ne h := join ne (Sum.inl.inj h)

theorem path_atom {E : Type} [Finite E] {src : E → I} {dst : E → O} {lab : E → α}
    {split join} (e : E) :
    (atom src dst lab split join).Path (src e) (dst e) [lab e] :=
  Trace.edge (g := atom src dst lab split join) e

/-- Independent instructions in parallel. -/
def single [Finite I] (a : I → α) : Graph α I I :=
  atom id id a (fun _ _ ne h => (ne h).elim) (fun _ _ ne h => (ne h).elim)

theorem path_single [Finite I] (a : I → α) (i : I) : (single a).Path i i [a i] :=
  path_atom i

/-! ## Wire

Glue outputs to inputs (using any partial bijection), and assign external
ports. Ports not needed may be terminated in dead ends. We use `M` new
internal nodes and require injectivity separately for inputs and outputs.
-/

open Function

abbrev wire [Finite M] (g : Graph α I O)
    (a : I ↪ I' ⊕ M) (b : O ↪ O' ⊕ M) : Graph α I' O' where
  N := M ⊕ g.N
  E := g.E
  src := Equiv.sumAssoc _ _ _ ∘ Sum.map a id ∘ g.src
  dst := Equiv.sumAssoc _ _ _ ∘ Sum.map b id ∘ g.dst
  lab := g.lab
  split _ _ ne h := g.split ne <|
    a.injective.sumMap injective_id ((Equiv.sumAssoc _ _ _).injective h)
  join _ _ ne h := g.join ne <|
    b.injective.sumMap injective_id ((Equiv.sumAssoc _ _ _).injective h)

private theorem Trace.wire [Finite M] {g : Graph α I O} {x y u} (h : g.Trace x y u)
    (a : I ↪ I' ⊕ M) (b : O ↪ O' ⊕ M) :
    (g.wire a b).Trace
      (Equiv.sumAssoc _ _ _ (Sum.map a id x))
      (Equiv.sumAssoc _ _ _ (Sum.map b id y)) u := by
  induction h with
  | edge e => exact .edge (g := g.wire a b) e
  | @join _ _ _ _ n _ _ ih ih' => exact .join (n := Sum.inr n) ih ih'

private theorem assoc_inl (z : I ⊕ J) :
    Equiv.sumAssoc I J M (.inl z) = Sum.map id Sum.inl z := by cases z <;> rfl

theorem Path.wire [Finite M] {g : Graph α I O} {i o u} (h : g.Path i o u)
    (a : I ↪ I' ⊕ M) (b : O ↪ O' ⊕ M) :
    (g.wire a b).Trace (Sum.map id Sum.inl (a i)) (Sum.map id Sum.inl (b o)) u := by
  rw [← assoc_inl, ← assoc_inl]
  exact Trace.wire h a b

/-- Feedback specialization. -/
abbrev loop [Finite M] (g : Graph α (I ⊕ M) (O ⊕ M)) : Graph α I O :=
  g.wire (Embedding.refl _) (Embedding.refl _)

theorem Path.loop [Finite M] {g : Graph α (I ⊕ M) (O ⊕ M)}
    {i o u} (h : g.Path i o u) :
    g.loop.Trace (Sum.map id Sum.inl i) (Sum.map id Sum.inl o) u :=
  h.wire _ _

/-! ## Sum -/

omit [Sep α] in
private theorem sum_sep {N N' E E' : Type} {R : α → α → Prop}
    {f : E → I ⊕ N} {f' : E' → I' ⊕ N'} {l : E → α} {l' : E' → α}
    (h : ∀ ⦃a b⦄, a ≠ b → f a = f b → R (l a) (l b))
    (h' : ∀ ⦃a b⦄, a ≠ b → f' a = f' b → R (l' a) (l' b)) :
    let d : E ⊕ E' → (I ⊕ I') ⊕ (N ⊕ N') :=
      Sum.elim (Sum.map Sum.inl Sum.inl ∘ f) (Sum.map Sum.inr Sum.inr ∘ f')
    ∀ ⦃a b⦄, a ≠ b → d a = d b → R (Sum.elim l l' a) (Sum.elim l l' b) := by
  have aux (x : I ⊕ N) (y : I' ⊕ N') :
      Sum.map Sum.inl Sum.inl x ≠ Sum.map Sum.inr Sum.inr y := by
    cases x <;> cases y <;> intro e <;> cases e
  rintro d (a | a) (b | b) ne e
  · exact h (ne ∘ congrArg Sum.inl) ((Sum.inl_injective.sumMap Sum.inl_injective) e)
  · exact (aux (f a) (f' b) e).elim
  · exact (aux (f b) (f' a) e.symm).elim
  · exact h' (ne ∘ congrArg Sum.inr) ((Sum.inr_injective.sumMap Sum.inr_injective) e)

/-- Disjoint union. -/
def sum (g : Graph α I O) (g' : Graph α I' O') : Graph α (I ⊕ I') (O ⊕ O') where
  N := g.N ⊕ g'.N
  E := g.E ⊕ g'.E
  src := Sum.elim (Sum.map Sum.inl Sum.inl ∘ g.src) (Sum.map Sum.inr Sum.inr ∘ g'.src)
  dst := Sum.elim (Sum.map Sum.inl Sum.inl ∘ g.dst) (Sum.map Sum.inr Sum.inr ∘ g'.dst)
  lab := Sum.elim g.lab g'.lab
  split := sum_sep g.split g'.split
  join := sum_sep g.join g'.join

private theorem Trace.inl {g : Graph α I O} {x y u} (h : g.Trace x y u)
    (g' : Graph α I' O') :
    (g.sum g').Trace (Sum.map Sum.inl Sum.inl x) (Sum.map Sum.inl Sum.inl y) u := by
  induction h with
  | edge e => exact .edge (g := g.sum g') (Sum.inl e)
  | @join _ _ _ _ n _ _ ih ih' => exact .join (n := Sum.inl n) ih ih'

private theorem Trace.inr {g' : Graph α I' O'} {x y u} (h : g'.Trace x y u)
    (g : Graph α I O) :
    (g.sum g').Trace (Sum.map Sum.inr Sum.inr x) (Sum.map Sum.inr Sum.inr y) u := by
  induction h with
  | edge e => exact .edge (g := g.sum g') (Sum.inr e)
  | @join _ _ _ _ n _ _ ih ih' => exact .join (n := Sum.inr n) ih ih'

theorem Path.inl {g : Graph α I O} {i o u} (h : g.Path i o u) (g' : Graph α I' O') :
    (g.sum g').Path (.inl i) (.inl o) u :=
  Trace.inl h g'

theorem Path.inr {g' : Graph α I' O'} {i o u} (h : g'.Path i o u) (g : Graph α I O) :
    (g.sum g').Path (.inr i) (.inr o) u :=
  Trace.inr h g

/-! ## Sequential composition -/

def seq [Finite M] (g : Graph α I M) (g' : Graph α M O) : Graph α I O :=
  (g.sum g').wire (Embedding.refl _) (Equiv.sumComm _ _).toEmbedding

theorem Path.seq [Finite M] {g : Graph α I M} {g' : Graph α M O}
    {i m o u v} (h : g.Path i m u) (h' : g'.Path m o v) :
    (g.seq g').Path i o (u ++ v) := by
  unfold Graph.seq Path
  exact Trace.join (n := Sum.inl m) ((h.inl g').wire _ _) ((h'.inr g).wire _ _)

/-! ## Restricting the ports -/

private def partialInv (f : I' ↪ I) : I ↪ I' ⊕ I := by
  classical
  refine ⟨fun i => if h : ∃ j, f j = i then .inl h.choose else .inr i, ?_⟩
  apply LeftInverse.injective (g := Sum.elim f id)
  intro i
  dsimp only
  split
  · rename_i h
    exact h.choose_spec
  · rfl

private theorem partialInv_apply (f : I' ↪ I) (i : I') :
    partialInv f (f i) = .inl i := by
  simp [partialInv]

private def hide (f : I' ↪ I) (p : I ↪ J) : I ↪ I' ⊕ J :=
  (partialInv f).trans ((Embedding.refl _).sumMap p)

private theorem hide_apply (f : I' ↪ I) (p : I ↪ J) (i : I') :
    hide f p (f i) = .inl i := by
  change Sum.map id p (partialInv f (f i)) = .inl i
  rw [partialInv_apply]
  rfl

def trim [Finite I] [Finite O] (g : Graph α I O)
    (a : I' ↪ I) (b : O' ↪ O) : Graph α I' O' :=
  g.wire (hide a .inl) (hide b .inr)

theorem path_trim [Finite I] [Finite O] {g : Graph α I O}
    (a : I' ↪ I) (b : O' ↪ O) {i o u} (h : g.Path (a i) (b o) u) :
    (g.trim a b).Path i o u := by
  have H := h.wire (hide a .inl) (hide b .inr)
  rw [hide_apply, hide_apply] at H
  exact H

/-! ## Relabeling -/

def map (g : Graph α I O) (f : α → β)
    (hs : ∀ ⦃x y⦄, Sep.split x y → Sep.split (f x) (f y))
    (hj : ∀ ⦃x y⦄, Sep.join x y → Sep.join (f x) (f y)) : Graph β I O where
  N := g.N
  E := g.E
  src := g.src
  dst := g.dst
  lab := f ∘ g.lab
  split _ _ ne h := hs (g.split ne h)
  join _ _ ne h := hj (g.join ne h)

private theorem Trace.map {g : Graph α I O} {x y u} (h : g.Trace x y u)
    (f : α → β) (hs hj) : (g.map f hs hj).Trace x y (u.map f) := by
  induction h with
  | edge e => exact .edge (g := g.map f hs hj) e
  | join _ _ ih ih' =>
    rw [List.map_append]
    exact .join ih ih'

theorem Path.map {g : Graph α I O} {i o u} (h : g.Path i o u)
    (f : α → β) (hs hj) : (g.map f hs hj).Path i o (u.map f) :=
  Trace.map h f hs hj

/-! ## Reversal -/

def op (g : Graph α I O) (f : α → β)
    (hs : ∀ ⦃x y⦄, Sep.split x y → Sep.join (f x) (f y))
    (hj : ∀ ⦃x y⦄, Sep.join x y → Sep.split (f x) (f y)) : Graph β O I where
  N := g.N
  E := g.E
  src := g.dst
  dst := g.src
  lab := f ∘ g.lab
  split _ _ ne h := hj (g.join ne h)
  join _ _ ne h := hs (g.split ne h)

private theorem Trace.op {g : Graph α I O} {x y u} (h : g.Trace x y u)
    (f : α → β) (hs hj) : (g.op f hs hj).Trace y x (u.reverse.map f) := by
  induction h with
  | edge e => exact .edge (g := g.op f hs hj) e
  | join _ _ ih ih' =>
    rw [List.reverse_append, List.map_append]
    exact .join ih' ih

theorem Path.op {g : Graph α I O} {i o u} (h : g.Path i o u)
    (f : α → β) (hs hj) : (g.op f hs hj).Path o i (u.reverse.map f) :=
  Trace.op h f hs hj

end Graph

section

variable {α β S : Type} {P : α → S → S → Prop}

/-- Execution of instructions. -/
inductive Plays (P : α → S → S → Prop) : List α → S → S → Prop
  | nil (x) : Plays P [] x x
  | cons {a u x y z} : P a x y → Plays P u y z → Plays P (a :: u) x z

theorem Plays.single {a x y} (h : P a x y) : Plays P [a] x y :=
  .cons h (.nil _)

theorem Plays.append {u v x y z} (h : Plays P u x y) (h' : Plays P v y z) :
    Plays P (u ++ v) x z := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h (ih h')

theorem Plays.rev {u x y} (h : Plays P u x y) (f : α → β)
    {R : β → S → S → Prop} (s : ∀ ⦃a x y⦄, P a x y → R (f a) y x) :
    Plays R (u.reverse.map f) y x := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    rw [List.reverse_cons, List.map_append]
    exact ih.append (.single (s h))

end

/-!
## Digital controls

Here the edge labels can move one tape symbol, crossing between two stacks.
Crossings suffice for computing on the header; each will have an affine
geometric implementation on the section. We also allow ticking (for timing
or to trigger an instruction on another pair).
-/

/-- Digital instructions with alphabet `D`. -/
inductive Dig (D : Type)
  /-- For `dir = false`, pop `a` from the first stack and push `b` on the second.
  For `dir = true`, use the stacks in the other order. -/
  | cross (dir : Bool) (a b : D)
  /-- No change to either stack. The `true` ticks are counted. -/
  | tick (b : Bool)

namespace Dig

abbrev Tape (D : Type) := List D × List D

variable {D : Type}

inductive Split : Dig D → Dig D → Prop
  | cross {d a a' b b'} : a ≠ a' → Split (.cross d a b) (.cross d a' b')

inductive Join : Dig D → Dig D → Prop
  | cross {d a a' b b'} : b ≠ b' → Join (.cross d a b) (.cross d a' b')

instance : Sep (Dig D) := ⟨Split, Join⟩

abbrev Program (D I O : Type) := Graph (Dig D) I O

@[expose] def tape (d : Bool) (x y : List D) : Tape D :=
  bif d then (y, x) else (x, y)

inductive Action : Dig D → Tape D → Tape D → Prop
  | cross {d a b} (x y) :
      Action (.cross d a b) (tape d (a :: x) y) (tape d x (b :: y))
  | tick {b} (p) : Action (.tick b) p p

@[expose] def active : Dig D → Bool
  | .cross .. => false
  | .tick b => b

variable {I O I' O' M : Type}

/-- There is a path with the stated behavior, duration, and tick count. -/
@[expose] def Pass (g : Program D I O)
    (i : I) (p : Tape D) (o : O) (q : Tape D) (t k : ℕ) : Prop :=
  ∃ u, g.Path i o u ∧ Plays Action u p q ∧ u.length = t ∧ u.countP active = k

theorem Pass.seq [Finite M] {g : Program D I M} {g' : Program D M O}
    {i p m q o r t k t' k'} (h : Pass g i p m q t k) (h' : Pass g' m q o r t' k') :
    Pass (g.seq g') i p o r (t + t') (k + k') := by
  obtain ⟨u, hu, h, rfl, rfl⟩ := h
  obtain ⟨v, hv, h', rfl, rfl⟩ := h'
  exact ⟨_, hu.seq hv, h.append h', List.length_append, List.countP_append⟩

theorem pass_trim [Finite I] [Finite O] {g : Program D I O}
    (a : I' ↪ I) (b : O' ↪ O) {i p o q t k} (h : Pass g (a i) p (b o) q t k) :
    Pass (g.trim a b) i p o q t k := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, Graph.path_trim a b hu, h⟩

/-- Tick according to the control. -/
def emit [Finite I] (b : I → Bool) : Program D I I :=
  Graph.single (tick ∘ b)

theorem pass_emit [Finite I] (b : I → Bool) (i : I) (p : Tape D) :
    Pass (emit b) i p i p 1 (b i).toNat := by
  refine ⟨[tick (b i)], Graph.path_single (tick ∘ b) i, .single (.tick p), rfl, ?_⟩
  cases b i <;> rfl

/-! ### Iteration -/

/-- Passage using feedback on `M`. -/
def Again [Finite M] (g : Program D (I ⊕ M) (O ⊕ M))
    (x : I ⊕ M) (p : Tape D) (y : O ⊕ M) (q : Tape D) (t k : ℕ) : Prop :=
  ∃ u, g.loop.Trace (Sum.map id Sum.inl x) (Sum.map id Sum.inl y) u ∧
       Plays Action u p q ∧ u.length = t ∧ u.countP active = k

theorem Pass.again [Finite M] {g : Program D (I ⊕ M) (O ⊕ M)}
    {x p y q t k} (h : Pass g x p y q t k) : Again g x p y q t k := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu.loop, h⟩

theorem Again.join [Finite M] {g : Program D (I ⊕ M) (O ⊕ M)}
    {x p m q y r t k t' k'} (h : Again g x p (.inr m) q t k)
    (h' : Again g (.inr m) q y r t' k') :
    Again g x p y r (t + t') (k + k') := by
  obtain ⟨u, hu, h, rfl, rfl⟩ := h
  obtain ⟨v, hv, h', rfl, rfl⟩ := h'
  exact ⟨_, .join (n := Sum.inl m) hu hv, h.append h', List.length_append, List.countP_append⟩

def repeatOn [Finite M] (g : Program D (I ⊕ M) (O ⊕ M)) : Program D I O :=
  g.loop

theorem Again.pass [Finite M] {g : Program D (I ⊕ M) (O ⊕ M)}
    {i p o q t k} (h : Again g (.inl i) p (.inl o) q t k) :
    Pass (repeatOn g) i p o q t k := h

/-! ### Reversal of digital controls -/

@[expose] def rev : Dig D → Dig D
  | .cross d a b => .cross (!d) b a
  | .tick b => .tick b

theorem Action.rev {c : Dig D} {p q} (h : Action c p q) : Action c.rev q p := by
  cases h with
  | tick => exact .tick _
  | @cross d a b x y =>
    cases d
    · exact .cross (d := true) y x
    · exact .cross (d := false) y x

def reverse (g : Program D I O) : Program D O I :=
  g.op rev
    (fun _ _ h => by cases h with | cross h => exact Join.cross h)
    (fun _ _ h => by cases h with | cross h => exact Split.cross h)

theorem Pass.reverse {g : Program D I O} {i p o q t k} (h : Pass g i p o q t k) :
    Pass (reverse g) o q i p t k := by
  obtain ⟨u, hu, h, rfl, rfl⟩ := h
  refine ⟨_, hu.op rev _ _, h.rev _ (@Action.rev _), ?_, ?_⟩
  · rw [List.length_map, List.length_reverse]
  · have ha : active ∘ rev = @active D := by funext c; cases c <;> rfl
    rw [List.countP_map, ha, List.countP_reverse]

end Dig

/-! ## Tape and sweeps -/

namespace Dig

/-- The tape alphabet. In addition to data symbols we have blanks and
left/right end markers. -/
abbrev Cell (K : Type) := Option Bool ⊕ K

variable {K S E : Type} {w : ℕ}

/-- Tape length. -/
@[expose] def len (w : ℕ) : ℕ :=
  (w - 1) + 1 + w + (w - 1) + 1

theorem len_eq (hw : 0 < w) : len w = 3 * w := by unfold len; omega

@[expose] def blanks (w : ℕ) : List (Cell K) := List.replicate (w - 1) (.inl none)

@[expose] def word (x : Fin w → K) : List (Cell K) :=
  [.inl (some false)] ++ blanks w ++ List.ofFn (Sum.inr ∘ x) ++ blanks w ++ [.inl (some true)]

theorem length_word (x : Fin w → K) : (word x).length = len w := by
  simp [word, blanks, len, Nat.add_comm]

namespace Sweep

section

variable (a b : E ↪ S × K)

/-- Sweep over interior cells. -/
private inductive Scan : S → S → List (Cell K) → List (Cell K) → Prop
  | nil {s} : Scan s s [] []
  | blank {s s' l r} : Scan s s' l r → Scan s s' (.inl none :: l) (.inl none :: r)
  | data {s s' z x y l r} (e) : a e = (s, x) → b e = (s', y) → Scan s' z l r →
      Scan s z (.inr x :: l) (.inr y :: r)

private theorem Scan.append {s s' z l r l' r'} (h : Scan a b s s' l r)
    (h' : Scan a b s' z l' r') : Scan a b s z (l ++ l') (r ++ r') := by
  induction h with
  | nil => exact h'
  | blank _ ih => exact .blank (ih h')
  | data e ha hb _ ih => exact .data e ha hb (ih h')

private theorem scan_blanks (s) : Scan a b s s (blanks w) (blanks w) := by
  unfold blanks
  induction w - 1 with
  | zero => exact .nil
  | succ _ ih => rw [List.replicate_succ]; exact .blank ih

private theorem scan_data (x y : Fin w → K) (s : Fin (w + 1) → S)
    (h : ∀ i, ∃ e, a e = (s i.castSucc, x i) ∧ b e = (s i.succ, y i)) :
    Scan a b (s 0) (s (.last _))
      (List.ofFn (Sum.inr ∘ x)) (List.ofFn (Sum.inr ∘ y)) := by
  induction w with
  | zero => rw [List.ofFn_zero, List.ofFn_zero]; exact .nil
  | succ w ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    obtain ⟨e, ha, hb⟩ := h 0
    exact .data e ha hb (ih (x ∘ Fin.succ) (y ∘ Fin.succ) (s ∘ Fin.succ)
      (fun i => h i.succ))

private theorem Scan.rev {s s' l r} (h : Scan a b s s' l r) :
    Scan b a s' s r.reverse l.reverse := by
  induction h with
  | nil => exact .nil
  | blank _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact Scan.append _ _ ih (.blank .nil)
  | data e ha hb _ ih =>
    rw [List.reverse_cons, List.reverse_cons]
    exact Scan.append _ _ ih (.data e hb ha .nil)

private def mid (x : Fin w → K) : List (Cell K) :=
  blanks w ++ List.ofFn (Sum.inr ∘ x) ++ blanks w

private theorem mid_scan (x y : Fin w → K) (s : Fin (w + 1) → S)
    (h : ∀ i, ∃ e, a e = (s i.castSucc, x i) ∧ b e = (s i.succ, y i)) :
    Scan a b (s 0) (s (.last _)) (mid x) (mid y) :=
  Scan.append _ _ (Scan.append _ _ (scan_blanks ..) (scan_data a b x y s h)) (scan_blanks ..)

end

private def port (d : Bool) (z : Option Bool) (s : S) : S ⊕ S :=
  if z = some d then .inl s else .inr s

private def side (a : E ↪ S × K) (d : Bool) :
    (S × Option Bool) ⊕ E → (S ⊕ S) × Cell K
  | .inl (s, z) => (port d z s, .inl z)
  | .inr e => (.inr (a e).1, .inr (a e).2)

private theorem side_inj (a : E ↪ S × K) (d : Bool) : Function.Injective (side a d) := by
  rintro (⟨s, z⟩ | e) (⟨s', z'⟩ | e') h
  · obtain ⟨hp, hz⟩ := Prod.mk.inj h
    cases Sum.inl.inj hz
    unfold port at hp
    split at hp <;> cases hp <;> rfl
  · cases (Prod.mk.inj h).2
  · cases (Prod.mk.inj h).2
  · obtain ⟨hs, hc⟩ := Prod.mk.inj h
    exact congrArg Sum.inr (a.injective (Prod.ext (Sum.inr.inj hs) (Sum.inr.inj hc)))

/-- Cost per cell. -/
@[expose] def cost (slow : Bool) : ℕ :=
  bif slow then 2 else 1

variable [Finite S] [Finite E] (a b : E ↪ S × K) (d slow : Bool)

private def once : Program (Cell K) (S ⊕ S) (S ⊕ S) :=
  Graph.atom
    (fun e => (side a d e).1)
    (fun e => (side b (!d) e).1)
    (fun e => cross d (side a d e).2 (side b (!d) e).2)
    (fun _ _ ne hs => Split.cross (fun h => ne (side_inj _ _ (Prod.ext hs h))))
    (fun _ _ ne ht => Join.cross (fun h => ne (side_inj _ _ (Prod.ext ht h))))

private def body : Program (Cell K) (S ⊕ S) (S ⊕ S) :=
  bif slow then (once a b d).seq (emit (fun _ => false)) else once a b d

/-- Sweep a whole word between stacks. `a` and `b` specify a partial injection
`S × K` to `S × K`: each step on a data cell changes (`state`, value) according
to this injection. The markers enforce unambiguous entry and exit. Direction
`d = false` is from the first stack, with the word forward. Optionally
use two steps per cell (`slow`). -/
def program : Program (Cell K) S S :=
  repeatOn (body a b d slow)

private theorem call {i x j y} (e)
    (ha : side a d e = (i, x)) (hb : side b (!d) e = (j, y)) (l r) :
    Again (body a b d slow)
      i (tape d (x :: l) r)
      j (tape d l (y :: r)) (cost slow) 0 := by
  have h : (once a b d).Path (side a d e).1 (side b (!d) e).1
      [cross d (side a d e).2 (side b (!d) e).2] :=
    Graph.path_atom e
  rw [ha, hb] at h
  have p : Pass (once a b d) i (tape d (x :: l) r) j (tape d l (y :: r)) 1 0 :=
    ⟨_, h, .single (.cross l r), rfl, rfl⟩
  cases slow
  · exact p.again
  · exact (p.seq (pass_emit (fun _ => false) j _)).again

/-- Finish the sweep (push remaining cells followed by the end marker). -/
private theorem finish {s s' l r} (h : Scan a b s s' l r) (acc) :
    let z : Cell K := .inl (some (!d))
    Again (body a b d slow)
      (.inr s) (tape d (l ++ [z]) acc)
      (.inl s') (tape d [] (z :: (r.reverse ++ acc))) (cost slow * (l.length + 1)) 0 := by
  intro z
  induction h generalizing acc with
  | @nil s =>
    rw [List.length_nil, Nat.zero_add, Nat.mul_one]
    exact
      call a b d slow (i := .inr s) (j := .inl s) (x := z) (y := z)
        (.inl (s, some (!d))) (by cases d <;> rfl) (by cases d <;> rfl) [] acc
  | @blank s _ l r _ ih =>
    rw [List.reverse_cons, List.append_assoc, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Again.join
      (call a b d slow (.inl (s, none)) rfl rfl (l ++ [z]) acc)
      (ih (.inl none :: acc))
  | @data s s' _ x y l r e ha hb _ ih =>
    rw [List.reverse_cons, List.append_assoc, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Again.join
      (call a b d slow (i := .inr s) (j := .inr s') (x := .inr x) (y := .inr y)
        (.inr e) (by rw [side, ha]) (by rw [side, hb]) (l ++ [z]) acc)
      (ih (.inr y :: acc))

private def frame (d : Bool) (l : List (Cell K)) : List (Cell K) :=
  .inl (some d) :: (l ++ [.inl (some (!d))])

private theorem pass {s s' l r} (h : Scan a b s s' l r) :
    Pass (program a b d slow)
      s (tape d (frame d l) [])
      s' (tape d [] (frame (!d) r.reverse))
      (cost slow * (frame d l).length) 0 := by
  rw [frame, frame, Bool.not_not, List.length_cons, List.length_append, Nat.mul_succ,
    Nat.add_comm]
  let z : Cell K := .inl (some d)
  exact Again.pass <| Again.join
    (call a b d slow (i := .inl s) (j := .inr s) (x := z) (y := z)
      (.inl (s, some d)) (by cases d <;> rfl) (by cases d <;> rfl)
      (l ++ [.inl (some (!d))]) [])
    (finish a b d slow h [z])

private theorem word_frame (x : Fin w → K) :
    frame false (mid x) = word x := rfl

private theorem rev_frame (x : Fin w → K) :
    frame true (mid x).reverse = (word x).reverse := by
  rw [← word_frame]
  simp [frame]

theorem forward (x y : Fin w → K) (s : Fin (w + 1) → S)
    (h : ∀ i, ∃ e, a e = (s i.castSucc, x i) ∧ b e = (s i.succ, y i)) :
    Pass (program a b false slow)
      (s 0) (word x, []) (s (.last _)) ([], (word y).reverse) (cost slow * len w) 0 := by
  have h := pass a b false slow (mid_scan a b x y s h)
  rw [Bool.not_false, word_frame, rev_frame, length_word] at h
  exact h

theorem backward (x y : Fin w → K) (s : Fin (w + 1) → S)
    (h : ∀ i, ∃ e, a e = (s i.succ, x i) ∧ b e = (s i.castSucc, y i)) :
    Pass (program a b true slow)
      (s (.last _)) ([], (word x).reverse) (s 0) (word y, []) (cost slow * len w) 0 := by
  have h := mid_scan b a y x s (fun i => (h i).imp fun _ => And.symm)
  have h := pass a b true slow (Scan.rev _ _ h)
  rw [Bool.not_true, rev_frame, List.reverse_reverse, word_frame, List.length_reverse,
    length_word] at h
  exact h

end Sweep
end Dig
end OAI.MathematicalPhysics.NewtonianGravity.Three.CB
