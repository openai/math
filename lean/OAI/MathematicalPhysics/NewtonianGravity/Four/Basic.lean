module

public import Mathlib.Computability.RE

set_option backward.isDefEq.respectTransparency false

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

@[expose] public section

/-- A function oracle (a sequence of bits suffices up to computable translation). -/
abbrev Oracle := ℕ → ℕ

namespace GM

/-- The information domain of the graph model. Membership gives positive information.
An element may also be applied as an enumeration operator (see `ap`). -/
abbrev Info := Set ℕ

/-- Application in the graph model. `r` is read as a set of rules "having seen at least
these finitely many facts, print this number". -/
def ap (r x : Info) : Info :=
  {n | ∃ l : List ℕ, Encodable.encode (l, n) ∈ r ∧ ∀ i ∈ l, i ∈ x}

/-- Column of an information set, using the pairing function. -/
def col (x : Info) (i : ℕ) : Info := {n | Nat.pair i n ∈ x}

/-- Graph of an oracle; supplies positive information sufficient also for negative answers. -/
def graph (o : Oracle) : Info :=
  {n | o (Nat.unpair n).1 = (Nat.unpair n).2}

/-- C.e. relative to the oracle: obtained from its graph by an enumeration operator
with ordinarily c.e. rules. -/
def CE (o : Oracle) (x : Info) : Prop :=
  ∃ r : Info, REPred r ∧ ap r (graph o) = x

end GM

open GM

/-- A type equipped with a naming relation. Not required to be single-valued or total:
a name is allowed to name any number of values; a value may have many names, or even none
(e.g. a discontinuous functional `ℝ → ℝ` has none in the representation we will use). -/
class Rep (α : Type) where
  /-- `Names s a`: `s` is a name of `a`. -/
  Names : Info → α → Prop

variable {α β : Type}

/-- Induce a representation along a map. -/
@[implicit_reducible]
def Rep.via [Rep β] (f : α → β) : Rep α :=
  ⟨fun s a => Rep.Names s (f a)⟩

/-- Computable in oracle `o` means there is a name c.e. in `o`. Applied to a function,
means uniformly computable on all named inputs (given by any names). -/
def Comp [Rep α] (o : Oracle) (x : α) : Prop :=
  ∃ s : Info, CE o s ∧ Rep.Names s x

/-- Discrete representation. -/
instance : Rep ℕ := ⟨fun s n => s = {n}⟩

instance : Rep Bool := Rep.via Bool.toNat

/-- Sierpiński representation. `Comp o p` for a predicate means semidecidable. -/
instance : Rep Prop := ⟨fun s p => 0 ∈ s ↔ p⟩

section
variable [Rep α] [Rep β]

/-- Function-space representation: an enumeration operator taking names to names. -/
instance : Rep (α → β) :=
  ⟨fun r f => ∀ x a, Rep.Names x a → Rep.Names (ap r x) (f a)⟩

/-- Sets as semidecision predicates. -/
instance : Rep (Set α) := inferInstanceAs (Rep (α → Prop))

instance (p : α → Prop) : Rep {a // p a} := Rep.via Subtype.val

instance : Rep (α × β) :=
  ⟨fun s a => Rep.Names (col s 0) a.1 ∧ Rep.Names (col s 1) a.2⟩

/-- Maybe-type, with decidable tag. -/
instance : Rep (Option α) :=
  ⟨fun s o =>
    Rep.Names (col s 0) o.isSome ∧
    ∀ a, o = some a → Rep.Names (col s 1) a⟩

/-- Computability on a set (no requirement outside it). -/
abbrev CompOn (o : Oracle) (f : α → β) (s : Set α) : Prop :=
  Comp o (fun x : s => f x)

/-- The representation is effectively equivalent to that induced along `f`. -/
structure Presents (f : α → β) : Prop where
  comp : Comp 0 f
  back : ∃ r : Info, CE 0 r ∧ ∀ y a, Rep.Names y (f a) → Rep.Names (ap r y) a

end

/-- The information is presented by a countable family of tests.
In particular all values have names. -/
class Based (α : Type) [Rep α] where
  /-- A list of observations available on an element. -/
  obs : α → ℕ → Prop
  presents : Presents obs

export Based (obs)

/-- The information is presentable by oracle answers (decidable tests). -/
class Sharp (α : Type) [Rep α] : Prop where
  sharp : ∃ f : α → Oracle, Presents f

/-- A discrete type: effectively encodable and decodable using natural numbers. -/
class Disc (α : Type) [Rep α] where
  encode : α → ℕ
  decode : ℕ → Option α
  encode_comp : Comp 0 encode
  decode_comp : Comp 0 decode
  decode_encode : ∀ x, decode (encode x) = some x

/-- Boolean answer, irrespective of any `Decidable` instance. Computing `ans` means deciding,
as opposed to semideciding. -/
noncomputable def ans (p : Prop) : Bool :=
  open Classical in decide p

/-! ## Other basic representations -/

instance : Rep ℤ := Rep.via (fun z => (z.toNat, (-z).toNat))

instance : Rep Rat := Rep.via (fun q => (q.num, q.den))

instance : Rep Unit := Rep.via (fun _ => (0 : ℕ))

instance (n : ℕ) : Rep (Fin n) := Rep.via Fin.val

instance {α : Type} [Rep α] : Rep (List α) :=
  Rep.via (fun l => (l.length, fun n : ℕ => l[n]?))

instance {α β : Type} [Rep α] [Rep β] : Rep (α ⊕ β) :=
  Rep.via (fun x => (x.getLeft?, x.getRight?))

/-! ## Oracle operations -/

/-- Universal oracle c.e. predicate (halting of the enumeration program with given index).
The index selects an ordinary partial-recursive code whose domain is the rule set. -/
def halts (o : Oracle) (e n : ℕ) : Prop :=
  n ∈ ap {k | ((Denumerable.ofNat Nat.Partrec.Code e).eval k).Dom} (graph o)

/-- Oracle jump, giving the halting problem for enumeration programs. -/
noncomputable def jump (o : Oracle) : Oracle :=
  fun n => (ans (halts o (Nat.unpair n).1 (Nat.unpair n).2)).toNat

noncomputable def iterJump (o : Oracle) : ℕ → Oracle
  | 0 => o
  | n + 1 => jump (iterJump o n)

/-- Join of oracles by interleaving (even and odd). -/
def ojoin (a b : Oracle) : Oracle :=
  fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)

end
end OAI.MathematicalPhysics.NewtonianGravity.Four

/-!
# Basic λ-calculus API

Here we bootstrap the model, using a little positive logic.

`GM.Pos` describes predicates depending on a variable `x : Info`, and with an auxiliary
primcodable input to keep the logic first-order. We implement them by rules with two lists
of premises (on the oracle graph and on `x`). More precisely, the rule predicate is primitive
recursive with an extra natural number witness (stage). We show closure under positive logical
operations; this uses that we maintain monotonicity in both lists and stage, so that at any
point a successful test remains successful with lists giving more information or more time. This
renders even conjunction over an input-dependent finite set simple.

The recurring idiom for verifying a primitive recursive operation is to compose with
projections in a product of inputs. E.g. given `hf : Primrec₂ f`,
`hf.comp (snd.comp fst) snd` yields `Primrec (fun x => f x.1.2 x.2)`, up to the
uncurrying conventions in mathlib; use `pair` to produce a pair of outputs.

Taking `ℕ` for the auxiliary type we can speak of *positive maps* `f : Info → Info`.
The key result allows abstraction (`GM.Pos.lam`):
each such map is represented by an operator c.e. in the oracle. We can also curry, using
the usual construction of representing a map by its values on finite inputs (`GM.curry`).

From these tools it is short to derive basic computability lemmas on arbitrary represented
types. Those at the end of this file are basic enough to support our `effective` tactic.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Four

namespace GM

open Nat.Partrec (Code)
open Encodable Denumerable Primrec

/-! ## Ordinary c.e. predicates have stage approximations -/

public theorem re_code {p : ℕ → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ n, p n ↔ (c.eval n).Dom := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hp
  exact ⟨c, fun n => by simp [hc, Part.assert]⟩

public theorem stages {p : ℕ → Prop} (hp : REPred p) :
    ∃ r : ℕ → ℕ → Prop, PrimrecRel r ∧
      ∀ n, p n ↔ ∃ s, r n s := by
  obtain ⟨c, hc⟩ := re_code hp
  refine ⟨fun n s => (c.evaln s n).isSome, Primrec.eq.comp
    (option_isSome.comp (Code.primrec_evaln.comp ((snd.pair (const c)).pair fst)))
    (const true), fun n => ?_⟩
  simp only [hc, Part.dom_iff_mem, Code.evaln_complete,
    Option.isSome_iff_exists, ← Option.mem_def]
  exact exists_comm

theorem re_exists {r : ℕ → ℕ → Prop} (hr : PrimrecRel r) :
    REPred (fun n => ∃ s, r n s) := by
  classical
  refine (Partrec.rfind hr.decide.to_comp.partrec.to₂).dom_re.of_eq ?_
  intro n
  change (Nat.rfind (fun b => Part.some (decide (r n b)))).Dom ↔ _
  rw [Nat.rfind_dom]
  simp

/-! ## Finite resources: queries to the oracle, observations, stage -/

abbrev Test := List ℕ × List ℕ × ℕ

def Grows (p : Test → Prop) :=
  ∀ ⦃s t : Test⦄, s.1 ⊆ t.1 → s.2.1 ⊆ t.2.1 → s.2.2 ≤ t.2.2 → p s → p t

variable {o : Oracle} {x : Info}

def Possible (o : Oracle) (x : Info) (p : Test → Prop) :=
  ∃ t, (∀ i ∈ t.1, i ∈ graph o) ∧ (∀ i ∈ t.2.1, i ∈ x) ∧ p t

theorem Possible.both {p q : Test → Prop} (hp : Possible o x p) (hq : Possible o x q)
    (mp : Grows p) (mq : Grows q) : Possible o x (fun t => p t ∧ q t) := by
  obtain ⟨s, hs, hs', ps⟩ := hp
  obtain ⟨t, ht, ht', qt⟩ := hq
  exact ⟨(s.1 ++ t.1, s.2.1 ++ t.2.1, max s.2.2 t.2.2),
    fun i h => (List.mem_append.mp h).elim (hs i) (ht i),
    fun i h => (List.mem_append.mp h).elim (hs' i) (ht' i),
    mp (List.subset_append_left _ _) (List.subset_append_left _ _) (le_max_left _ _) ps,
    mq (List.subset_append_right _ _) (List.subset_append_right _ _) (le_max_right _ _) qt⟩

theorem Possible.mono {p q : Test → Prop} (hp : Possible o x p) (h : ∀ t, p t → q t) :
    Possible o x q := by
  obtain ⟨t, a, b, ht⟩ := hp
  exact ⟨t, a, b, h t ht⟩

theorem possible_all {r : ℕ → Test → Prop} (m : ∀ i, Grows (r i)) (l : List ℕ)
    (h : ∀ i ∈ l, Possible o x (r i)) :
    Possible o x (fun t => ∀ i ∈ l, r i t) := by
  induction l with
  | nil => exact ⟨([], [], 0), by simp⟩
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h ⊢
    exact h.1.both (ih h.2) (m i) fun _ _ a b c hs j hj => m j a b c (hs j hj)

/-! ## Positive logic -/

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- Positivity of a predicate on information and an auxiliary input. -/
public def Pos (o : Oracle) (p : Info → α → Prop) : Prop :=
  ∃ r : α → Test → Prop, PrimrecRel r ∧ (∀ i, Grows (r i)) ∧
    ∀ x i, p x i ↔ Possible o x (r i)

namespace Pos

variable {p q : Info → α → Prop}

public theorem sub {f : β → α} (h : Pos o p) (hf : Primrec f) :
    Pos o (fun x i => p x (f i)) := by
  obtain ⟨r, hr, m, e⟩ := h
  exact ⟨fun i => r (f i), hr.comp (hf.comp fst) snd, fun _ => m _, fun _ _ => e _ _⟩

public theorem and (hp : Pos o p) (hq : Pos o q) : Pos o (fun x i => p x i ∧ q x i) := by
  obtain ⟨r, hr, m, e⟩ := hp
  obtain ⟨s, hs, n, f⟩ := hq
  refine ⟨fun i t => r i t ∧ s i t, PrimrecPred.and hr hs,
    fun i _ _ a b c => And.imp (m i a b c) (n i a b c), fun x i => ?_⟩
  simp only [e, f]
  exact ⟨fun h => h.1.both h.2 (m i) (n i), fun h =>
    ⟨h.mono fun _ => And.left, h.mono fun _ => And.right⟩⟩

public theorem or (hp : Pos o p) (hq : Pos o q) : Pos o (fun x i => p x i ∨ q x i) := by
  obtain ⟨r, hr, m, e⟩ := hp
  obtain ⟨s, hs, n, f⟩ := hq
  refine ⟨fun i t => r i t ∨ s i t, PrimrecPred.or hr hs,
    fun i _ _ a b c => Or.imp (m i a b c) (n i a b c), fun x i => ?_⟩
  simp only [e, f, Possible, and_or_left, exists_or]

theorem transpose {r : α × ℕ → Test → Prop} (hr : PrimrecRel r) :
    PrimrecRel (fun n (z : α × Test) => r (z.1, n) z.2) :=
  hr.comp ((fst.comp snd).pair fst) (snd.comp snd)

theorem prim_exists_lt {r : ℕ → α → Prop} (hr : PrimrecRel r) :
    PrimrecRel (fun n i => ∃ m < n, r m i) :=
  (hr.exists_mem_list.comp (list_range.comp fst) snd).of_eq
    fun _ => by simp only [List.mem_range]

public theorem ex {u : Info → α × ℕ → Prop} (h : Pos o u) :
    Pos o (fun x i => ∃ n, u x (i, n)) := by
  obtain ⟨r, hr, m, e⟩ := h
  -- The stage can be made large enough to cover the witness.
  refine ⟨fun i t => ∃ n < t.2.2, r (i, n) t,
    (prim_exists_lt (transpose hr)).comp (snd.comp (snd.comp snd)) .id,
    fun i _ _ a b c ⟨n, h, g⟩ => ⟨n, Nat.lt_of_lt_of_le h c, m _ a b c g⟩, fun x i => ?_⟩
  simp only [e]
  constructor
  · rintro ⟨n, t, a, b, g⟩
    exact ⟨(t.1, t.2.1, max (n + 1) t.2.2), a, b, n, Nat.le_max_left _ _,
      m _ (s := t) (fun _ => id) (fun _ => id) (le_max_right _ _) g⟩
  · rintro ⟨t, a, b, n, -, g⟩
    exact ⟨n, t, a, b, g⟩

theorem ball {l : α → List ℕ} (hl : Primrec l) {u : Info → α × ℕ → Prop} (h : Pos o u) :
    Pos o (fun x i => ∀ n ∈ l i, u x (i, n)) := by
  obtain ⟨r, hr, m, e⟩ := h
  refine ⟨fun i t => ∀ n ∈ l i, r (i, n) t,
    (transpose hr).forall_mem_list.comp (hl.comp fst) .id,
    fun _ _ _ a b c g n hn => m _ a b c (g n hn), fun x i => ?_⟩
  simp only [e]
  exact ⟨possible_all (fun _ => m _) _, fun h n hn => h.mono fun _ g => g n hn⟩

public theorem prim {r : α → Prop} (hr : PrimrecPred r) : Pos o (fun _ => r) :=
  ⟨fun i _ => r i, hr.comp fst, fun _ _ _ _ _ _ => id, fun _ _ =>
    ⟨fun h => ⟨([], [], 0), by simp, by simp, h⟩, fun ⟨_, _, _, h⟩ => h⟩⟩

public theorem eq {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Pos o (fun _ i => f i = g i) :=
  prim (Primrec.eq.comp hf hg)

theorem primMem : PrimrecRel (fun (l : List ℕ) i => i ∈ l) :=
  Primrec.eq.exists_mem_list.of_eq (by simp)

public theorem var : Pos o (fun x : Info => x) :=
  ⟨fun i t => i ∈ t.2.1,
    primMem.comp (fst.comp (snd.comp snd)) fst, fun _ _ _ _ h _ g => h g,
    fun x i =>
      ⟨fun (h : i ∈ x) => ⟨([], [i], 0), by simp [h]⟩, fun ⟨_, _, g, h⟩ => g i h⟩⟩

public theorem oracle : Pos o (fun _ => graph o) :=
  ⟨fun i t => i ∈ t.1,
    primMem.comp (fst.comp snd) fst, fun _ _ _ h _ _ g => h g,
    fun _ i =>
      ⟨fun (h : i ∈ graph o) => ⟨([i], [], 0), by simp [h]⟩, fun ⟨_, g, _, h⟩ => g i h⟩⟩

public theorem congr (hp : Pos o p)
    (h : ∀ x i, p x i ↔ q x i) : Pos o q :=
  (funext fun x => funext fun i => propext (h x i) : p = q) ▸ hp

public theorem of_re {y : Info} (hy : REPred y) : Pos o (fun _ => y) := by
  obtain ⟨r, hr, e⟩ := stages hy
  exact (prim hr).ex.congr fun _ n => (e n).symm

theorem exList {u : Info → α × List ℕ → Prop} (h : Pos o u) :
    Pos o (fun x i => ∃ l, u x (i, l)) :=
  (h.sub (fst.pair ((Primrec.ofNat _).comp snd))).ex.congr fun x i =>
    ⟨fun ⟨_, g⟩ => ⟨_, g⟩, fun ⟨l, g⟩ => ⟨encode l, by simpa only [ofNat_encode]⟩⟩

/-! ### Positive maps -/

/-- Application preserves positivity. This version allows both arguments and the output bit
to depend on auxiliary inputs. Expand the definition of `ap`: the existential over lists
and the finite conjunction over the list are allowed positive operations. -/
public theorem query {f g : Info → α → Info} {k : α → ℕ} (hk : Primrec k)
    (hf : Pos o (fun x (i : α × ℕ) => i.2 ∈ f x i.1))
    (hg : Pos o (fun x (i : α × ℕ) => i.2 ∈ g x i.1)) :
    Pos o (fun x i => k i ∈ ap (f x i) (g x i)) :=
  (and
    (hf.sub (fst.pair (Primrec.encode.comp (snd.pair (hk.comp fst)))))
    (ball snd (hg.sub ((fst.comp fst).pair snd)))).exList

public theorem app {f g : Info → Info} (hf : Pos o f) (hg : Pos o g) :
    Pos o (fun x => ap (f x) (g x)) :=
  query (f := fun x _ => f x) (g := fun x _ => g x) .id (hf.sub snd) (hg.sub snd)

public theorem col' {f : Info → Info} (hf : Pos o f) (i) : Pos o (fun x => col (f x) i) :=
  hf.sub (Primrec₂.natPair.comp (const i) .id)

end Pos

public theorem CE.pos (hx : CE o x) : Pos o (fun _ => x) := by
  obtain ⟨r, hr, rfl⟩ := hx
  exact (Pos.of_re hr).app Pos.oracle

/-! ## Abstraction -/

abbrev parse := ofNat (List ℕ × ℕ)

theorem parse_prim : Primrec parse := Primrec.ofNat _

theorem byRules {r : List ℕ × ℕ → Prop} (hr : REPred (fun n => r (parse n))) :
    CE o {n | ∃ l, r (l, n) ∧ ∀ i ∈ l, i ∈ graph o} := by
  refine ⟨{n | r (parse n)}, hr, ?_⟩
  simp only [ap, Set.mem_ofPred_eq, parse, ofNat_encode]

/-- A positive map can be represented by an operator c.e. in the oracle. -/
public theorem Pos.lam {f : Info → Info} (h : Pos o f) :
    ∃ s, CE o s ∧ ∀ x, ap s x = f x := by
  obtain ⟨r, hr, -, e⟩ := h
  -- Test the first list against the oracle graph; put the second into
  -- the rule being emitted. Existentially quantify over the stage.
  let R (p : List ℕ × ℕ) : Prop :=
    ∃ k, r (parse p.2).2 (p.1, (parse p.2).1, k)
  have hR : REPred (fun n => R (parse n)) :=
    let a := parse_prim.comp fst
    let b := parse_prim.comp (snd.comp a)
    re_exists (hr.comp (snd.comp b) ((fst.comp a).pair ((fst.comp b).pair snd)))
  refine ⟨_, byRules (r := R) hR, fun x => Set.ext fun n => ?_⟩
  simp only [ap, R, parse, Set.mem_ofPred_eq, ofNat_encode]
  refine Iff.trans ?_ (e x n).symm
  exact ⟨fun ⟨l, ⟨m, ⟨k, g⟩, a⟩, b⟩ => ⟨(m, l, k), a, b, g⟩,
    fun ⟨_, a, b, g⟩ => ⟨_, ⟨_, ⟨_, g⟩, a⟩, b⟩⟩

theorem CE.sub {f : ℕ → ℕ} (hx : CE o x) (hf : Primrec f) : CE o {n | f n ∈ x} := by
  obtain ⟨r, hr, rfl⟩ := hx
  exact byRules (r := fun p => encode (p.1, f p.2) ∈ r) (Partrec.comp hr
    ((Primrec.encode.comp (fst.pair (hf.comp snd))).comp parse_prim).to_comp)

public theorem Pos.ce (hx : Pos o (fun _ => x)) : CE o x := by
  obtain ⟨r, hr, e⟩ := hx.lam
  have eq : ap r ∅ = {n | encode (([] : List ℕ), n) ∈ r} := by
    refine Set.ext fun n => ⟨?_, fun h => ⟨[], h, by simp⟩⟩
    rintro ⟨_ | ⟨a, l⟩, h, g⟩
    · exact h
    · exact (g a List.mem_cons_self).elim
  rw [← e ∅, eq]
  exact hr.sub (Primrec.encode.comp ((const []).pair .id))

public theorem CE.app {y : Info} (hx : CE o x) (hy : CE o y) : CE o (ap x y) :=
  Pos.ce (hx.pos.app hy.pos)

public theorem CE.of_re (hx : REPred x) : CE o x :=
  (Pos.of_re hx).ce

public theorem CE.mono {o' : Oracle} (hx : CE o x) (ho : CE o' (graph o)) : CE o' x := by
  obtain ⟨r, hr, rfl⟩ := hx
  exact (CE.of_re hr).app ho

public theorem CE.re (hx : CE 0 x) : REPred x := by
  -- Guess the list of queries along with a stage; validity of the queries
  -- has become a primitive recursive check.
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨r, hr, e⟩ := stages hs
  let w (n : ℕ) (p : List ℕ × ℕ) :=
    r (encode (p.1, n)) p.2 ∧ ∀ i ∈ p.1, i ∈ graph 0
  have g : PrimrecPred (fun i => i ∈ graph 0) :=
    Primrec.eq.comp (const 0) (snd.comp unpair)
  have hw : PrimrecRel w :=
    (hr.comp (Primrec.encode.comp ((fst.comp snd).pair fst)) (snd.comp snd)).and
      (g.forall_mem_list.comp (fst.comp snd))
  have : PrimrecRel (fun n t => w n (parse t)) := hw.comp fst (parse_prim.comp snd)
  refine (re_exists this).of_eq (fun n => ⟨?_, ?_⟩)
  · rintro ⟨t, h, a⟩
    exact ⟨_, (e _).2 ⟨_, h⟩, a⟩
  · rintro ⟨l, h, a⟩
    obtain ⟨k, hk⟩ := (e _).1 h
    refine ⟨encode (l, k), ?_⟩
    simp only [parse, ofNat_encode]
    exact ⟨hk, a⟩

public theorem CE.lift (hx : CE 0 x) : CE o x := CE.of_re hx.re

/-! ## Pairing and currying -/

/-- Encode a pair using two columns. -/
public def bundle (x y : Info) : Info :=
  {n | (n.unpair.1 = 0 ∧ n.unpair.2 ∈ x) ∨ (n.unpair.1 = 1 ∧ n.unpair.2 ∈ y)}

public theorem left (x y) : col (bundle x y) 0 = x := by simp [col, bundle]

public theorem right (x y) : col (bundle x y) 1 = y := by simp [col, bundle]

namespace Pos

-- Membership at a primitive-recursive index, explained by its two projections.
theorem bundle_mem {f g : Info → α → Info} {k : α → ℕ} (hk : Primrec k)
    (hf : Pos o (fun x i => (k i).unpair.2 ∈ f x i))
    (hg : Pos o (fun x i => (k i).unpair.2 ∈ g x i)) :
    Pos o (fun x i => k i ∈ bundle (f x i) (g x i)) :=
  let a := fst.comp (unpair.comp hk)
  ((eq a (const 0)).and hf).or ((eq a (const 1)).and hg)

public theorem pair {f g : Info → Info} (hf : Pos o f) (hg : Pos o g) :
    Pos o (fun x => bundle (f x) (g x)) :=
  let a := snd.comp unpair
  bundle_mem (f := fun x _ => f x) (g := fun x _ => g x) .id (hf.sub a) (hg.sub a)

end Pos

def curry (r x : Info) : Info :=
  {k | (parse k).2 ∈ ap r (bundle x {i | i ∈ (parse k).1})}

theorem curry_ap (r x y) : ap (curry r x) y = ap r (bundle x y) := by
  classical
  refine Set.ext fun n => ?_
  simp only [ap, curry, parse, Set.mem_ofPred_eq, ofNat_encode]
  constructor
  · rintro ⟨l, ⟨m, hr, h⟩, hl⟩
    exact ⟨m, hr, fun i hi => Or.imp id (And.imp id (hl _)) (h i hi)⟩
  · rintro ⟨m, hr, h⟩
    -- Keep just the potential queries from m.
    let l := (m.map fun i => i.unpair.2).filter fun j => j ∈ y
    have hm j : j ∈ l ↔ (∃ i ∈ m, i.unpair.2 = j) ∧ j ∈ y := by simp [l]
    refine ⟨l, ⟨m, hr, fun i hi => ?_⟩, fun j hj => ((hm j).1 hj).2⟩
    exact Or.imp id (And.imp id (fun hy => (hm _).2 ⟨⟨i, hi, rfl⟩, hy⟩)) (h i hi)

theorem pos_curry {r} (hr : CE o r) : Pos o (curry r) :=
  Pos.query (f := fun _ _ => r) (g := fun x k => bundle x {i | i ∈ (parse k).1})
    (snd.comp parse_prim) (hr.pos.sub snd)
    (Pos.bundle_mem (f := fun x _ => x) (g := fun _ (p : ℕ × ℕ) => {i | i ∈ (parse p.1).1})
      snd (Pos.var.sub (snd.comp (unpair.comp snd)))
      (Pos.prim (Pos.primMem.comp (fst.comp (parse_prim.comp fst)) (snd.comp (unpair.comp snd)))))

/-- A self-referential operator: on input `x`, it can use the positive operation `f`
on its own rule set paired with `x`. -/
public theorem Pos.fix {f : Info → Info} (h : Pos o f) :
    ∃ r, CE o r ∧ ∀ x, ap r x = f (bundle r x) := by
  -- Diagonal trick: r = s s where s t x = f (t t, x).
  obtain ⟨u, hu, eu⟩ := h.lam
  obtain ⟨v, hv, ev⟩ :=
    (hu.pos.app (((Pos.var.col' 0).app (Pos.var.col' 0)).pair (Pos.var.col' 1))).lam
  obtain ⟨s, hs, es⟩ := (pos_curry hv).lam
  refine ⟨ap s s, hs.app hs, fun x => ?_⟩
  calc
    ap (ap s s) x = ap (curry v s) x := congrArg (fun a => ap a x) (es s)
    _ = _ := by simp only [curry_ap, ev, eu, left, right]

public theorem Pos.askNat {r : Info → Info} (hr : Pos o r)
    {k n : α → ℕ} (hk : Primrec k) (hn : Primrec n) :
    Pos o (fun x i => k i ∈ ap (r x) {n i}) :=
  Pos.query (f := fun x _ => r x) (g := fun _ i => {n i})
    hk (hr.sub snd) (Pos.eq snd (hn.comp fst))

end GM

/-! ## Basic computability -/

public section

variable {α β γ : Type} [Rep α] [Rep β] [Rep γ] {o o' : Oracle}

open GM Rep

theorem Rep.pair {s t} {x : α} {y : β} (hs : Names s x) (ht : Names t y) :
    Names (GM.bundle s t) (x, y) :=
  ⟨by rw [left]; exact hs, by rw [right]; exact ht⟩

theorem GM.Pos.tracks {F : Info → Info} {f : α → β} (h : Pos o F)
    (hF : ∀ s x, Names s x → Names (F s) (f x)) : Comp o f := by
  obtain ⟨r, hr, e⟩ := h.lam
  exact ⟨r, hr, fun s x hs => (e s).symm ▸ hF s x hs⟩

namespace Comp

protected theorem id : Comp o (fun x : α => x) := Pos.var.tracks fun _ _ h => h

theorem const {x : β} (hx : Comp o x) : Comp o (fun _ : α => x) := by
  obtain ⟨r, hr, e⟩ := hx
  exact hr.pos.tracks fun _ _ _ => e

theorem app {f : α → β} {x : α} (hf : Comp o f) (hx : Comp o x) : Comp o (f x) := by
  obtain ⟨r, hr, e⟩ := hf
  obtain ⟨s, hs, a⟩ := hx
  exact ⟨_, hr.app hs, e s x a⟩

theorem apply {f : α → β → γ} {g : α → β} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => f x (g x)) := by
  obtain ⟨r, hr, e⟩ := hf
  obtain ⟨s, hs, d⟩ := hg
  exact ((hr.pos.app Pos.var).app (hs.pos.app Pos.var)).tracks
    fun t x h => e t x h _ _ (d t x h)

theorem comp {f : β → γ} {g : α → β} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun x => f (g x)) := hf.const.apply hg

theorem curry {f : α → β → γ} (hf : Comp o (fun p : α × β => f p.1 p.2)) :
    Comp o f := by
  obtain ⟨r, hr, e⟩ := hf
  refine (pos_curry hr).tracks fun s x a t y b => ?_
  rw [curry_ap]
  exact e _ _ (Rep.pair a b)

theorem lift {x : α} (hx : Comp 0 x) : Comp o x := by
  obtain ⟨r, hr, e⟩ := hx
  exact ⟨r, hr.lift, e⟩

theorem of_ans {p : α → Prop} (h : Comp o (fun x => ans (p x))) : Comp o p := by
  obtain ⟨r, hr, e⟩ := h
  let F (s : Info) : Info := {_n | 1 ∈ ap r s}
  have hp : Pos o F := (hr.pos.app Pos.var).sub (Primrec.const 1)
  refine hp.tracks fun s x hs => ?_
  have he : ap r s = {(ans (p x)).toNat} := e s x hs
  change 1 ∈ ap r s ↔ p x
  by_cases hv : p x <;> simp [he, hv, ans]

/-! ### Connecting the oracle to computability of functions -/

open Primrec

private def readOracle (r : Info) : Info :=
  {k | k.unpair.2 ∈ ap r {k.unpair.1}}

private theorem pos_readOracle {f : Info → Info} (h : Pos o f) :
    Pos o (fun x => readOracle (f x)) :=
  h.askNat (snd.comp unpair) (fst.comp unpair)

private theorem readOracle_eq {r : Info} (h : Names r o) : readOracle r = graph o :=
  Set.ext fun k => by
    change k.unpair.2 ∈ ap r {k.unpair.1} ↔ _
    have e (i : ℕ) : ap r {i} = {o i} := h _ _ rfl
    rw [e]
    exact eq_comm

/-- Computability of a numerical function is equivalent to having c.e. graph. -/
theorem graph_iff {f : ℕ → ℕ} : Comp o f ↔ CE o (graph f) := by
  constructor
  · rintro ⟨r, hr, e⟩
    rw [← readOracle_eq e]
    exact (pos_readOracle hr.pos).ce
  · intro hf
    let F (s : Info) : Info := {k | ∃ n ∈ s, Nat.pair n k ∈ graph f}
    have hp : Pos o F :=
      ((Pos.var.sub snd).and (hf.pos.sub (Primrec₂.natPair.comp snd fst))).ex
    refine hp.tracks ?_
    rintro s n (rfl : s = {n})
    change F {n} = {f n}
    refine Set.ext fun k => ?_
    simp only [F, graph, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      exists_eq_left, Nat.unpair_pair]
    exact eq_comm

theorem orcl : Comp o o := graph_iff.mpr Pos.oracle.ce

/-- Enlarge the oracle (transitivity of Turing reducibility in case `α = Oracle`). -/
theorem mono {x : α} (hx : Comp o x) (ho : Comp o' o) : Comp o' x := by
  obtain ⟨r, hr, e⟩ := hx
  exact ⟨r, hr.mono (graph_iff.mp ho), e⟩

/-- The oracle can equivalently be taken as an input. -/
theorem discharge {x : α} (hx : Comp o x) :
    Comp 0 (fun _ : {z : Oracle // z = o} => x) := by
  obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hx
  refine ((Pos.of_re hr).app (pos_readOracle Pos.var)).tracks ?_
  rintro s ⟨_, rfl⟩ hs
  simpa only [readOracle_eq hs] using e

end Comp

end
end OAI.MathematicalPhysics.NewtonianGravity.Four
