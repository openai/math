module

public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Language
public import Mathlib.Data.Nat.Pairing

/-!
# Herbrand validity test

At each finite cutoff instantiate universal formulas, introduce fresh symbols
for existential witnesses and impose finitely many equality and congruence laws.
The test enumerates Boolean tables on the resulting finite support and succeeds
if no table satisfies the countermodel constraints.

The bit lengths of the codes alone can grow exponentially with nesting depth.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch
namespace Herbrand

/-! ## Finite boolean constraints -/

/-- At `(x, some y)`: are x and y equal? At `(x, none)`: is x true? -/
abbrev Atom := ℕ × Option ℕ

abbrev Table := Atom → Bool

/-- A boolean constraint with finite support. -/
structure Test where
  support : List Atom
  eval : Table → Bool
  ext : ∀ x y, (∀ i ∈ support, x i = y i) → eval x = eval y

namespace Test

def lit (b : Bool) (i : Atom) : Test :=
  ⟨[i], fun x => x i == b, fun _ _ h => congrArg (· == b) (h _ (List.mem_cons_self ..))⟩

def lift (f : Bool → Bool → Bool) (p q : Test) : Test :=
  ⟨p.support ++ q.support, fun x => f (p.eval x) (q.eval x), fun x y h =>
    congr (congrArg f (p.ext x y fun i hi => h i (List.mem_append.mpr (.inl hi))))
      (q.ext x y fun i hi => h i (List.mem_append.mpr (.inr hi)))⟩

def and := lift (· && ·)

def or := lift (· || ·)

def imp := lift (fun a b => (!a) || b)

def top : Test := ⟨[], fun _ => true, fun _ _ _ => rfl⟩

def meet (n : ℕ) (f : ℕ → Test) : Test :=
  (List.range n).foldr (fun i p => (f i).and p) top

def setBit (i : Atom) (t : Table) (b : Bool) : Table :=
  fun j => if j = i then b else t j

def options (support : List Atom) : List Table :=
  support.foldr (fun i l => l.flatMap (fun t => [setBit i t false, setBit i t true]))
    [fun _ => false]

def feasible (p : Test) : Bool :=
  (options p.support).any p.eval

end Test

/-! ## A world of ground terms

Use all natural numbers as names. Some name explicitly constructed terms,
including witness terms with the position of the existential in the
problem formula tree. Other numbers can just be treated as variables.
-/

def pack (l : List ℕ) : ℕ :=
  l.foldr (fun i j => Nat.pair i j + 1) 0

def term (key args : List ℕ) : ℕ :=
  Nat.pair (pack key) (pack args) + 1

/-- Dummy predicate; this world is used only for computations on terms. -/
abbrev ground : World where
  D := ℕ
  con k := term [0, k] []
  un k x := term [1, k] [x]
  bin k x y := term [2, k] [x, y]
  truth _ := True

def witness (path args : List ℕ) : ℕ :=
  term (3 :: path) args

/-! ## Herbrand tests -/

/-- `b` signals whether seeking satisfaction or refutation. Paths are
stored reversed (outermost node last). -/
def game (n : ℕ) (φ : Fm) (b : Bool) (path e : List ℕ) : Test :=
  match φ with
  | .eq t u => .lit b (t.eval ground e, some (u.eval ground e))
  | .truth t => .lit b (t.eval ground e, none)
  | .neg ψ => game n ψ (!b) (0 :: path) e
  | .conj ψ χ =>
    let p := game n ψ b (0 :: path) e
    let q := game n χ b (1 :: path) e
    if b then p.and q else p.or q
  | .all ψ =>
    if b then Test.meet n (fun x => game n ψ b (0 :: path) (x :: e))
    else game n ψ b (0 :: path) (witness path e :: e)

def eqTest (x y : ℕ) : Test := .lit true (x, some y)

def truthTest (x : ℕ) : Test := .lit true (x, none)

local infixr:35 " ⋏ₜ " => Test.and
local infixr:25 " ⇒ₜ " => Test.imp

/-- Reflexivity, symmetry, transitivity and compatibility with symbols. -/
def laws (k x y z w : ℕ) : Test :=
  eqTest x x ⋏ₜ
  (eqTest x y ⇒ₜ eqTest y x) ⋏ₜ
  (eqTest x y ⇒ₜ eqTest y z ⇒ₜ eqTest x z) ⋏ₜ
  (eqTest x y ⇒ₜ eqTest (ground.un k x) (ground.un k y)) ⋏ₜ
  (eqTest x y ⇒ₜ eqTest z w ⇒ₜ eqTest (ground.bin k x z) (ground.bin k y w)) ⋏ₜ
  (eqTest x y ⇒ₜ truthTest x ⇒ₜ truthTest y)

def congrTest (n : ℕ) : Test :=
  .meet n fun k => .meet n fun x => .meet n fun y => .meet n fun z =>
    .meet n fun w => laws k x y z w

/-- Goal: countermodel to `φ → ψ` (with the specified parameters). -/
def goal (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) : Test :=
  congrTest n ⋏ₜ
  game n φ true [0] [] ⋏ₜ
  game n ψ false [1] [c.num ground p.1, c.num ground p.2]

end Herbrand

/-- Stage `n` of the search. Returns true only for validity; for validity
it returns true at some stage. -/
def check (c : Clock) (φ ψ : Fm) (p : ℕ × ℕ) (n : ℕ) : Bool :=
  !(Herbrand.goal c φ ψ p n).feasible

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
