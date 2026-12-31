module
public import OAI.Tactic.RelationalAlgebra.Step

/-!
Combinators for the Claim induction generated proof terms (see `Band.Claim.Meta`).
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Band.Claim

open RelationalAlgebra

/-! Macro notation here expands directly to the syntax in RelationalAlgebra.Op. -/
local notation "one" => (nat_lit 1)
local notation "𝔹" => BitVec one
local notation "yes" => Op.lit one one
local notation "no" => Op.lit one (nat_lit 0)
local infixr:55 " &₁ " => Op.and one
local notation "H["x"]" => @Eq 𝔹 x yes
local notation "Imp["x","y"]" => Op.or one (Op.not one x) y

/-! ## Guarded facts

A guarded fact is a proof of `H[guard] → P`. When using one as
antecedent of a new guard-producing challenge, we conjoin guards.
-/

theorem raw (P : Prop) (p : P) : H[yes] → P := fun _ => p

theorem both (P Q : Prop) (x y : 𝔹)
    (p : H[x] → P) (q : P → H[y] → Q) :
    H[x &₁ y] → Q :=
  fun h => q (p (Step.andLeft _ _ h)) (Step.andRight _ _ h)

theorem firstTrue (P Q : Prop) (y : 𝔹)
    (p : H[yes] → P) (q : P → H[y] → Q) :
    H[y] → Q := q (p rfl)

theorem secondTrue (P Q : Prop) (x : 𝔹)
    (p : H[x] → P) (q : P → H[yes] → Q) :
    H[x] → Q := fun h => q (p h) rfl

theorem sideL (x : 𝔹) (P Q : Prop) (p : H[x] → P ∧ Q) :
    H[x] → P := fun h => (p h).1

theorem sideR (x : 𝔹) (P Q : Prop) (p : H[x] → P ∧ Q) :
    H[x] → Q := fun h => (p h).2

theorem unguard (x : 𝔹) (h : H[yes] → H[x]) : H[x] := h rfl

theorem imp :
    ∀ (x y : 𝔹), (H[x] → H[y]) → H[Imp[x,y]] := by decide

/-! ## Rank induction -/

def Score := Nat × Nat × Nat
def Earlier : Score → Score → Prop :=
  Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)
def pt (w : Nat) (rank : BitVec w) (priority measure : Nat) : Score :=
  (rank.toNat, priority, measure)

/-- Type of bundles. -/
def Pack := Score → Prop

def pair (L R : Pack) : Pack := fun s => L s ∧ R s

def Down (A : Pack) (s : Score) : Prop :=
  ∀ t, Earlier t s → A t

theorem rekey (A : Pack) (s t : Score) (d : Down A s) (e : t = s) :
    Down A t := e.symm ▸ d

def Step (A P : Pack) : Prop :=
  ∀ s, Down A s → P s

theorem pairStep (A L R : Pack) (l : Step A L) (r : Step A R) :
    Step A (pair L R) := fun s d => ⟨l s d, r s d⟩

def Done (A : Pack) : Prop := ∀ s, A s

theorem done (A : Pack) (h : Step A A) : Done A := by
  have wf : WellFounded Earlier :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf
  exact fun s => wf.induction (C := A) s h

def Incl (A P : Pack) : Prop := ∀ s, A s → P s

theorem here (A : Pack) : Incl A A := fun _ h => h

theorem goL (A L R : Pack) (i : Incl A (pair L R)) :
    Incl A L := fun s h => (i s h).1

theorem goR (A L R : Pack) (i : Incl A (pair L R)) :
    Incl A R := fun s h => (i s h).2

/-- A claim at one key and index, when proving all claims at score s.
P is the (geometric) predicate; v g e are “valid”, “guard” and “effect”. -/
def AtScore (s t : Score) (P : Prop) (v g e : 𝔹) : Prop :=
  t = s → H[v] → H[g] → P → H[e]

/-- Project out a claim from the bundle. -/
def Access (A : Pack) (t : Score) (P : Prop) (v g e : 𝔹) : Prop :=
  A t → H[v] → H[g] → P → H[e]

/-! ## Citing an earlier claim

`x` is the guard under which the predicate is available.
`l` tests that we can use the rank induction hypothesis.
Together with `v` and `g` for the cited claim, if these hold,
then that claim's effect `e` holds.
-/

def Test (s t : Score) (x l : 𝔹) : Prop :=
  H[x] → H[l] → Earlier t s

theorem cite (A : Pack) (s t : Score) (x l : 𝔹) (P : Prop) (v g e : 𝔹)
    (ih : Down A s) (test : Test s t x l) (a : H[x] → P) (claim : Access A t P v g e) :
    H[Imp[x &₁ l &₁ v &₁ g, e]] := by
  apply imp
  intro h
  have hx := RelationalAlgebra.Step.andLeft _ _ h
  have r := RelationalAlgebra.Step.andRight _ _ h
  have hl := RelationalAlgebra.Step.andLeft _ _ r
  have r := RelationalAlgebra.Step.andRight _ _ r
  exact claim (ih t (test hx hl)) (RelationalAlgebra.Step.andLeft _ _ r) (RelationalAlgebra.Step.andRight _ _ r) (a hx)

section
variable (w : Nat) (r r' : BitVec w) (p p' m m' : Nat) (x : 𝔹)

theorem strict :
    Test (pt w r p m) (pt w r' p' m') x (Op.ult w r' r) :=
  fun _ h => Prod.Lex.left _ _ ((RelationalAlgebra.Step.ult_iff r' r).mp h)

private theorem weak (better : H[x] → Prod.Lex Nat.lt Nat.lt (p',m') (p,m)) :
    Test (pt w r p m) (pt w r' p' m') x (Op.not one (Op.ult w r r')) := by
  intro hx h
  have le : r'.toNat ≤ r.toNat := by
    apply Nat.le_of_not_gt
    intro lt
    have e := (RelationalAlgebra.Step.ult_iff r r').mpr lt
    rw [e] at h
    exact (by decide : ¬ H[Op.not one yes]) h
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · exact Prod.Lex.left _ _ lt
  · unfold pt
    rw [eq]
    exact Prod.Lex.right _ (better hx)

theorem tiePriority (h : Nat.blt p' p = true) :
    Test (pt w r p m) (pt w r' p' m') x (Op.not one (Op.ult w r r')) :=
  weak w r r' p p' m m' x fun _ => Prod.Lex.left _ _ (Nat.blt_eq.mp h)

theorem tieMeasure (dec : H[x] → Nat.lt m' m) :
    Test (pt w r p m) (pt w r' p m') x (Op.not one (Op.ult w r r')) :=
  weak w r r' p p m m' x fun h => Prod.Lex.right _ (dec h)
end

/-! ## End of individual claim proof / final result -/

theorem finish :
    ∀ (e : 𝔹), (H[Op.not one e] → H[no]) → H[e] := by decide

theorem goal (A : Pack) (t : Score) (P : Prop)
    (done : Done A) (claim : Access A t P yes yes no) : ¬P :=
  fun p => (by decide : ¬ H[no]) (claim (done t) rfl rfl p)

end OAI.Geometry.PlaneColoring.Band.Claim
