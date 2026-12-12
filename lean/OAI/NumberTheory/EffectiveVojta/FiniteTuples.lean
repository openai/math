module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Operations

/-!
# External finite tuples of internal elements

`M.list` and `M.pack` produce an internal list and a function on internal
naturals, respectively. Use `list_nil` and `list_cons` for the list equations.
-/

public section

namespace OAI.NumberTheory.EffectiveVojta

universe u
variable {C : Type u}

/-- The list sort. -/
abbrev Fam.list (A : Fam C) : Fam C :=
  ⟨.join (tag% "list") A.tag, fun c => List (A c), fun _ => ⟨[]⟩⟩

namespace ManySortedModel

variable (M : ManySortedModel C) {A B : Fam C}

@[expose] section

def lnil : M.ty A.list :=
  M.fn A.list (tag% "List.nil") (fun _ => [])

def lcons (x : M.ty A) (xs : M.ty A.list) : M.ty A.list :=
  M.fn (A ⟶ₛ A.list ⟶ₛ A.list) (tag% "List.cons") (fun _ => List.cons) x xs

def lmem (x : M.ty A) (xs : M.ty A.list) : Prop :=
  M.fn (A ⟶ₛ A.list ⟶ₛ .prop) (tag% "List.Mem") (fun c (x : A c) (xs : List (A c)) => x ∈ xs) x xs

def lappend (xs ys : M.ty A.list) : M.ty A.list :=
  M.fn (A.list ⟶ₛ A.list ⟶ₛ A.list) (tag% "List.append")
    (fun c (xs ys : List (A c)) => xs ++ ys) xs ys

def lmap (f : M.ty (A ⟶ₛ B)) (xs : M.ty A.list) : M.ty B.list :=
  M.fn ((A ⟶ₛ B) ⟶ₛ A.list ⟶ₛ B.list) (tag% "List.map") (fun _ => List.map) f xs

def llength (xs : M.ty A.list) : M.N :=
  M.fn (A.list ⟶ₛ .nat) (tag% "List.length") (fun _ => List.length) xs

def lgetD (xs : M.ty A.list) (i : M.N) (d : M.ty A) : M.ty A :=
  M.fn (A.list ⟶ₛ .nat ⟶ₛ A ⟶ₛ A) (tag% "List.getD") (fun _ => List.getD) xs i d

def lsum [∀ c, Add (A c)] [∀ c, Zero (A c)] (xs : M.ty A.list) : M.ty A :=
  M.fn (A.list ⟶ₛ A) (tag% "List.sum") (fun c (l : List (A c)) => l.sum) xs

def lprod [∀ c, Mul (A c)] [∀ c, One (A c)] (xs : M.ty A.list) : M.ty A :=
  M.fn (A.list ⟶ₛ A) (tag% "List.prod") (fun c (l : List (A c)) => l.prod) xs

def lrange (n : M.N) : M.ty Fam.nat.list :=
  M.fn (.nat ⟶ₛ Fam.nat.list) (tag% "List.range") (fun _ => List.range) n

/-- Internal sum along a range; built from the internal operations
`lsum`, `lmap`, `lrange` above. -/
def lsumRange [∀ c, Add (A c)] [∀ c, Zero (A c)] (n : M.N) (f : M.ty (.nat ⟶ₛ A)) : M.ty A :=
  M.lsum (M.lmap f (M.lrange n))

end

/-- Internal list associated to an external finite tuple of internal elements. -/
def list (l : List (M.ty A)) : M.ty A.list :=
  l.foldr M.lcons M.lnil

theorem list_nil : M.list (A := A) [] = M.lnil := by rfl

theorem list_cons (x : M.ty A) (xs : List (M.ty A)) :
    M.list (x :: xs) = M.lcons x (M.list xs) := by rfl

attribute [irreducible] list

/-- Pack an external finite sequence of internal elements as an internal function.
`d` supplies the default value outside the range. -/
@[expose] def pack (d : M.ty A) {n : ℕ} (f : Fin n → M.ty A) : M.ty (.nat ⟶ₛ A) :=
  M.fn (A.list ⟶ₛ A ⟶ₛ .nat ⟶ₛ A) (tag% "List.getD.defaultFirst")
    (fun c (l : List (A c)) d i => l.getD i d) (M.list (List.ofFn f)) d

end ManySortedModel
end OAI.NumberTheory.EffectiveVojta
