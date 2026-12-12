module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Language
public import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Language
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Image

/-!
# Transfer over a finite first-order theory

`Event P` records a proof using finitely many assumptions transferred across
all contexts. It packages the theory as one formula in the one-sorted syntax.
The construction of an event must be exposed to project its formula.

Each one-sorted structure gives a many-sorted reduct. The converse construction
for standard models requires checking symbol agreement on a finite support.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel
open HerbrandSearch

universe u

/-! ## From any raw model to a many-sorted model

Sorts are encoded in the raw model via unary symbols ("normalization"),
`un` with index the sort key. Elements of the sort are the range of its
normalization function. Thus, interpreting the entire many-sorted language
requires no structural conditions whatsoever on the raw model.
-/

def reduct (C : Type u) (w : World) : ManySortedModel C where
  ty A := Set.range (w.un A.key)
  fn A t _ :=
    ⟨w.un A.key (w.con (Nat.pair A.key t.key)), _, rfl⟩
  app {A B} g x :=
    ⟨w.un B.key (w.bin (Nat.pair A.key B.key) g.val x.val), _, rfl⟩
  truth p := w.truth p.val

/-! ## From a standard context to a raw model -/

/-- Labels are semantic data to enter into a dictionary for standard
interpretation. -/
inductive Label (C : Type u)
  | sort (A : Fam C)
  | sym (A : Fam C) (t : Tag) (f : ∀ c, A c)

/-- We record dependencies on labels via these trees. -/
inductive Trace (C : Type u)
  | empty
  | leaf (l : Label C)
  | pair (left right : Trace C)

variable {C : Type u}

def Label.key : Label C → ℕ
  | .sort A => 2 * A.key
  | .sym A t _ => 2 * Nat.pair A.key t.key + 1

/-- Realization of a many-sorted model in a raw model, relative to a function
`k : Label → Label` marking a suitable set of "good" labels (its fixed
points). In one important case, for standard many-sorted models, this function will
look up the label's key in a dictionary. In the other important case,
for the reduct of a raw model, it is simply `id`.
-/
structure Worldward (k : Label C → Label C) (M : ManySortedModel C) (w : World) where
  enc (A : Fam C) : M.ty A → w.D
  inj (A : Fam C) (h : k (.sort A) = .sort A) : Function.Injective (enc A)
  onto (A : Fam C) (h : k (.sort A) = .sort A) :
    Set.range (enc A) = Set.range (w.un A.key)
  fn (A : Fam C) (t : Tag) (f : ∀ c, A c)
      (h : k (.sort A) = .sort A) (hf : k (.sym A t f) = .sym A t f) :
    enc A (M.fn A t f) = w.un A.key (w.con (Nat.pair A.key t.key))
  app (A B : Fam C)
      (ha : k (.sort A) = .sort A) (hb : k (.sort B) = .sort B)
      (hab : k (.sort (A ⟶ₛ B)) = .sort (A ⟶ₛ B))
      (g : M.ty (A ⟶ₛ B)) (x : M.ty A) :
    enc B (M.app g x) = w.un B.key
      (w.bin (Nat.pair A.key B.key) (enc (A ⟶ₛ B) g) (enc A x))
  truth (hp : k (.sort .prop) = .sort .prop) (x : M.ty .prop) :
    M.truth x ↔ w.truth (enc .prop x)

def worldwardRefl (C : Type u) (w : World) : Worldward id (reduct C w) w where
  enc _ := Subtype.val
  inj _ _ := Subtype.val_injective
  onto _ _ := Subtype.range_val
  fn _ _ _ _ _ := rfl
  app _ _ _ _ _ _ _ := rfl
  truth _ _ := Iff.rfl

/-! ## Events -/

/-- Explicit theory and bookkeeping to certify validity in standard
contexts.

Think of `trail` as a tree-valued decoration on the formula recording the
labels it needs. If the dictionary recovers those labels, the tree obtained
with `k` the dictionary lookup agrees with the tree obtained with
`k = id`, and we get validity.

We only ever combine trails with `pair`; a single label `l` contributes
`leaf (k l)`. This design allows the agreement proof by reflexivity. -/
structure Ev (C : Type u) where
  fm : Fm
  trail : (Label C → Label C) → Trace C
  valid : ∀ k, trail k = trail id → ∀ c w, Worldward k (std c) w → fm.eval w []

/-- `P` holds whenever the reduct is saturated and a single raw sentence
holds, which is true in the standard contexts (in the sense of `Ev`). -/
structure Event (P : ManySortedModel C → Prop) extends Ev C where
  good : ∀ w, (reduct C w).Saturated → fm.eval w [] → P (reduct C w)

def Ev.top (C : Type u) : Ev C where
  fm := .eq (.con 0) (.con 0)
  trail _ := .empty
  valid _ _ _ _ _ := rfl

def Ev.conj (e d : Ev C) : Ev C where
  fm := .conj e.fm d.fm
  trail k := .pair (e.trail k) (d.trail k)
  valid k h c w r :=
    ⟨e.valid k (Trace.pair.inj h).1 c w r, d.valid k (Trace.pair.inj h).2 c w r⟩

variable {P Q : ManySortedModel C → Prop}

def Event.of_forall (h : ∀ M, P M) : Event P where
  toEv := Ev.top _
  good _ _ _ := h _

def Event.and (e : Event P) (d : Event Q) : Event (fun M => P M ∧ Q M) where
  toEv := e.toEv.conj d.toEv
  good _ hs h := ⟨e.good _ hs h.1, d.good _ hs h.2⟩

def Event.mono (e : Event P) (h : ∀ M, P M → Q M) : Event Q where
  toEv := e.toEv
  good _ hs hh := h _ (e.good _ hs hh)

def Event.mp (e : Event P) (d : Event (fun M => P M → Q M)) : Event Q :=
  (e.and d).mono fun _ h => h.2 h.1

def saturated (C : Type u) : Event (fun M : ManySortedModel C => M.Saturated) where
  toEv := Ev.top _
  good _ hs _ := hs

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
