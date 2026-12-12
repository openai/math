module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCriterion
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SolutionSearch
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Formulas

/-!
# First-order theory and query for a search request

`Request.cfg` combines the theory recorded in the event with a query excluding
failure of the proposed output. Its parameters represent the input and output
codes as numerals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch Shallow Encodable

universe u

variable {C : Type u} {I O : Type} [Primcodable I] [Primcodable O]
  [Nonempty I] [Nonempty O] [Named I] [Named O]

namespace Configure

section Clock
variable (C)

def z : T (C := C) [] .nat := .fn .nat (tag% "zero") (fun _ => (0 : ℕ))

def tick : T (C := C) [.nat] .nat :=
  .app (.fn (.nat ⟶ₛ .nat) (tag% "succ") (fun _ => Nat.succ)) (.var .zero)

def clock : Clock := ⟨(z C).raw, (tick C).raw⟩

end Clock

def trail (k : Label C → Label C) : Trace C :=
  .pair ((z C).trail k) ((tick C).trail k)

def dec (X : Type) [Primcodable X] [Nonempty X] [Named X]
    {Γ : List (Fam C)} : T Γ (.nat ⟶ₛ .quote X) :=
  .fn (.nat ⟶ₛ .quote X) (tag% "decodeD") (fun _ => decodeD X)

def query (Bad : C → I → O → Prop) : F (C := C) [.nat, .nat] :=
  let f := T.fn (.quote I ⟶ₛ .quote O ⟶ₛ .prop) (tag% "Shadow.Bad") Bad
  let x := (dec I).app (.var .zero)
  let y := (dec O).app (.var (.succ .zero))
  .neg (.truth ((f.app x).app y))

end Configure

variable {P : I → Prop} {Bad : C → I → O → Prop}

/-- Extract finite syntax to feed the search. -/
def Request.cfg (r : Request P Bad) : Config where
  clock := Configure.clock C
  theory := r.evt.fm
  query := (Configure.query Bad).raw

def Request.trail (r : Request P Bad) (k : Label C → Label C) : Trace C :=
  .pair (r.evt.trail k) (.pair (Configure.trail k) ((Configure.query Bad).trail k))

variable {k : Label C → Label C} {M : ManySortedModel C} {w : World}

namespace Configure

theorem clock_spec (g : Worldward k M w) (h : trail k = trail id) (n : ℕ) :
    g.enc .nat (M.raw n) = w.un (Fam.nat (C := C)).key ((clock C).num w n) := by
  obtain ⟨h₁, h₂⟩ := Trace.pair.inj h
  induction n with
  | zero =>
    rw [Clock.num]
    exact (z C).correct g h₁ (.nil _)
  | succ n ih =>
    rw [Clock.num]
    exact (tick C).correct g h₂ ((Match.nil _).cons ih)

theorem query_spec (g : Worldward k M w) (hc : trail k = trail id)
    (hq : (query Bad).trail k = (query Bad).trail id) (i : I) (o : O) :
    (¬M.test Bad i o) ↔ (query Bad).raw.eval w
      [(clock C).num w (encode i), (clock C).num w (encode o)] := by
  rw [test, quote_eq, quote_eq]
  exact (query Bad).correct g hq
    (((Match.nil _).cons (clock_spec g hc _)).cons (clock_spec g hc _))

end Configure

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
