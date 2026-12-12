module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.TheoryExtension


namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

open HerbrandSearch

noncomputable section

universe u

variable {C : Type u} (dict : ℕ → Label C) (c : C)

namespace Dictionary

def family : Label C → Fam C
  | .sort A | .sym A _ _ => A

/-- The sort at index `i`, arbitrary if dictionary is wrong there. -/
def atSort (i : ℕ) := family (dict (2 * i))

abbrev Found (ℓ : Label C) := dict ℓ.key = ℓ

theorem at_found {A : Fam C} (ha : Found dict (.sort A)) :
    atSort dict A.key = A :=
  congrArg family ha

/-- Contains copies of all sorts we need, still in universe zero by
indexing just by the natural sort codes. -/
abbrev Domain := Σ i, atSort dict i c

def fallback : Domain dict c := ⟨0, ((atSort dict 0).nonempty c).some⟩

open Classical in
/-- Embed into domain, when possible. -/
def put (A : Fam C) : A c → Domain dict c :=
  if h : ∃ f : A c → Domain dict c, Function.Injective f then h.choose
  else fun _ => fallback dict c

theorem inj (A : Fam C) (ha : Found dict (.sort A)) :
    Function.Injective (put dict c A) := by
  have h : ∃ f : A c → Domain dict c, Function.Injective f := by
    rw [← at_found dict ha]
    exact ⟨fun x => ⟨_, x⟩, by simp [Function.Injective]⟩
  rw [put, dite_eq_left h]
  exact h.choose_spec

/-- Forget back to a given sort. -/
def read (A : Fam C) : Domain dict c → A c :=
  letI := A.nonempty c
  Function.invFun (put dict c A)

theorem read_put {A : Fam C} (ha : Found dict (.sort A)) (x : A c) :
    read dict c A (put dict c A x) = x :=
  letI := A.nonempty c
  Function.leftInverse_invFun (inj dict c A ha) x

def eval : Label C → Domain dict c
  | .sym A _ f => put dict c A (f c)
  | .sort _ => fallback dict c

def apply (A B : Fam C) (f x : Domain dict c) : Domain dict c :=
  put dict c B (read dict c (A ⟶ₛ B) f (read dict c A x))

/-- The one-sorted expansion on our domain. -/
def world : World where
  D := Domain dict c
  con i := eval dict c (dict (2 * i + 1))
  un i := put dict c (atSort dict i) ∘ read dict c (atSort dict i)
  bin i := apply dict c (atSort dict i.unpair.1) (atSort dict i.unpair.2)
  truth := read dict c .prop

theorem un {A : Fam C} (ha : Found dict (.sort A)) (x : Domain dict c) :
    (world dict c).un A.key x = put dict c A (read dict c A x) :=
  congrArg (fun B => put dict c B (read dict c B x)) (at_found dict ha)

theorem con {A : Fam C} {t : Tag} {f : ∀ c, A c} (h : Found dict (.sym A t f)) :
    (world dict c).con (Nat.pair A.key t.key) = put dict c A (f c) :=
  congrArg (eval dict c) h

theorem bin {A B : Fam C} (ha : Found dict (.sort A)) (hb : Found dict (.sort B)) :
    (world dict c).bin (Nat.pair A.key B.key) = apply dict c A B := by
  unfold world
  simp only [Nat.unpair_pair, at_found dict ha, at_found dict hb]

def expansion : Worldward (dict ∘ Label.key) (std c) (world dict c) where
  enc := put dict c
  inj := inj dict c
  onto A ha := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨put dict c A x, ?_⟩
      erw [un dict c ha, read_put dict c ha]
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (un dict c ha x).symm⟩
  fn A t f ha hf := by
    rw [con dict c hf, un dict c ha, read_put dict c ha]
    rfl
  app A B ha hb hab g x := by
    erw [bin dict c ha hb, apply, read_put dict c hab, read_put dict c ha,
      un dict c hb, read_put dict c hb]
    rfl
  truth hp x := Iff.of_eq (read_put dict c hp x).symm

end Dictionary

/-- Realize any standard many-sorted model in a raw model, given a dictionary. -/
public theorem worldward_std :
    ∃ w, Nonempty (Worldward (dict ∘ Label.key) (std c) w) :=
  ⟨_, ⟨Dictionary.expansion dict c⟩⟩

/-- A dictionary can be supplied for the trail, agreeing on that trace. -/
@[expose] public def Traceable (trail : (Label C → Label C) → Trace C) : Prop :=
  ∃ dict : ℕ → Label C, trail (dict ∘ Label.key) = trail id

end
end OAI.NumberTheory.EffectiveVojta.ManySortedModel
