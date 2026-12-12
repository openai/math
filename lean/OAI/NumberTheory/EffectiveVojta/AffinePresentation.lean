module

public import OAI.NumberTheory.EffectiveVojta.ModelContactEncoding
public import OAI.NumberTheory.EffectiveVojta.HeightEncoding
public import OAI.NumberTheory.EffectiveVojta.HomogeneousContactEncoding
public import OAI.NumberTheory.EffectiveVojta.Problem.PatchEncoding
import OAI.NumberTheory.EffectiveVojta.ProjectiveSetup
import OAI.NumberTheory.Transcendence.Eff.External

/-!
# From affine presentations to solver inputs

The compiler is primitive recursive on codes for graph equations, local section
tuples and contact data. Every valid presentation compiles to an encoding of
the same problem. Such presentations exist for every problem.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

/-- Source format: just like `Input`, with more specific payloads.
`ViaHeight` for each height; one of `ModelInput` and `HomInput`
according to the contact version of the problem. -/
abbrev Source :=
  (Coeff × List (EqPatch × ViaHeight × ViaHeight × (ModelInput ⊕ HomInput))) × (ℕ × RatCode)

namespace Source

-- Large product
set_option synthInstance.maxSize 1000

section Contact

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K} {D : Set X}

def GoodContact (c : Contact π D) (a : Patch π) (α : K) (v : ModelInput ⊕ HomInput) : Prop :=
  match c, v with
  | .inl m, .inl i => ModelInput.Valid m a α i
  | .inr m, .inr i => HomInput.Valid m a α i
  | _, _ => False

def compileContact (n : ℕ) (v : ModelInput ⊕ HomInput) : ContactCode :=
  Sum.casesOn v (ModelInput.compile n) (HomInput.compile n)

attribute [local irreducible] Primrec
open Primrec in
theorem primrec_compileContact : Primrec₂ compileContact :=
  .mk (snd.sumCasesOn
    (.mk (ModelInput.primrec_compile.comp (fst.comp fst) snd))
    (.mk (HomInput.primrec_compile.comp (fst.comp fst) snd)))

private theorem contact_sound {c : Contact π D} {a : Patch π} {α : K}
    {v : ModelInput ⊕ HomInput} (h : GoodContact c a α v) :
    c.Presented α a (compileContact a.n v) := by
  cases c <;> cases v
  · exact ModelInput.Valid.sound h
  · exact False.elim h
  · exact False.elim h
  · exact HomInput.Valid.sound h

private theorem contact_exists [IsProper π] (c : Contact π D) (a : Patch π)
    {α : K} {q : Coeff} (h : q.Represents α) : ∃ v, GoodContact c a α v := by
  cases c with
  | inl m =>
    obtain ⟨i, hi⟩ := ModelInput.exists_valid m a h
    exact ⟨.inl i, hi⟩
  | inr m =>
    obtain ⟨i, hi⟩ := HomInput.exists_valid m a h
    exact ⟨.inr i, hi⟩

end Contact

abbrev Item := EqPatch × ViaHeight × ViaHeight × (ModelInput ⊕ HomInput)

def Good (P : Problem) (α : P.K) (a : Patch P.π) (i : Item) : Prop :=
  i.1.Encodes α a ∧
  ViaHeight.Valid P.hKD P.f a α i.2.1 ∧
  ViaHeight.Valid P.hA P.f a α i.2.2.1 ∧
  GoodContact P.contact a α i.2.2.2

/-- Meaning that `s` presents this problem instance. -/
def Valid (P : Problem) (α : P.K) (s : Source) : Prop :=
  s.1.1.Represents α ∧ s.2.1 = P.b ∧ s.2.2.val = P.ε ∧
    List.Forall₂ (Good P α) P.patches s.1.2

def compileItem (i : Item) : EqPatch × Packet :=
  (i.1, ViaHeight.compile i.1.1 i.2.1, ViaHeight.compile i.1.1 i.2.2.1,
    compileContact i.1.1 i.2.2.2)

/-- Compile from this format to the more general format. -/
def compile (s : Source) : Input :=
  ((s.1.1, s.1.2.map compileItem), s.2)

section
attribute [local irreducible] Primrec
open Primrec

theorem primrec_compileItem : Primrec compileItem :=
  pair fst (pair (ViaHeight.primrec_compile.comp (fst.comp fst) (fst.comp snd))
    (pair (ViaHeight.primrec_compile.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (primrec_compileContact.comp (fst.comp fst) (snd.comp (snd.comp snd)))))

theorem primrec_compile : Primrec compile :=
  pair (pair (fst.comp fst) ((snd.comp fst).list_map (.mk (primrec_compileItem.comp snd)))) snd

end

variable {P : Problem} {α : P.K} {s : Source}

/-- Thus one applies the solver directly on the compilation,
with output equations in this presentation. -/
theorem Valid.sound (h : Valid P α s) : P.Encoded α (compile s) := by
  obtain ⟨hk, hb, he, h⟩ := h
  have h' : List.Forall₂ (fun a i => a ∈ P.patches ∧ Good P α a i) P.patches s.1.2 :=
    (List.forall₂_and_left _ _).mpr ⟨fun _ ha => ha, h⟩
  refine ⟨hk, hb, he, List.forall₂_map_right_iff.mpr (h'.imp ?_)⟩
  rintro a i ⟨ha, hq, hk, he, hc⟩
  change P.Row α a (compileItem i)
  have iso := P.iso_over _ ha
  rw [compileItem, hq.1]
  exact ⟨hq, hk.realizes iso, he.realizes iso, contact_sound hc⟩

private theorem item_exists {q : Coeff} (h : q.Represents α) (a : Patch P.π) :
    ∃ i, Good P α a i := by
  have := P.proper
  have := P.properY
  obtain ⟨p, hp⟩ := a.exists_encodes h
  obtain ⟨k, hk⟩ := ViaHeight.exists_valid P.hKD P.f a h
  obtain ⟨e, he⟩ := ViaHeight.exists_valid P.hA P.f a h
  obtain ⟨c, hc⟩ := contact_exists P.contact a h
  exact ⟨(p, k, e, c), hp, hk, he, hc⟩

/-- For any primitive-element presentation of the number field. -/
theorem exists_valid {q : Coeff} (h : q.Represents α) : ∃ s, Valid P α s ∧ s.1.1 = q := by
  choose i hi using item_exists h
  obtain ⟨e, he⟩ := OAI.NumberTheory.Transcendence.Effective.surjective_decodeRat P.ε
  exact ⟨((q, P.patches.map i), P.b, e), ⟨h, rfl, he,
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (fun a _ => hi a))⟩, rfl⟩

end Source

theorem Problem.coverage (P : Problem) : ∃ α u, P.Encoded α u := by
  obtain ⟨α, _, h⟩ := Coeff.exists_represents P.K
  obtain ⟨_, hs, _⟩ := Source.exists_valid (P := P) h
  exact ⟨_, _, hs.sound⟩

end OAI.NumberTheory.EffectiveVojta
