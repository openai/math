module

public import OAI.NumberTheory.BirchSwinnertonDyer.Edge
import Mathlib.RingTheory.FreeRing

/-!
# Terms for identities, tests and objectives

Free ring syntax. Every cut and rewrite in an actual net may be combined into
operators by the ring structure; this separate syntax lets us e.g. evaluate such a
construction on a filtration grade, or use it to formulate an extremal problem
over different nets.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open BSD.P3.Radial

private structure TermImpl (α : Type) where
  carrier : Type
  [ring : Ring carrier]
  gen : α → carrier

attribute [local instance] TermImpl.ring

-- Avoid large defeq checks when working in the term ring.
private opaque syntaxBox (α : Type) :
    {S : TermImpl α // S = { carrier := FreeRing α, gen := FreeRing.of }} :=
  ⟨_, rfl⟩

/-- Ring terms in cut and rewrite operations. -/
def Term (I : Type) : Type :=
  (syntaxBox (Zone I ⊕ Edge I × ℝ × ℝ)).val.carrier

@[no_expose] instance (I : Type) : Ring (Term I) :=
  (syntaxBox (Zone I ⊕ Edge I × ℝ × ℝ)).val.ring

namespace Term

variable {I J : Type}

def cut (s : Zone I) : Term I := (syntaxBox _).val.gen (.inl s)
def wr (e : Edge I) (r a : ℝ) : Term I := (syntaxBox _).val.gen (.inr (e, r, a))

@[elab_as_elim, induction_eliminator]
protected lemma inductionOn {P : Term I → Prop} (t : Term I)
    (negOne : P (-1)) (cut : ∀ s, P (cut s)) (wr : ∀ e r a, P (wr e r a))
    (add : ∀ t u, P t → P u → P (t + u))
    (mul : ∀ t u, P t → P u → P (t * u)) : P t := by
  revert P t
  unfold cut wr Term instRingTerm
  rw [(syntaxBox _).prop]
  intro P t negOne cut wr add mul
  induction t using FreeRing.induction_on with
  | neg_one => exact negOne
  | of b =>
    rcases b with s | ⟨e, r, a⟩
    · exact cut s
    · exact wr e r a
  | add t u ht hu => exact add _ _ ht hu
  | mul t u ht hu => exact mul _ _ ht hu

variable {A : Type*} [Ring A]

private lemma exists_eval (c : Zone I → A) (w : Edge I → ℝ → ℝ → A) :
    ∃ f : Term I →+* A, (∀ s, f (cut s) = c s) ∧ ∀ e r a, f (wr e r a) = w e r a := by
  unfold cut wr Term instRingTerm
  rw [(syntaxBox _).prop]
  dsimp only
  exact ⟨FreeRing.lift (Sum.elim c fun t => w t.1 t.2.1 t.2.2), by simp⟩

def eval (c : Zone I → A) (w : Edge I → ℝ → ℝ → A) : Term I →+* A :=
  (exists_eval c w).choose

@[simp] lemma eval_cut (c : Zone I → A) (w s) : eval c w (cut s) = c s :=
  (exists_eval c w).choose_spec.1 s

@[simp] lemma eval_wr (c : Zone I → A) (w e r a) : eval c w (wr e r a) = w e r a :=
  (exists_eval c w).choose_spec.2 e r a

@[ext] lemma hom_ext {f g : Term I →+* A} (hc : ∀ s, f (cut s) = g (cut s))
    (hw : ∀ e r a, f (wr e r a) = g (wr e r a)) : f = g := by
  ext t
  induction t <;> simp_all

end Term

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
