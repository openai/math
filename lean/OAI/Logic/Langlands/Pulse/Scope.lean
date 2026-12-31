module

public import OAI.NumberTheory.Langlands.UFrame.Transfer.Ultra

/-!
# Raw sequences with implicit indexing

Optional mode for working with raw sequences—even dependent data—when
`UFrame` and `ultra` are used.

* `[Scope]`: ultrafilter world.
* `[Tick]`: index in that world.
* `x : ∀ [Tick], X`: raw sequence. `X` can itself depend on `[Tick]`.
* `Often (x+y ≤ z)`: AE. `glim x`: external germ.
* `pulse [h1,h2]`: tactic to lower(AE with h1,h2) and prove pointwise.

When using several nested such arguments, remember which level you
are at: implicit tick arguments use the most recent local instance.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.Logic.Langlands.Pulse

open NumberTheory.Langlands

/-- An ultrafilter world. One in scope at a time. -/
class Scope where
  Index : Type
  uf : UFrame Index

export Scope (Index uf)

variable [Scope]

/-- Current index in the ultrafilter. -/
class Tick where
  val : Index

instance : Nonempty Tick := ⟨⟨Classical.choice uf.nonempty⟩⟩

/-- The AE assertion. -/
def Often (p : ∀ [Tick], Prop) : Prop := ∀ᶠ i in uf.f, @p ⟨i⟩

@[ultra_rule]
lemma often_iff (p : ∀ [Tick], Prop) : Often p ↔ ∀ᶠ i in uf.f, @p ⟨i⟩ := .rfl

universe u

/-- Germ of a sequence (in a fixed type). -/
def glim {α : Type u} (x : ∀ [Tick], α) : uf.H α :=
  uf.cls fun i => @x ⟨i⟩

/-- representative as a trajectory. -/
def grep {α : Type u} (x : uf.H α) [Tick] : α :=
  x.rep Tick.val

@[ultra_rule]
lemma glim_eq {α : Type u} (x : ∀ [Tick], α) :
    glim x = uf.cls (fun i => @x ⟨i⟩) := rfl

@[simp] lemma glim_grep {α : Type u} (x : uf.H α) : glim (grep x) = x :=
  x.eq_cls_rep.symm

lemma glim_eq_iff {α : Type u} {x y : ∀ [Tick], α} :
    glim x = glim y ↔ Often (x = y) := uf.cls_eq

section

variable {p q : ∀ [Tick], Prop}

lemma Often.pure (h : ∀ [Tick], p) : Often p :=
  .of_forall fun i => @h ⟨i⟩

lemma Often.exists_tick (hp : Often p) : ∃ t : Tick, @p t := by
  obtain ⟨_, h⟩ := hp.exists
  exact ⟨_, h⟩

lemma Often.imp (hp : Often p) (h : ∀ [Tick], p → q) : Often q :=
  hp.mono fun i => @h ⟨i⟩

lemma Often.and (hp : Often p) (hq : Often q) : Often (p ∧ q) :=
  Eventually.and hp hq

lemma often_not : Often (¬p) ↔ ¬ Often p := Ultrafilter.eventually_not

lemma often_const (P : Prop) : Often P ↔ P := eventually_const

end

section Quantifiers

variable {α : ∀ [Tick], Sort u} {p : ∀ [Tick], α → Prop}
variable [∀ [Tick], Nonempty α]

lemma Often.choose (h : Often (∃ x, p x)) :
    ∃ x : ∀ [Tick], α, Often (p x) :=
  ⟨Classical.epsilon p, h.imp fun h => Classical.epsilon_spec h⟩

lemma often_exists : Often (∃ x, p x) ↔ ∃ x : ∀ [Tick], α, Often (p x) :=
  ⟨Often.choose, fun ⟨_, h⟩ => h.imp fun h => ⟨_, h⟩⟩

lemma often_forall : Often (∀ x, p x) ↔ ∀ x : ∀ [Tick], α, Often (p x) := by
  simpa only [← often_not, not_exists, not_not] using
    not_congr (often_exists (p := fun x => ¬ p x))

end Quantifiers

/-- Lower goal via `ultra`, then work pointwise (tick instance in scope).
E.g. `pulse [h₁,h₂]; intro h₁ h₂` or `pulse [h₁,h₂] with h₁ h₂`. -/
scoped syntax &"pulse" (" [" term,* "]")? (" with" (ppSpace colGt ident)+)? : tactic
macro_rules
  | `(tactic| pulse $[[$hs,*]]? $[with $ns*]?) => do
    let last ← match ns with
      | some ns => `(tactic| intro $ns*)
      | none => `(tactic| skip)
    `(tactic| (ultra $[[$hs,*]]? with i
               let : Tick := ⟨i⟩
               $last:tactic))

end OAI.Logic.Langlands.Pulse
