module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Term

/-- Global axis names. -/
abbrev Ax (_ : Bool) := ℕ × ℝ

/-- A finite scope of global axis names. -/
abbrev Scope := ∀ b : Bool, Finset (Ax b)

abbrev idx (s : Scope) (b : Bool) := {x : Ax b // x ∈ s b}

/-- Where names resolve. -/
structure Site where
  ax : Bool → Type
  [finite : ∀ b, Finite (ax b)]
  port (b : Bool) : Ax b → Option (ax b)

attribute [instance] Site.finite

variable {s t u : Scope}

/-- Scope inclusion, as an embedding of axes. -/
def inc (h : s ≤ t) (b : Bool) : idx s b ↪ idx t b :=
  ⟨fun x => ⟨x.1, h b x.2⟩, fun _ _ e => Subtype.ext (congrArg (fun z : idx t b => z.val) e)⟩

@[simp] theorem val_inc (h : s ≤ t) {b} (x : idx s b) :
    (inc h b x).val = x.val := rfl

namespace Site

/-- A site in scope, witnessed by a specified embedding of axes. -/
def Via (σ : Site) (s : Scope) (e : ∀ b, idx s b ↪ σ.ax b) : Prop :=
  ∀ b (x : idx s b), σ.port b x.val = some (e b x)

/-- A site in scope. -/
def On (σ : Site) (s : Scope) : Prop := ∃ e, σ.Via s e

variable {σ : Site}

theorem Via.unique {e e' : ∀ b, idx s b ↪ σ.ax b}
    (h : σ.Via s e) (h' : σ.Via s e') : e = e' := by
  funext b
  ext x
  exact Option.some.inj ((h b x).symm.trans (h' b x))

theorem Via.on {e : ∀ b, idx s b ↪ σ.ax b} (h : σ.Via s e) : σ.On s := ⟨_, h⟩

def On.emb (h : σ.On s) : ∀ b, idx s b ↪ σ.ax b :=
  Classical.choose h

theorem On.via (h : σ.On s) : σ.Via s h.emb := Classical.choose_spec h

theorem Via.emb_on {e : ∀ b, idx s b ↪ σ.ax b} (h : σ.Via s e) :
    h.on.emb = e := h.on.via.unique h

theorem Via.mono {e : ∀ b, idx t b ↪ σ.ax b} (h : σ.Via t e) (l : s ≤ t) :
    σ.Via s (fun b => (inc l b).trans (e b)) :=
  fun b x => h b (inc l b x)

theorem On.mono (h : σ.On t) (l : s ≤ t) : σ.On s := (h.via.mono l).on

theorem On.emb_mono (h : σ.On t) (l : s ≤ t) :
    (h.mono l).emb = fun b => (inc l b).trans (h.emb b) := (h.via.mono l).emb_on

variable {β : Bool → Type} [∀ b, Finite (β b)]

/-- Realize any indexing. -/
@[implicit_reducible]
def along (s : Scope) (e : ∀ b, idx s b ↪ β b) : Site := by
  classical
  exact .mk β (fun b x => if h : x ∈ s b then some (e b ⟨x, h⟩) else none)

theorem along_via (s : Scope) (e : ∀ b, idx s b ↪ β b) : (along s e).Via s e := by
  intro b x
  simp [along, x.2]

/-- Site with axes the scope itself. -/
@[implicit_reducible]
def own (s : Scope) : Site := along s (fun _ => Function.Embedding.refl _)

theorem own_via (s : Scope) : (own s).Via s (fun _ => Function.Embedding.refl _) :=
  along_via _ _

end Site

end OAI.NumberTheory.BSD.C05.Term
