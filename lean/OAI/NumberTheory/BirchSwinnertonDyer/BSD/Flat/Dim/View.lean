module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Nat.Bitwise

/-!
# Views

Throughout the dimension proof, when working with circuits, we use data types
with specified observables (bits). The bits separate points; we can consider
them a coding. Not all bit-patterns need be valid. No assumption on the number
of observables (e.g., naturals coded by sequences of all their binary digits).

For a map x : Ω → α from a set of possible worlds, the observables give
*signals* (Ω → Bool). If Ω is finite then there are only finitely many
distinct signals. We can then have all observables on a finite circuit even
if there are infinitely many observables.

A *wire map* `Wired f` is one that can be implemented simply by wiring:
each observable pulls back to an observable or constant.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

/-- Observables. -/
class View (α : Type) where
  Obs : (α → Bool) → Prop
  separate ⦃x y : α⦄ : (∀ s, Obs s → s x = s y) → x = y

export View (Obs)

namespace View

variable {α β : Type}

/-- Code by a separating family. -/
@[instance_reducible] def ofFamily {ι : Type} (read : ι → α → Bool)
    (sep : ∀ x y, (∀ i, read i x = read i y) → x = y) : View α where
  Obs s := ∃ i, s = read i
  separate _ _ h := sep _ _ fun i ↦ h _ ⟨i,rfl⟩

instance : View Unit where
  Obs _ := False
  separate := by intros; rfl

instance : View Bool where
  Obs s := s = id
  separate _ _ h := h id rfl

instance : View ℕ :=
  ofFamily (fun i n ↦ n.testBit i) fun _ _ h ↦ Nat.eq_of_testBit_eq h

/-- Pullback of view along injection. -/
@[instance_reducible] def comap [View β] (f : α → β) (hf : Function.Injective f) : View α where
  Obs s := ∃ t, Obs t ∧ s = fun x ↦ t (f x)
  separate _ _ h := hf <| separate fun t ht ↦ h _ ⟨t,ht,rfl⟩

instance (n : ℕ) : View (Fin n) := comap Fin.val fun _ _ h ↦ Fin.ext h

instance (n : ℕ) : View (BitVec n) := comap BitVec.toNat fun _ _ h ↦ BitVec.eq_of_toNat_eq h

instance [View α] (p : α → Prop) : View {a : α // p a} :=
  comap Subtype.val fun _ _ h ↦ Subtype.ext h

instance [View α] [View β] : View (α × β) where
  Obs s := (∃ t, Obs t ∧ s = fun x ↦ t x.1) ∨ (∃ t, Obs t ∧ s = fun x ↦ t x.2)
  separate _ _ h :=
    Prod.ext (separate fun t ht ↦ h _ (.inl ⟨t,ht,rfl⟩))
      (separate fun t ht ↦ h _ (.inr ⟨t,ht,rfl⟩))

/-- Integers as positive and negative parts. -/
instance : View ℤ :=
  comap (fun x ↦ (x.toNat, (-x).toNat)) fun _ _ h ↦ by
    obtain ⟨h,k⟩ := Prod.mk.inj h; omega

instance {ι : Type} {γ : ι → Type} [∀ i, View (γ i)] : View (∀ i, γ i) where
  Obs s := ∃ i t, Obs t ∧ s = fun x ↦ t (x i)
  separate _ _ h := funext fun i ↦ separate fun t ht ↦ h _ ⟨i,t,ht,rfl⟩

end View

variable {α β γ : Type} [View α] [View β] [View γ]

/-- Wiring. -/
def Wired (f : α → β) : Prop :=
  ∀ s, Obs s → Obs (fun x ↦ s (f x)) ∨ ∃ b, ∀ x, s (f x) = b

namespace Wired

theorem id : Wired (fun x : α ↦ x) := fun _ hs ↦ .inl hs
theorem const (y : β) : Wired (fun _ : α ↦ y) := fun s _ ↦ .inr ⟨s y, fun _ ↦ rfl⟩

theorem comp {g : β → γ} {f : α → β} (hg : Wired g) (hf : Wired f) :
    Wired (fun x ↦ g (f x)) := by
  intro s hs
  rcases hg s hs with h|⟨b,h⟩
  · exact hf _ h
  · exact .inr ⟨b, fun _ ↦ h _⟩

theorem pair {f : α → β} {g : α → γ} (hf : Wired f) (hg : Wired g) :
    Wired (fun x ↦ (f x, g x)) := by
  rintro _ (⟨t,h,rfl⟩ | ⟨t,h,rfl⟩)
  · exact hf t h
  · exact hg t h

theorem fst {f : α → β × γ} (hf : Wired f) : Wired (fun x ↦ (f x).1) :=
  fun s h ↦ hf _ (.inl ⟨s,h,rfl⟩)

theorem snd {f : α → β × γ} (hf : Wired f) : Wired (fun x ↦ (f x).2) :=
  fun s h ↦ hf _ (.inr ⟨s,h,rfl⟩)

variable {ι : Type} {δ : ι → Type} [∀ i, View (δ i)] {f : α → ∀ i, δ i}

theorem pi (hf : ∀ i, Wired (fun x ↦ f x i)) : Wired f := by
  rintro _ ⟨i,t,h,rfl⟩; exact hf i t h

theorem app (hf : Wired f) (i : ι) : Wired (fun x ↦ f x i) :=
  fun s h ↦ hf _ ⟨i,s,h,rfl⟩

section
variable {α' : Type} (e : α' → β) (he : Function.Injective e)

theorem comap : letI := View.comap e he; Wired e := by
  let := View.comap e he
  exact fun s h ↦ .inl ⟨s,h,rfl⟩

theorem of_comap {g : α → α'} (hg : Wired (fun x ↦ e (g x))) :
    letI := View.comap e he; Wired g := by
  let := View.comap e he
  change Wired g
  rintro _ ⟨t,h,rfl⟩
  exact hg t h

end

theorem bit (i : ℕ) : Wired (fun n : ℕ ↦ n.testBit i) := by
  rintro _ rfl; exact .inl ⟨i,rfl⟩

end Wired

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
