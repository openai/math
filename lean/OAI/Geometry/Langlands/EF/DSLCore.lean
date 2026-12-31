module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Sigma

/-!
# Trivalent tensor API core

For the Euclidean-flat existence proof, we manipulate finite integer tensors,
bounding trivalent network volumes of certain auxiliary relations.

Here are the basic index types (bits/packets), and the definitions.
No arithmetic other than finite addition, product and difference of entries.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

/-- A finite cube as a tensor interface. -/
class Bits (α : Type) where
  pos : Type
  [finite_pos : Finite pos]
  bits : α ≃ (pos → Bool)

export Bits (bits pos)
attribute [instance] Bits.finite_pos

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ]

-- Scoped to avoid affecting instance search outside EF.
scoped instance (priority := 10) : Finite α := Finite.of_equiv _ bits.symm

def width (α : Type) [Bits α] : ℕ := Nat.card (pos α)

theorem Bits.card (α : Type) [Bits α] : Nat.card α = 2 ^ width α := by
  rw [Nat.card_congr (bits (α := α)), Nat.card_fun]
  simp [Nat.card_eq_fintype_card, width]

abbrev Bits.ofEquiv {A : Type} (e : A ≃ β) : Bits A where
  pos := pos β
  bits := e.trans bits

instance : Bits Unit where
  pos := Empty
  bits := ⟨fun _ => Empty.elim, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim ..⟩

instance : Bits Bool where
  pos := Unit
  bits := ⟨fun x _ => x, fun f => f (), fun _ => rfl, fun _ => rfl⟩

instance : Bits (α × β) where
  pos := pos α ⊕ pos β
  bits := (bits.prodCongr bits).trans (Equiv.sumArrowEquivProdArrow ..).symm

variable {ι : Type} [Finite ι] {A : ι → Type} [∀ i, Bits (A i)]

instance : Bits (∀ i, A i) where
  pos := Σ i, pos (A i)
  bits := (Equiv.piCongrRight fun _ => bits).trans {
    toFun f x := f x.1 x.2
    invFun f i x := f ⟨i, x⟩
    left_inv _ := rfl
    right_inv _ := rfl }

@[simp] theorem width_unit : width Unit = 0 := Nat.card_of_isEmpty (α := Empty)

@[simp] theorem width_bool : width Bool = 1 := Nat.card_unique (α := Unit)

@[simp] theorem width_prod : width (α × β) = width α + width β :=
  Nat.card_sum (α := pos α) (β := pos β)

theorem width_pi : width (∀ i, A i) = ∑ᶠ i, width (A i) := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact Nat.card_sigma (β := fun i => pos (A i))

@[simp] theorem width_fun : width (ι → α) = Nat.card ι * width α := by
  let := Fintype.ofFinite ι
  rw [width_pi, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp

/-- Reading a bit or a literal. -/
def Reads (f : α → Bool) : Prop :=
  (∃ i, f = fun x => bits x i) ∨ (∃ b, f = fun _ => b)

/-- A bitwise wiring, allowing literals. -/
def Rewire (f : α → β) : Prop :=
  ∀ i, Reads (fun x => bits (f x) i)

namespace Rewire

lemma id : Rewire (fun x : α => x) := fun i => Or.inl ⟨i, rfl⟩

lemma const (b : β) : Rewire (fun _ : α => b) := fun _ => Or.inr ⟨_, rfl⟩

lemma comp {g : β → γ} {f : α → β} (hg : Rewire g) (hf : Rewire f) :
    Rewire (fun x => g (f x)) := by
  intro i
  rcases hg i with ⟨j, e⟩ | ⟨b, e⟩
  · change Reads ((fun y => bits (g y) i) ∘ f)
    rw [e]
    exact hf j
  · exact Or.inr ⟨b, funext fun x => congrFun e (f x)⟩

lemma fst : Rewire (@Prod.fst α β) := fun i => Or.inl ⟨Sum.inl i, rfl⟩

lemma snd : Rewire (@Prod.snd α β) := fun i => Or.inl ⟨Sum.inr i, rfl⟩

lemma pair {f : α → β} {g : α → γ} (hf : Rewire f) (hg : Rewire g) :
    Rewire (fun x => (f x, g x)) :=
  fun | Sum.inl i => hf i | Sum.inr i => hg i

lemma eval (i : ι) : Rewire (fun x : ∀ i, A i => x i) :=
  fun j => Or.inl ⟨⟨i, j⟩, rfl⟩

lemma pi {f : α → ∀ i, A i} (hf : ∀ i, Rewire (fun x => f x i)) :
    Rewire f :=
  fun ⟨i, j⟩ => hf i j

lemma bitFunc : Rewire (fun x : α => bits x) :=
  fun ⟨i, _⟩ => Or.inl ⟨i, rfl⟩

lemma ofBits : Rewire (fun x : pos α → Bool => bits.symm x) :=
  fun i => Or.inl ⟨⟨i, ()⟩, funext fun _ => congrFun (bits.apply_symm_apply _) i⟩
end Rewire

open Classical in
/-- Integer truth indicator. -/
def iv (P : Prop) : ℤ := if P then 1 else 0

@[simp] theorem iv_true : iv True = 1 := by simp [iv]

@[simp] theorem iv_false : iv False = 0 := by simp [iv]

variable {σ : Type}

/-- Auxiliary tensors, possibly dependent on common parameters of type `σ`.
The core API generally uses **no** such tensors; they're provided for some batching lemmas. -/
structure Slots (σ : Type) : Type 1 where
  I : Type
  Arg : I → Type
  [bits : ∀ i, Bits (Arg i)]
  tensor (i : I) : σ → Arg i → ℤ

attribute [instance] Slots.bits

def Slots.none : Slots Unit where
  I := Empty
  Arg _ := Unit
  tensor := Empty.elim

abbrev Triple := Bool × Bool × Bool

/-- Trivalent factor with inputs read from `α`. -/
structure Factor (α : Type) [Bits α] where
  arg : α → Triple
  rewire : Rewire arg
  tab : Triple → ℤ
  small (i) : (tab i).natAbs ≤ 1

def Factor.eval (F : Factor α) (x : α) : ℤ := F.tab (F.arg x)

/-- Factor of slot type. -/
structure Portal (O : Slots σ) (α : Type) [Bits α] where
  i : O.I
  arg : α → O.Arg i
  rewire : Rewire arg

def Portal.eval {O : Slots σ} (F : Portal O α) (s : σ) (x : α) : ℤ :=
  O.tensor F.i s (F.arg x)

/-- Tensor realizable with volume at most `n`. Relative version.
Volume = hidden bits + vertex count. Each vertex is a trivalent tensor
(or an auxiliary tensor). -/
def TV' (O : Slots σ) (n : ℕ) (T : σ → α → ℤ) : Prop :=
  ∃ (H : Type) (_ : Bits H) (V : Type) (_ : Finite V) (F : V → Factor (α × H))
    (W : Type) (_ : Finite W) (P : W → Portal O (α × H)),
    width H + Nat.card V + Nat.card W ≤ n ∧
    ∀ s x, T s x = ∑ᶠ h, (∏ᶠ v, (F v).eval (x, h)) * ∏ᶠ w, (P w).eval s (x, h)

/-- Integral tensor with trivalent representation of volume at most `n`. -/
def TV (n : ℕ) (T : α → ℤ) : Prop :=
  TV' Slots.none n (fun _ => T)

/-- For substitutions by functions, volume only needs to pay once when an output
is used many times. We say `TC' O n f` if `f` can be realized by a volume-`n` network
**reading its outputs** from the input and a family of hidden bits, so that for
any `t`, contracting with `t` on outputs realizes `t ∘ f`. -/
def TC' (O : Slots σ) (n : ℕ) (f : σ → α → β) : Prop :=
  ∃ (H : Type) (_ : Bits H) (r : α × H → β) (T : σ → α × H → ℤ) (m : ℕ),
    width H + m ≤ n ∧ Rewire r ∧ TV' O m T ∧
    ∀ s x (t : β → ℤ), t (f s x) = ∑ᶠ h, T s (x, h) * t (r (x, h))

/-- Trivalent functional substitution of volume at most `n`. -/
def TC (n : ℕ) (f : α → β) : Prop :=
  TC' Slots.none n (fun _ => f)

/-- Direct definition of TV (no auxiliary slots). -/
theorem tv_iff {n : ℕ} {T : α → ℤ} :
    TV n T ↔
    ∃ (H : Type) (_ : Bits H) (V : Type) (_ : Finite V) (F : V → Factor (α × H)),
      width H + Nat.card V ≤ n ∧
      ∀ x, T x = ∑ᶠ h, ∏ᶠ v, (F v).eval (x, h) := by
  constructor
  · rintro ⟨H, iH, V, iV, F, W, iW, P, c, h⟩
    let := Fintype.ofFinite W
    have : IsEmpty W := ⟨fun w => Empty.elim (P w).i⟩
    refine ⟨H, iH, V, iV, F, by omega, fun x => ?_⟩
    simpa [finprod_eq_prod_of_fintype] using h () x
  · rintro ⟨H, iH, V, iV, F, c, h⟩
    refine ⟨H, iH, V, iV, F, Empty, inferInstance, Empty.elim, by simpa using c, fun s x => ?_⟩
    simpa [finprod_eq_prod_of_fintype] using h x

end OAI.Geometry.Langlands.EF
