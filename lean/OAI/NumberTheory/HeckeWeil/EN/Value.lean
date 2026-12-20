module
public import OAI.NumberTheory.HeckeWeil.EN.Registers

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open Filter Topology

variable {s : Scale} {A B C D : Reg s}

namespace Value

/-- Composition of values. -/
def comp (g : Value B C) (f : Value A B) : Value A C :=
  fun i a => g i (f i a)

/-- Two outputs on a shared input. -/
def pair (f : Value A B) (g : Value A C) : Value A (B ×ₑ C) :=
  fun i a => (f i a, g i a)

/-- Parallel application. -/
def prod (f : Value A B) (g : Value C D) : Value (A ×ₑ C) (B ×ₑ D) :=
  fun i x => (f i x.1, g i x.2)

/-- Read out the first label. -/
def fst (A B : Reg s) : Value (A ×ₑ B) A := fun _ => Prod.fst

/-- Read out the second label. -/
def snd (A B : Reg s) : Value (A ×ₑ B) B := fun _ => Prod.snd

/-- Include as first factor. -/
def inl (A B : Reg s) : Value A (A ×ₑ B) := fun _ a => (a, 0)

/-- Include as second factor. -/
def inr (A B : Reg s) : Value B (A ×ₑ B) := fun _ b => (0, b)

/-- Row operation: sum of values on separate factors. -/
def row (f : Value A C) (g : Value B C) : Value (A ×ₑ B) C :=
  fun i x => f i x.1 + g i x.2

/-- Additivity error. -/
def err (f : Value A B) : Value (A ×ₑ A) B :=
  fun i x => f i (x.1 + x.2) - f i x.1 - f i x.2

end Value

/-- Composition of values. -/
scoped infixr:90 " ∘ₑ " => Value.comp

namespace Value

@[simp] lemma comp_apply (g : Value B C) (f : Value A B) (i) (a) :
    (g ∘ₑ f) i a = g i (f i a) := rfl

@[simp] lemma pair_apply (f : Value A B) (g : Value A C) (i) (a) :
    f.pair g i a = (f i a, g i a) := rfl

@[simp] lemma prod_apply (f : Value A B) (g : Value C D) (i) (x) :
    f.prod g i x = (f i x.1, g i x.2) := rfl

@[simp] lemma fst_apply (A B : Reg s) (i) (x) : fst A B i x = x.1 := rfl
@[simp] lemma snd_apply (A B : Reg s) (i) (x) : snd A B i x = x.2 := rfl
@[simp] lemma inl_apply (A B : Reg s) (i) (a) : inl A B i a = (a, 0) := rfl
@[simp] lemma inr_apply (A B : Reg s) (i) (b) : inr A B i b = (0, b) := rfl

@[simp] lemma row_apply (f : Value A C) (g : Value B C) (i) (x) :
    f.row g i x = f i x.1 + g i x.2 := rfl

@[simp] lemma err_apply (f : Value A B) (i) (x) :
    f.err i x = f i (x.1 + x.2) - f i x.1 - f i x.2 := rfl

@[simp] lemma id_comp (f : Value A B) : id _ ∘ₑ f = f := rfl
@[simp] lemma comp_id (f : Value A B) : f ∘ₑ id _ = f := rfl

lemma comp_assoc (g : Value C D) (f : Value B C) (h : Value A B) :
    (g ∘ₑ f) ∘ₑ h = g ∘ₑ f ∘ₑ h := rfl

end Value

/-- Subexponential range size. -/
def Tiny (f : Value A B) : Prop :=
  Tendsto (s.cost (fun i => Set.range (f i))) s.l (𝓝 0)

/-- Quasi-additive. -/
def Quasi (f : Value A B) : Prop := Tiny f.err

/-- Epi in the sense: quasi-additive with an approximate section. -/
structure Onto (f : Value A B) : Prop where
  quasi : Quasi f
  section_exists : ∃ σ : Value B A, Tiny (f ∘ₑ σ - Value.id _)

/-- Mono in the sense: quasi-additive with an approximate decoder.

The tiny reconstruction error may depend on the preimage. -/
structure MonoMap (f : Value A B) : Prop where
  quasi : Quasi f
  decoder_exists : ∃ g : Value B A, Tiny (g ∘ₑ f - Value.id _)

/-- Flat fibers. -/
def Balanced (f : Value A B) : Prop :=
  ∀ i, ∀ b : B i, Nat.card {a // f i a = b} * Nat.card (B i) = Nat.card (A i)

end OAI.NumberTheory.HeckeWeil.Ent
