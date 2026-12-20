module

public import OAI.NumberTheory.BSD.Cat.NCyl
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.C08.KernelDefs

/-! # Ambient of a section

For finite vertex set ι with widths w, the ambient is a tensor product of
the tapes. We allow any bracketing/permutation/etc.; we track only the
unary (vertex) cylinders.

To avoid premature coherence dependencies, define this by syntax:
standard tensor product / singleton / binary product / pullback along
an equivalence. We prove later that any two such are isometric preserving
unary cylinders. The present file only defines the data and constructors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09
open ShaFiniteness Stage

variable {A : AC} [A.Tensor] {G : PhaseGroup}

namespace Arena

/-- Certificate that the ambient is constructed as prescribed.
No preferred bracketing. -/
inductive Valid (T : Kernel A G) :
    {ι : Type} → [Finite ι] → (w : ι → ℝ) → (X : A.Bundle) →
      ((i : ι) → (T.tape (w i)).Cut → X.Cut) → Prop
  | std {ι : Type} [Finite ι] (w : ι → ℝ) :
      Valid T w (AC.Bundle.tensor (fun i => T.tape (w i)))
        (Obj.cyl (fun i => (T.tape (w i)).fiber))
  | single (x : ℝ) : Valid T (fun _ : Unit => x) (T.tape x) (fun _ U => U)
  | pair {ι κ : Type} [Finite ι] [Finite κ]
      {w₁ : ι → ℝ} {w₂ : κ → ℝ} {X₁ X₂ : A.Bundle}
      {c₁ : (i : ι) → (T.tape (w₁ i)).Cut → X₁.Cut}
      {c₂ : (i : κ) → (T.tape (w₂ i)).Cut → X₂.Cut}
      (h₁ : Valid T w₁ X₁ c₁) (h₂ : Valid T w₂ X₂ c₂) :
      Valid T (Sum.elim w₁ w₂) (X₁ ⊗ᵦ X₂)
        (Sum.rec (fun i U => c₁ i U ⊗ₛ ⊤) (fun j U => ⊤ ⊗ₛ c₂ j U))
  | pull {ι κ : Type} [Finite ι] [Finite κ]
      {w : ι → ℝ} {X : A.Bundle}
      {c : (i : ι) → (T.tape (w i)).Cut → X.Cut}
      (h : Valid T w X c) (e : κ ≃ ι) :
      Valid T (w ∘ e) X (fun i => c (e i))

end Arena

/-- Tensor ambient of restrictions, retaining the unary cylinders. -/
structure Arena (T : Kernel A G) (ι : Type) [Finite ι] where
  w : ι → ℝ
  X : A.Bundle
  cyl (i) : (T.tape (w i)).Cut → X.Cut
  valid : Arena.Valid T w X cyl

namespace Arena

variable {T : Kernel A G} {ι κ : Type} [Finite ι] [Finite κ]

@[implicit_reducible] def std (T : Kernel A G) (w : ι → ℝ) : Arena T ι where
  w := w
  X := AC.Bundle.tensor (fun i => T.tape (w i))
  cyl := Obj.cyl (fun i => (T.tape (w i)).fiber)
  valid := .std w

@[implicit_reducible] def single (T : Kernel A G) (x : ℝ) : Arena T Unit where
  w _ := x
  X := T.tape x
  cyl _ U := U
  valid := .single x

@[instance_reducible] def pair (a : Arena T ι) (b : Arena T κ) : Arena T (ι ⊕ κ) where
  w := Sum.elim a.w b.w
  X := a.X ⊗ᵦ b.X
  cyl := Sum.rec (fun i U => a.cyl i U ⊗ₛ ⊤) (fun j U => ⊤ ⊗ₛ b.cyl j U)
  valid := .pair a.valid b.valid

@[implicit_reducible] def pull (a : Arena T ι) (e : κ ≃ ι) : Arena T κ where
  w := a.w ∘ e
  X := a.X
  cyl i := a.cyl (e i)
  valid := .pull a.valid e

abbrev snoc (a : Arena T ι) (x : ℝ) : Arena T (ι ⊕ Unit) := a.pair (single T x)

@[simp] theorem std_w (T : Kernel A G) (w : ι → ℝ) : (std T w).w = w := rfl
@[simp] theorem single_w (T : Kernel A G) (x : ℝ) : (single T x).w = fun _ => x := rfl
@[simp] theorem pair_w (a : Arena T ι) (b : Arena T κ) : (a.pair b).w = Sum.elim a.w b.w := rfl
@[simp] theorem pull_w (a : Arena T ι) (e : κ ≃ ι) : (a.pull e).w = a.w ∘ e := rfl
@[simp] theorem snoc_w (a : Arena T ι) (x : ℝ) :
    (a.snoc x).w = Sum.elim a.w (fun _ => x) := rfl

theorem std_cyl (T : Kernel A G) (w : ι → ℝ) (i : ι) :
    (std T w).cyl i = Obj.cyl (fun i => (T.tape (w i)).fiber) i := rfl

theorem single_cyl (T : Kernel A G) (x : ℝ) (i : Unit) (U : (T.tape x).Cut) :
    (single T x).cyl i U = U := rfl

theorem pair_cyl_l (a : Arena T ι) (b : Arena T κ) (i : ι) (U : (T.tape (a.w i)).Cut) :
    (a.pair b).cyl (.inl i) U = a.cyl i U ⊗ₛ (⊤ : b.X.Cut) := rfl

theorem pair_cyl_r (a : Arena T ι) (b : Arena T κ) (i : κ) (U : (T.tape (b.w i)).Cut) :
    (a.pair b).cyl (.inr i) U = (⊤ : a.X.Cut) ⊗ₛ b.cyl i U := rfl

theorem pull_cyl (a : Arena T ι) (e : κ ≃ ι) (i : κ) :
    (a.pull e).cyl i = a.cyl (e i) := rfl

end Arena
end OAI.NumberTheory.BSD.C09
