module

public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)] {C : Stage}
variable {k : C.Scalars Kalg}

/-- Tight at point completions of equal capacity. -/
def Rep.Tight (d : GDiag M ι C) : Prop :=
  ∀ (f g : PCFace ι) {w t} (h : f.val.Cuts g.val w t) (W),
    f.val.cap W = g.val.b → Function.Bijective (d.res (f := f) (g := g) h.le W)

structure MassLaws (M : MarkAlg) (ι : Bool → Type) [∀ b, Finite (ι b)]
    {C : Stage} (k : C.Scalars Kalg) : Prop where
  tight {d : GDiag M ι C} {m} : d.Grid k m → d.Tight
  criterion {d : GDiag M ι C} : d.Reg k → d.Tight →
    ∀ m : ℝ, (∀ f W, (d.cell f W).vol ≤ m * f.val.cap W) → ∃ m', d.Grid k m'
  quotient {d e f : GDiag M ι C} {m n} {p : d ⟶ᵣ e} {q : e ⟶ᵣ f} :
    d.Grid k m → e.Grid k n → p.Short q → f.Grid k (n-m)
  kernel {d e f : GDiag M ι C} {m n} {p : d ⟶ᵣ e} {q : e ⟶ᵣ f} :
    p.LExact q → e.Grid k m → f.Grid k n → ∃ s, d.Grid k s

class GridMassAPI : Prop where
  laws {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
    {C : Stage} [C.Strict] {k : C.Scalars Kalg} : MassLaws M ι k

namespace Rep

variable [C.Strict] [GridMassAPI]
variable {d e f : GDiag M ι C} {m n : ℝ}

theorem Grid.tight (hd : d.Grid k m) : d.Tight :=
  GridMassAPI.laws.tight hd

theorem Reg.exists_mass (hd : d.Reg k) (ht : d.Tight)
    (m : ℝ) (ub : ∀ g W, (d.cell g W).vol ≤ m * g.val.cap W) :
    ∃ m', d.Grid k m' :=
  GridMassAPI.laws.criterion hd ht m ub

theorem Grid.of_short {p : d ⟶ᵣ e} {q : e ⟶ᵣ f}
    (hd : d.Grid k m) (he : e.Grid k n) (h : p.Short q) :
    f.Grid k (n-m) :=
  GridMassAPI.laws.quotient hd he h

theorem Grid.of_lexact {p : d ⟶ᵣ e} {q : e ⟶ᵣ f}
    (h : p.LExact q) (he : e.Grid k m) (hf : f.Grid k n) :
    ∃ s, d.Grid k s :=
  GridMassAPI.laws.kernel h he hf

end Rep
end OAI.NumberTheory.BSD.C05
