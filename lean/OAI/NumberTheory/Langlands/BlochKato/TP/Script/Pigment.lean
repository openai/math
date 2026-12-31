module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.NumberTheory.Langlands.Shape.ShapeColumn
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Raw laws of elliptic columns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open ArithmeticGeometry.Langlands.Script ED Filter
open scoped Scalar

variable {V : Type}

/-- Elliptic columns in one space. -/
abbrev Pigment (V : Type) {C : Ac.{0}} [Abel C] (Y : C) :=
  (l : Lens V) → Sb (copies l.Index Y)

section
variable {C : Ac.{0}} [Abel C] {Y : C}

/-- Lift a family of elliptic columns, picking slot `i`. -/
abbrev pigment [Tensor C] {α : Type}
    (s : Shape) (e : s.pos ≃ α) {Y : α → C} (γ : ∀ i, Pigment V (Y i)) (i : α) :
    Pigment V (s.eval (fun k => Y (e k))) :=
  fun l => s.column (fun k => Y (e k)) (e.symm i) (γ (e (e.symm i)) l)

/-- Span of distinguished-row projections. -/
def Lens.shadow (l : Lens V) (p : Sb (copies l.Index Y)) : Sb Y :=
  (bipro.proj _ (.inl false)).push p ⊔ (bipro.proj _ (.inl true)).push p

namespace Pigment

variable (γ : Pigment V Y)

def col (l : Lens V) (x : l.Index → El Y) : Prop :=
  bipro.tuple x ∈ γ l

def clip (l : Lens V) (w : Sb Y) : Sb (copies l.Index Y) :=
  γ l ⊓ Sb.prodPi (fun _ => w)

def cost [Measured C] (l : Lens V) (w : Sb Y) : ℝ :=
  (len C).sb (γ.clip l w)

def Trace (l : Lens V) (w : Sb Y) : Prop :=
  l.shadow (γ.clip l w) = w

def Detect (l : Lens V) : Prop :=
  ∀ x, γ.col l x → (∀ b, x (.inl b) = 0) → x = 0

end Pigment
end

variable {I P : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Scalar (C i)]
  [∀ i, Measured (C i)]
variable [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]

/-- Unary pigment laws on the raw grid. -/
structure Raw.PigmentLaw (μ : Filter I) (d : P → ℝ) (h : V → ℝ)
    (a : ∀ i, Raw (C i) P) (γ : ∀ i, Pigment V (a i).Y) : Prop where
  rank (p : P) (l : Lens V) : l.Valid →
    Tendsto (fun i => (γ i).cost l ((a i).w p)) μ (nhds (max (d p - l.cost h) 0))
  trace (p : P) (l : Lens V) : l.Valid → 2 * l.cost h < d p →
    ∀ᶠ i in μ, (γ i).Trace l ((a i).w p)
  detect (l : Lens V) : l.Valid →
    ∀ᶠ i in μ, (γ i).Detect l
  vanish {ι : Type} [Fintype ι] [DecidableEq ι] (ls : ι → Lens V) :
    (∀ j, (ls j).Valid) → ∀ᶠ i in μ, VanishLaw (γ i).col ls
  hit {ι : Type} [Fintype ι] [DecidableEq ι] (ls : ι → Lens V) (l : Lens V) :
    (∀ j, (ls j).Valid) → l.Valid → ∀ᶠ i in μ, HitLaw (γ i).col ls l

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
