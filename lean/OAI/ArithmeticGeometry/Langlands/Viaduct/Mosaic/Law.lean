module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import OAI.NumberTheory.Langlands.Grid.Expr

/-!
Array law, recovery and decoration. Interfaces.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open OAI.NumberTheory.Langlands.Grid

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic

open NumberTheory.Langlands

open scoped symmDiff

abbrev Edge := ℕ × ℕ
abbrev Pattern := ℕ → ℕ → Bool
abbrev Word := Expr Edge

/-- Light-event (the bit is true). -/
def light (e : Edge) : Set Pattern := {z | z e.1 e.2 = true}

def blink (e : Edge) (b : Bool) : Set Pattern := {z | z e.1 e.2 = b}

def read (i j : ℕ → ℕ) (z : Pattern) : Pattern := fun a b => z (i a) (j b)

/-- Use any copies of the row and column sets. -/
structure Fabric (r : Word → ℝ) (density : ℝ) : Prop where
  single (e : Edge) : r (.var e) = density
  pair {e e' : Edge} : e ≠ e' → r (.inf (.var e) (.var e')) = density * density
  exchange (i j : ℕ → ℕ) : Function.Injective i → Function.Injective j →
    ∀ p : Word, r (p.paint (Prod.map i j)) = r p
  disjoint (i j u v : ℕ → ℕ) : Function.Injective i → Function.Injective j →
    Function.Injective u → Function.Injective v →
    Disjoint (Set.range i) (Set.range u) → Disjoint (Set.range j) (Set.range v) →
    ∀ p q : Word, r (.inf (p.paint (Prod.map i j)) (q.paint (Prod.map u v))) = r p * r q

structure ArrayLaw (r : Word → ℝ) (μ : Measure Pattern) : Prop where
  prob : IsProbabilityMeasure μ
  word (p : Word) : μ.real (p.eval light) = r p
  exchange (i j : ℕ → ℕ) : Function.Injective i → Function.Injective j →
    MeasurePreserving (read i j) μ μ
  dissociation (i j u v : ℕ → ℕ) : Function.Injective i → Function.Injective j →
    Function.Injective u → Function.Injective v →
    Disjoint (Set.range i) (Set.range u) → Disjoint (Set.range j) (Set.range v) →
    ∀ s t : Set Pattern, MeasurableSet s → MeasurableSet t →
      μ (read i j ⁻¹' s ∩ read u v ⁻¹' t) = μ s * μ t
  recover (e : Edge) (b : Bool) (ε : ℝ) : 0 < ε →
    ∃ p : Word, e ∉ p.inks ∧ μ.real (p.eval light ∆ blink e b) < ε

/-! ### Decoration criterion -/

abbrev Tile := Edge ⊕ ℕ
abbrev Term := Expr Tile

/-- Decorate the Edge grid by a panel per column.
The pin is an external cut in the same lattice. -/
structure Decoration where
  L : Type
  [lattice : CompleteLattice L]
  [ranked : Ranked L]
  [ok : CutOK L]
  edge : Edge → L
  panel : ℕ → L
  pin : L

attribute [instance] Decoration.lattice Decoration.ranked Decoration.ok

def patch (e : Edge) (b : Bool) (s : Tile) : Term :=
  if s = .inl e then if b then .top else .bot else .var s

namespace Decoration
variable (d : Decoration)

abbrev label : Tile → d.L := Sum.elim d.edge d.panel

structure Fits (r : Word → ℝ) (density η : ℝ) : Prop where
  top : rk (⊤ : d.L) = 1
  edge (p : Word) : rk (p.eval d.edge) = r p
  panel (j) : rk (d.panel j) ≤ density + η
  exchange (i : Equiv.Perm ℕ) (p : Term) :
    rk (p.eval (Sum.elim (d.edge ∘ Prod.map i id) d.panel)) = rk (p.eval d.label)
  expansion (e) (p q : Term) :
    let x := p.eval d.label
    let x₀ := (p.inlay (patch e false)).eval d.label
    let x₁ := (p.inlay (patch e true)).eval d.label
    let y := q.eval d.label
    rk (x ⊓ y) =
      rk (x₀ ⊓ y) - rk (x₀ ⊓ y ⊓ d.edge e) + rk (x₁ ⊓ y ⊓ d.edge e)
  positive : 0 < rk d.pin
  pin_edge (p : Word) : rk (d.pin ⊓ p.eval d.edge) = rk d.pin * r p
  pin_panel (p : Expr ℕ) :
    rk (d.pin ⊓ p.eval d.panel) ≤ rk d.pin * ((1 + η) * rk (p.eval d.panel))
  close (j) : rdist (d.pin ⊓ d.edge (0, j)) (d.pin ⊓ d.panel j) ≤ rk d.pin * η

end Decoration

def Decorated (r : Word → ℝ) (density : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ d : Decoration, d.Fits r density η

def Theorem : Prop :=
  ∀ {r : Word → ℝ} {density}, Fabric r density → Decorated r density → ∃ μ, ArrayLaw r μ

/-! ### Helpers -/

lemma continuous_read (i j : ℕ → ℕ) : Continuous (read i j) := by
  unfold read
  fun_prop

lemma blink_clopen (e : Edge) (b : Bool) : IsClopen (blink e b) := by
  let f := fun z : Pattern => z e.1 e.2
  exact (isClopen_discrete ({b} : Set Bool)).preimage (f := f) (by unfold f; fun_prop)

lemma light_clopen (e : Edge) : IsClopen (light e) := blink_clopen e true

lemma word_clopen (p : Word) : IsClopen (p.eval light) := p.isClopen light_clopen

@[simp] lemma blink_true (e : Edge) : blink e true = light e := rfl

@[simp] lemma blink_false (e : Edge) : blink e false = (light e)ᶜ := by
  ext
  simp [blink, light]

lemma preimage_word (i j : ℕ → ℕ) (p : Word) :
    read i j ⁻¹' p.eval light = (p.paint (Prod.map i j)).eval light := by
  rw [Expr.preimage, Expr.eval_paint]; rfl

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
