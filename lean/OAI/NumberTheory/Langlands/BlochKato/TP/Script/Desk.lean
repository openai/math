module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.BoardRealize
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridJoint
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Desk for carrying out the Script

A bounded commutative algebra of actors in which all our constructions can run,
closed under "division by a jointly injective column" when the quotient is bounded.
We make one by a double centralizer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]

/-- Algebra of actors on a Board. -/
structure Desk (b : Board C α P V) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra K0 R]
  act : R →ₐ[K0] b.grid.Actor
  injective : Function.Injective act
  bounded (r) : ∃ p, (act r).Shifts p
  witness : b.Witness (Set.range act)
  saturated {J : Type} (c : J → R) (hc : Grid.Joint (act ∘ c))
    (a : b.grid.Actor) (p) (ha : a.Shifts p) :
    (∀ j, act (c j) * a ∈ Set.range act) → a ∈ Set.range act

attribute [instance] Desk.ring Desk.alg

theorem Board.Witnessed.desk [IsOrderedAddMonoid P] (hw : b.Witnessed) :
    Nonempty (Desk b) := by
  obtain ⟨S, hw⟩ := hw
  let B : Subalgebra K0 b.grid.Actor :=
    { b.grid.bounded with algebraMap_mem' := fun z => ⟨0, Grid.algebraMap_shifts z⟩ }
  let A := B ⊓ Subalgebra.centralizer K0 S.centralizer
  have bicomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x :=
    fun x hx y hy => Set.centralizer_centralizer_comm_of_comm
      (S := S) (fun {a} ha {b} hb _ => hw.comm a ha b hb) x hx.2 y hy.2
  let : CommRing A :=
    { (inferInstance : Ring A) with
      mul_comm := fun x y => Subtype.ext (bicomm x x.property y y.property) }
  refine ⟨{ R := A
            act := A.val
            injective := Subtype.val_injective
            bounded := fun x => x.property.1
            witness := ⟨?_, ?_⟩
            saturated := ?_ }⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact bicomm x x.property y y.property
  · intro J K L _ _ _ p a i l s j₀ hl hx
    obtain ⟨f, hf, hs, hr⟩ := hw.solve p a i l s j₀ hl hx
    exact ⟨f, fun j =>
      ⟨⟨f j, ⟨_, hs j⟩, Set.subset_centralizer_centralizer (hf j)⟩, rfl⟩, hs, hr⟩
  · intro J c hc a p ha hca
    refine ⟨⟨a, ⟨_, ha⟩, ?_⟩, rfl⟩
    intro z hz
    apply hc.cancel
    intro j
    change (c j : b.grid.Actor) * _ = (c j : b.grid.Actor) * _
    rw [← mul_assoc, ← (c j).property.2 z hz, mul_assoc,
      ← mul_assoc (c j : b.grid.Actor) a]
    obtain ⟨y, hy⟩ := hca j
    change (y : b.grid.Actor) = (c j : b.grid.Actor) * a at hy
    rw [← hy]
    exact y.property.2 z hz

namespace Desk
variable (D : Desk b)

/-- Shift bound. -/
def Shift (s : α → P) (r : D.R) : Prop := (D.act r).Shifts s

/-- Column of actors lying on a line on every output. -/
def OnLine (i : α) (l : Lens V) (r : l.Index → D.R) : Prop :=
  ∀ x, b.line i l (fun j => D.act (r j) x)

/-- Acts injectively. -/
def Inj (r : D.R) : Prop := Function.Injective (D.act r)

/-- Sample realizations, valued in the desk. -/
theorem realize {J L : Type} [Finite J] [Finite L]
    (p : J → α → P) (i : L → α) (l : L → Lens V)
    (s : (u : L) → (l u).Index → J) (j₀ : J) (hl : ∀ u, (l u).Valid)
    (x : J → Trial → b.grid.Space) (hx : ∀ j, Board.Within (p j) (x j))
    (hline : ∀ u ε, b.line (i u) (l u) (fun t => x (s u t) ε))
    (hne : ∀ ε, x j₀ ε ≠ 0) :
    ∃ F : (Trial → b.grid.Space) →ₗ[K0] D.R,
      (∀ j, D.Shift (p j) (F (x j))) ∧
      (∀ u, D.OnLine (i u) (l u) (fun t => F (x (s u t)))) ∧
      D.Inj (F (x j₀)) := by
  obtain ⟨f, hf, hs, hl, hi⟩ := D.witness.realize p i l s j₀ hl x hx hline hne
  obtain ⟨g, hg⟩ := D.act.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.injective)
  have e j : D.act ((g.comp f) (x j)) = f (x j) := by
    obtain ⟨u, hu⟩ := hf j
    have : g (D.act u) = u := LinearMap.congr_fun hg u
    rw [LinearMap.comp_apply, ← hu, this]
  exact ⟨g.comp f, by simp only [Shift, OnLine, Inj, e]; exact ⟨hs, hl, hi⟩⟩

variable {D} {r r' : D.R} {s t : α → P}

namespace Shift

theorem zero : D.Shift s 0 := by
  rw [Shift, map_zero]
  exact Grid.Actor.Shifts.zero

theorem one : D.Shift 0 1 := by
  rw [Shift, map_one]
  exact Grid.Actor.Shifts.one

theorem add (h : D.Shift s r) (h' : D.Shift s r') : D.Shift s (r + r') := by
  rw [Shift, map_add]
  exact .add h h'

theorem neg (h : D.Shift s r) : D.Shift s (-r) := by
  rw [Shift, map_neg]
  exact .neg h

theorem sum {J : Type*} {u : Finset J} {x : J → D.R} (h : ∀ j ∈ u, D.Shift s (x j)) :
    D.Shift s (∑ j ∈ u, x j) := by
  rw [Shift, map_sum]
  exact .sum h

theorem mul (h : D.Shift s r) (h' : D.Shift t r') : D.Shift (s + t) (r * r') := by
  rw [Shift, map_mul]
  exact .mul h h'

theorem scalar (c : K0) : D.Shift 0 (algebraMap K0 _ c) := by
  rw [Shift, AlgHom.commutes]
  exact Grid.algebraMap_shifts _

theorem smul (h : D.Shift s r) (c : K0) : D.Shift s (c • r) := by
  rw [Algebra.smul_def, ← zero_add s]
  exact mul (scalar c) h

theorem mono [IsOrderedAddMonoid P] (h : D.Shift s r) (hle : s ≤ t) : D.Shift t r :=
  Grid.Actor.Shifts.mono h hle

end Shift

section
variable [Measured C] [AddCommGroup V] [Module Torsion.P V]
  {h : V → ℝ} (hb : b.Valid h)
include hb

theorem exists_unit (hs : D.Shift s r) (hi : D.Inj r)
    (hw : ∀ i, width (s i) = 0) :
    ∃ u : D.Rˣ, ↑u = r ∧ D.Shift (-s) ↑(u⁻¹) := by
  obtain ⟨f, hf, _, hshift⟩ := Grid.Actor.Shifts.exists_inverse hs hi fun p =>
    by rw [hb.rect.length, hb.rect.length, vol_add_zero hw]
  have : f ∈ Set.range D.act := D.saturated (fun _ : Unit => r)
    (.of_one () hi) f _ hshift (fun _ => ⟨1, by rw [hf, map_one]⟩)
  obtain ⟨v, rfl⟩ := this
  have hr : r * v = 1 := D.injective (by rw [map_mul, hf, map_one])
  exact ⟨⟨r, v, hr, (mul_comm v r).trans hr⟩, rfl, hshift⟩

theorem motion [Finite α] (s) (hw : ∀ i, width (s i) = 0) :
    ∃ u : D.Rˣ, D.Shift s u ∧ D.Shift (-s) ↑(u⁻¹) := by
  obtain ⟨_, ⟨r, rfl⟩, hr, c, _, hc, _⟩ := D.witness.translation hb s hw
  have hi : D.Inj r := by
    intro x y h
    simpa only [← Grid.Actor.mul_apply, hc, Grid.Actor.one_apply] using congrArg c h
  obtain ⟨u, rfl, hu⟩ := exists_unit hb hr hi hw
  exact ⟨u, hr, hu⟩

end
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
