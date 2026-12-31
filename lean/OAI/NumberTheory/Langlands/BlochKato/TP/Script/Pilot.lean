module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
public import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Bases.Basic

/-!
# Piloting finite requests

The pilot filter organizes finite simultaneous needs on a linear map from
wire samples to desk actors. For every sample with a budget or elliptic
column condition, the corresponding actor condition eventually holds.
For every designated nonzero sample under budget, the actor is frequently
injective. Thus a user can derive finitely many eventual properties first,
then choose a map with *one* desired injectivity. This organization avoids
threading lists of equations through the execution steps.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]

abbrev Board.Sample (b : Board C α P V) := Trial → b.grid.Space

namespace Desk

abbrev LiftMap (D : Desk b) := b.Sample →ₗ[K0] D.R

private structure Need (b : Board C α P V) where
  p : α → P
  x : b.Sample
  ok : Board.Within p x

private structure GroupNeed (b : Board C α P V) where
  i : α
  l : Lens V
  valid : l.Valid
  a : l.Index → Need b
  ok : ∀ ε, b.line i l (fun t => (a t).x ε)

variable (D : Desk b)

def pilot : Filter D.LiftMap :=
  (⨅ n : Need b, principal {F | D.Shift n.p (F n.x)}) ⊓
  (⨅ g : GroupNeed b, principal {F | D.OnLine g.i g.l (fun t => F (g.a t).x)})

variable {p : α → P} {x : b.Sample}

theorem ev_shift (hw : Board.Within p x) :
    ∀ᶠ F in D.pilot, D.Shift p (F x) := by
  unfold pilot
  apply Eventually.filter_mono inf_le_left
  exact mem_iInf_of_mem (⟨p, x, hw⟩ : Need b) (mem_principal.mpr (Set.Subset.refl _))

theorem ev_line {i : α} {l : Lens V} (hl : l.Valid)
    {y : l.Index → b.Sample}
    (hw : ∀ t, Board.Within p (y t))
    (hy : ∀ ε, b.line i l (fun t => y t ε)) :
    ∀ᶠ F in D.pilot, D.OnLine i l (fun t => F (y t)) := by
  unfold pilot
  apply Eventually.filter_mono inf_le_right
  let g : GroupNeed b := ⟨i, l, hl, fun t => ⟨_, _, hw t⟩, hy⟩
  exact mem_iInf_of_mem g (mem_principal.mpr (Set.Subset.refl _))

theorem frequently_inj (hw : Board.Within p x) (hx : ∀ ε, x ε ≠ 0) :
    ∃ᶠ F in D.pilot, D.Inj (F x) := by
  rw [pilot, ((hasBasis_iInf_principal_finite _).inf
      (hasBasis_iInf_principal_finite _)).frequently_iff]
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  have : Finite s := hs
  have : Finite t := ht
  let J := Unit ⊕ s ⊕ (Σ u : t, u.val.l.Index)
  let n : J → Need b :=
    Sum.elim (fun _ => ⟨p, x, hw⟩) (Sum.elim Subtype.val (fun z => z.1.val.a z.2))
  obtain ⟨F, hf, hg, hi⟩ :=
    D.realize (fun j => (n j).p)
      (fun u : t => u.val.i) (fun u => u.val.l) (fun u k => .inr (.inr ⟨u, k⟩))
      (.inl ()) (fun u => u.val.valid) (fun j => (n j).x)
      (fun j => (n j).ok) (fun u => u.val.ok) hx
  exact ⟨F, ⟨Set.mem_iInter₂.mpr (fun _ h => hf (.inr (.inl ⟨_, h⟩))),
              Set.mem_iInter₂.mpr fun _ h => hg ⟨_, h⟩⟩, hi⟩

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
