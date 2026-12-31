module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
import OAI.NumberTheory.Langlands.BlochKato.TP.Script.RelationRows

/-!
# Realizing samples by witnesses

Prescribe finitely many budget and column conditions without prescribing the
homogeneous equations explicitly: we retain *all* linear relations.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

/-- Index for trials with positive padding. -/
abbrev Trial : Type := Set.Ioi (0 : ℝ)

namespace Board

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {S : Set b.grid.Actor}

/-- Samples in wires with arbitrarily little padding. -/
@[expose] def Within (p : α → P) (x : Trial → b.grid.Space) : Prop :=
  ∀ ε : Trial, x ε ∈ b.grid.wire (p + fun _ => strip ε)

theorem Witness.realize (hw : b.Witness S)
    {J L : Type} [Finite J] [Finite L]
    (p : J → α → P) (i : L → α) (l : L → Lens V)
    (s : (u : L) → (l u).Index → J) (j₀ : J) (hl : ∀ u, (l u).Valid)
    (x : J → Trial → b.grid.Space) (hx : ∀ j, Within (p j) (x j))
    (hline : ∀ u ε, b.line (i u) (l u) (fun t => x (s u t) ε))
    (hne : ∀ ε, x j₀ ε ≠ 0) :
    ∃ F : (Trial → b.grid.Space) →ₗ[K0] b.grid.Actor,
      (∀ j, F (x j) ∈ S) ∧
      (∀ j, (F (x j)).Shifts (p j)) ∧
      (∀ u y, b.line (i u) (l u) (fun t => F (x (s u t)) y)) ∧
      Function.Injective (F (x j₀)) := by
  have := Fintype.ofFinite J
  obtain ⟨a, ha, hlift⟩ := relation_rows K0 x b.grid.Actor
  obtain ⟨y, hy, hw, he, hl, hi⟩ := hw.solve p a i l s j₀ hl (fun ε hε =>
    ⟨fun j => x j ⟨ε, hε⟩, fun j => hx j ⟨ε, hε⟩, fun k => by
      simpa using congrFun (ha k) ⟨ε, hε⟩,
     fun u => hline u _, hne _⟩)
  obtain ⟨F, hF⟩ := hlift y he
  refine ⟨F, ?_⟩
  simp only [hF]
  exact ⟨hy, hw, hl, hi⟩

variable [Measured C] [AddCommGroup V] [Module Torsion.P V] [Finite α] {h : V → ℝ}

/-- Translation actors with inverse. -/
theorem Witness.translation (hw : b.Witness S) (hb : b.Valid h)
    (p) (hp : ∀ i, width (p i) = 0) :
    ∃ a ∈ S, a.Shifts p ∧ ∃ c, a * c = 1 ∧ c * a = 1 ∧ c.Shifts (-p) := by
  obtain ⟨a, ha, hs, _, _, hi⟩ := hw.solve (fun _ : Unit => p)
    (fun k : Empty => k.elim) (fun k : Empty => k.elim) (fun k => k.elim)
    (fun k => k.elim) () (fun k => k.elim) fun ε hε => by
      have hp' (i) : 0 < width ((p + fun _ => strip ε : α → P) i) := by
        simpa [hp] using hε
      obtain ⟨x, hx, hn⟩ := hb.rect.exists_ne hp'
      exact ⟨fun _ => x, fun _ => hx, fun k => k.elim, fun k => k.elim, hn⟩
  exact ⟨a (), ha (), hs (), (hs ()).exists_inverse hi
    (fun q => by rw [hb.rect.length, hb.rect.length, vol_add_zero hp])⟩

end Board
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
