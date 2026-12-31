module

import OAI.MathematicalPhysics.NewtonianGravity.Two.Ops
import OAI.MathematicalPhysics.NewtonianGravity.Two.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.Bound

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Problem

@[expose] public section
noncomputable section

open Metric Set Filter

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

variable {d : ℕ}

/-! ## Templates of through maps -/

/-- Data shared across resolutions for a slot. -/
structure Template (d : ℕ) where
  Index : Type
  src : Index → Set (PC d)
  tgt : Index → Set (PC d)
  axis : PC d

namespace Template

structure Valid (t : Template d) : Prop where
  finite : Finite t.Index
  src (i : t.Index) : IsPatch (t.src i)
  tgt (i : t.Index) : IsPatch (t.tgt i)
  src_disjoint : Pairwise (fun i j => Disjoint (t.src i) (t.src j))
  tgt_disjoint : Pairwise (fun i j => Disjoint (t.tgt i) (t.tgt j))
  axis : DyadPoint t.axis
  axis_ne : t.axis ≠ 0

/-- Suitability for simulation at resolution `16^n`, global word bound `B`. -/
structure Fits (t : Template d) (n B : ℕ) (S : Slot d) : Prop where
  assign : ∃ i : ↥S ↪ t.Index, ∀ v : S,
    v.val.K ⊆ t.src (i v) ∧ v.val.image ⊆ t.tgt (i v)
  slide : ∀ v ∈ S, ∀ z : PC d, ∀ x : ℝ, v.G (z + x • t.axis) = v.G z + x • t.axis
  length : ∀ v ∈ S, v.word.length ≤ B
  coeffs : ∀ v ∈ S, ∀ a ∈ v.word, |a.2| ≤ B ∧ DyadAt (B*n) a.2

end Template

structure Covers (k : ℕ) (R radius : ℝ) (S : Slot d) : Prop where
  src : ∀ v ∈ S, v.K ⊆ closedBall 0 radius
  tgt : ∀ v ∈ S, v.image ⊆ closedBall 0 radius
  bound : ∀ v ∈ S, ∀ x ∈ v.K, CBound (k+1) v.G x R

/-! ## Lanes -/

/-- A choice of lane offsets, independent of `N`. -/
structure Lanes (d : ℕ) where
  w : ℕ
  tag : Fin (w+1) → PC d

namespace Lanes

abbrev Bin (l : Lanes d) := Fin (l.w+1)

structure Valid (l : Lanes d) : Prop where
  injective : Function.Injective l.tag
  dyad (b : l.Bin) : DyadPoint (l.tag b)

/-- Placement of a lane, from data to chamber units. -/
def enter (l : Lanes d) (N : ℝ) (b : l.Bin) : PC d ≃ PC d :=
  (Equiv.addRight (N^8 • l.tag b)).trans (dil ((N^24)⁻¹))

theorem enter_apply (l : Lanes d) {N : ℝ} (hN : N ≠ 0) (b : l.Bin) (x : PC d) :
    l.enter N b x = (N^24)⁻¹ • (x + N^8 • l.tag b) :=
  dil_apply (inv_ne_zero (pow_ne_zero _ hN)) _

end Lanes

/-- Map given by a dyadic word. -/
def Exact (f : PC d ≃ PC d) : Prop :=
  ∃ w : Word d, w.Dyadic ∧ f = w.equiv

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

/-! ## Bounded words -/

private theorem step_bound (d k : ℕ) (B R : ℝ) :
    ∃ M, ∀ (g : Gen d) (t : ℝ), |t| ≤ B → ∀ x, ‖x‖ ≤ R → CBound k (g.step t) x M := by
  obtain ⟨M, hm⟩ := (eventually_all.mpr fun g : Gen d =>
    eventually_cBound_compact (k := k) (isCompact_closedBall 0 R)
      (fun _ _ => (g.contDiff_X.of_le le_top).contDiffAt)).exists
  refine ⟨max 1 R + B * M, fun g t ht x hx => ?_⟩
  have h := hm g x (mem_closedBall_zero_iff.mpr hx)
  exact (CBound.id.mono (max_le_max_left _ hx)).add
    ((h.const_smul t).mono (mul_le_mul_of_nonneg_right ht h.nonneg))

/-- Fixed-order bounds for words with bounded length and coefficients. -/
theorem Word.exists_cBound (d k L : ℕ) (B R : ℝ) :
    ∃ M, ∀ w : Word d, w.length ≤ L → (∀ a ∈ w, |a.2| ≤ B) →
      ∀ x, ‖x‖ ≤ R → CBound k w.act x M := by
  induction L generalizing R with
  | zero =>
    refine ⟨max 1 R, fun w hw _ x hx => ?_⟩
    have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    exact CBound.id.mono (max_le_max_left _ hx)
  | succ L ih =>
    obtain ⟨S, hs⟩ := step_bound d k B R
    obtain ⟨M, hm⟩ := ih S
    refine ⟨max (max 1 R) (k.factorial * M * (max 1 S)^k), ?_⟩
    intro w hw hb x hx
    cases w with
    | nil => exact (CBound.id.mono (max_le_max_left _ hx)).mono (le_max_left ..)
    | cons a w =>
      obtain ⟨ha, hw'⟩ := List.forall_mem_cons.mp hb
      have h := hs a.1 a.2 ha x hx
      exact ((hm w (Nat.le_of_succ_le_succ hw) hw' _ h.norm_le).comp h).mono
        (le_max_right ..)

namespace Renewal.Exec

variable {d : ℕ}

/-! ## Exact placements -/

namespace Exact

variable {f g : PC d ≃ PC d}

theorem word {w : Word d} (hw : w.Dyadic) : Exact w.equiv :=
  ⟨w, hw, rfl⟩

theorem refl : Exact (Equiv.refl (PC d)) := word Word.dyadic_nil

theorem trans (hf : Exact f) (hg : Exact g) : Exact (f.trans g) := by
  obtain ⟨v, hv, rfl⟩ := hf
  obtain ⟨w, hw, rfl⟩ := hg
  rw [← Word.equiv_append]
  exact word (hv.append hw)

theorem symm (hf : Exact f) : Exact f.symm := by
  obtain ⟨v, hv, rfl⟩ := hf
  rw [← Word.equiv_rev]
  exact word hv.rev

theorem addRight {v : PC d} (hv : DyadPoint v) : Exact (Equiv.addRight v) :=
  ⟨_, Word.dyadic_translate hv, Equiv.ext (fun z => (Word.act_translate v z).symm)⟩

theorem isChart (hf : Exact f) : IsChart (std d) (std d) f 1 := by
  obtain ⟨v, -, rfl⟩ := hf
  exact v.isChart

end Exact

end Renewal.Exec
end OAI.MathematicalPhysics.NewtonianGravity.Two
