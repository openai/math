module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel.Valid.PhysicalHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OrdinaryModel.Valid.OrdinaryHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Emits

/-!
# Split heating on quotient windows
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN

namespace PhysicalModel.Valid

variable {p : Nat.Primes} {G : Geo finiteKit} {M : PhysicalModel p G} {w : ℝ}
    (m : M.Valid w) (D E : ALab finiteKit)
    [PPower p D] [PPower p E] [Digit.API]
include m

theorem heat_window {U : DShell p (D × E)} {a b t : ℝ} (hab : a ≤ b)
    (h : (physical p (D × E)).Window a b U) (ht : b-a ≤ t) :
    heat (.snd D.lab E.lab) (M.read (D.prod E) U) t =
      M.read D (left U) ⊗ₑ warm (M.read E (right U)) t := by
  let : PPower p (D.prod E) := (inferInstance : PPower p (D × E))
  let V := (physical p (D × E)).clip a b U
  have hu : IsShell U := h.valid
  have hv : IsShell V := (physical p (D × E)).valid_clip _ _ hu
  have h0 : M.read (D.prod E) V = M.read (D.prod E) U :=
    ((m.laws (D.prod E)).eq_iff m.pos hv hu).mpr h.rank_clip
  have h1 : M.read D (left V) = M.read D (left U) := by
    refine ((m.laws D).eq_iff m.pos hv.left hu.left).mpr
      (le_antisymm (le_trans ?_ h.rank_clip.le)
        ((physical p D).rank_nonneg hv.left hu.left))
    exact add_le_add (gapOn_restrict hv hu inl_injective) (gapOn_restrict hu hv inl_injective)
  have h2 : M.read E (right V) = M.read E (right U) := by
    refine ((m.laws E).eq_iff m.pos hv.right hu.right).mpr
      (le_antisymm (le_trans ?_ h.rank_clip.le)
        ((physical p E).rank_nonneg hv.right hu.right))
    exact add_le_add (gapOn_project hv hu snd_surjective) (gapOn_project hu hv snd_surjective)
  rw [← h0, ← h1, ← h2]
  exact m.heat_snd D E hv (clip_betweenOn hab) ((sub_nonneg.mpr hab).trans ht) ht

end PhysicalModel.Valid

namespace OrdinaryModel.Valid

variable {o : OrdFrame} {p : Nat.Primes} {G : Geo o.kit} {M : OrdinaryModel o p G} {w : ℝ}
    (m : M.Valid w) (D E : o.replica)
    [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] [Digit.API]
include m

theorem heat_window {U : OShell p (fun i => D.seq i × E.seq i)} {a b t : ℝ} (hab : a ≤ b)
    (h : (o.digit p (D.prod E)).Window a b U) (ht : b-a ≤ t) :
    heat (.snd D.obj.lab E.obj.lab) (M.read (D.prod E) U) t =
      M.read D U.left ⊗ₑ warm (M.read E U.right) t := by
  let : ∀ i, PPower p ((D.prod E).seq i) :=
    fun i => (inferInstance : PPower p (D.seq i × E.seq i))
  let V : OShell p (fun i => D.seq i × E.seq i) := (o.digit p (D.prod E)).clip a b U
  have hu : o.digitScale.Valid U := h.valid
  have hv : o.digitScale.Valid V := (o.digit p (D.prod E)).valid_clip _ _ hu
  have h0 : M.read (D.prod E) V = M.read (D.prod E) U :=
    ((m.laws (D.prod E)).eq_iff m.pos hv hu).mpr h.rank_clip
  have h1 : M.read D V.left = M.read D U.left := by
    refine ((m.laws D).eq_iff m.pos hv.left hu.left).mpr
      (le_antisymm (le_trans ?_ h.rank_clip.le)
        ((o.digit p D).rank_nonneg hv.left hu.left))
    exact add_le_add (Scale.gap_restrict hv hu (.of_forall fun _ => inl_injective))
      (Scale.gap_restrict hu hv (.of_forall fun _ => inl_injective))
  have h2 : M.read E V.right = M.read E U.right := by
    refine ((m.laws E).eq_iff m.pos hv.right hu.right).mpr
      (le_antisymm (le_trans ?_ h.rank_clip.le)
        ((o.digit p E).rank_nonneg hv.right hu.right))
    exact add_le_add (Scale.gap_project hv hu (.of_forall fun _ => snd_surjective))
      (Scale.gap_project hu hv (.of_forall fun _ => snd_surjective))
  rw [← h0, ← h1, ← h2]
  exact m.heat_snd D E (Scale.between_clip hab hu) ((sub_nonneg.mpr hab).trans ht) ht

end OrdinaryModel.Valid
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
