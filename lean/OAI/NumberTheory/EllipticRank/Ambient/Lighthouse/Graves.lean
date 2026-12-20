module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Shallows
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Whisper
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Klaxon
public import OAI.NumberTheory.RankCircuits.Frost.Ceiling
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField Classical

namespace Scenery
variable (z : Scenery) {p : Nat.Primes} {A : z.Port p}

/-- If lit, the cell remains lit on the core. -/
def Safe (s : Stamp) (c : A.Chip) :=
  c.Lit s → ∃ h, c.Lit (z.core s h)

variable (A)

private abbrev lamp (s : Stamp) (c : A.Chip) : ℝ :=
  if c.Lit s then 1 else 0

private lemma envelope (s : Stamp) :
    s.ell ≤ A.measure.eval (lamp z A s) + 2*A.g.err ∧
      A.measure.eval (lamp z A s) ≤ s.ell + A.g.err := by
  have h := A.fog_bounds (Atlas.Chip.slim p s)
  simp only [Atlas.Chip.fog_lit] at h
  refine ⟨h.1,h.2.trans ?_⟩
  gcongr
  exact mul_le_of_le_one_right A.g.err_pos.le (Frost.ell_le s)

lemma safe_charge (s : Stamp) :
    A.measure.eval (fun c => if ¬ z.Safe s c then 1 else 0) ≤
      2*z.trim + 3*A.g.err := by
  have h := (z.envelope A s).2
  by_cases r : z.Rings s
  · have l : A.measure.eval (fun c => if ¬ z.Safe s c then 1 else 0) ≤
        A.measure.eval (lamp z A s) - A.measure.eval (lamp z A (z.core s r)) := by
      rw [← A.measure.eval_sub]
      refine A.measure.mono_on (fun c _ => ?_)
      have b : c.Lit (z.core s r) → c.Lit s :=
        fun lit => A.g.active_mono (z.core_le r).1 lit
      have a : c.Lit (z.core s r) → z.Safe s c := fun lit _ => ⟨r,lit⟩
      have d : ¬ c.Lit s → z.Safe s c := fun no lit => False.elim (no lit)
      dsimp [lamp]
      split_ifs <;> grind
    have k := (z.envelope A (z.core s r)).1
    rw [core_ell] at k; linarith
  · apply le_trans _ (le_trans h _)
    · refine A.measure.mono_on (fun c _ => ?_)
      have d : ¬ c.Lit s → z.Safe s c := fun no lit => False.elim (no lit)
      dsimp [lamp]
      split_ifs <;> grind
    · unfold Rings at r
      linarith [A.g.err_pos]

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
