module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
public import OAI.NumberTheory.BSD.RADCOM.Tactic.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Pressure.Strong
import OAI.NumberTheory.BSD.RADCOM.Pressure.Objective
import OAI.NumberTheory.BSD.RADCOM.Pressure.Pens

/-!
# Semistability through strong morphisms

Coherent morphisms reflect semistability; strong morphisms also preserve it.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh} [W.Strict] [V.Strict] {A : W.C.Ob} {s : ℝ}


namespace Map

variable (F : W.Map V)

lemma semi_of (h : V.Semi (F.c.ob A) s) : W.Semi A s where
  bundle := F.bundle_iff.mp h.bundle
  eq := by rw [← F.d, h.eq, F.r]
  le hx := by rw [← F.deg hx, ← F.len_cut hx.le]; exact h.le (F.reg hx)

lemma neutral_of (h : V.Neutral (F.c.ob A)) : W.Neutral A := F.semi_of h

end Map

namespace Strong

variable (F : W.Strong V)

lemma H (h : W.Bundle A) : (V.D (F.c.ob A)).H = (W.D A).H := by
  funext t
  simpa only [Pens.map_empty, Deg.P_empty, neg_neg] using
    F.P h Pens.empty_nonneg (fun i => i.elim) (-t)

lemma slope (h : W.Bundle A) : V.slope (F.c.ob A) = W.slope A :=
  Deg.slope_eq_of_H (F.H h)

variable [V.Metric]

@[wt] lemma semi (h : W.Semi A s) : V.Semi (F.c.ob A) s where
  bundle := F.bundle h.bundle
  eq := by rw [F.d, F.r]; exact h.eq
  le {X} hx := by
    rw [← sub_nonpos]
    refine ((F.bundle h.bundle).good.score_le_H s hx).trans ?_
    rw [F.H h.bundle]
    unfold Deg.H
    refine csSup_le ?_ ?_
    · exact Set.Nonempty.image _ ⟨_, h.bundle.reg_bot⟩
    · rintro _ ⟨Y, hy, rfl⟩
      exact sub_nonpos.mpr (h.le hy)

lemma semi_iff : V.Semi (F.c.ob A) s ↔ W.Semi A s := ⟨F.semi_of, F.semi⟩

@[wt] lemma neutral (h : W.Neutral A) : V.Neutral (F.c.ob A) := F.semi h

lemma neutral_iff : V.Neutral (F.c.ob A) ↔ W.Neutral A := F.semi_iff

@[wt] lemma clear {X} (h : W.Clear A X) : V.Clear (F.c.ob A) (F.g.cut X) where
  toReg := F.reg h.reg
  neutral := F.neutral h.neutral
  eq := (F.deg h.reg).trans h.eq

end Strong
end OAI.NumberTheory.BSD.RADCOM.Coh
