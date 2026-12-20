module

public import OAI.NumberTheory.BSD.C11.B.Engine
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
import OAI.NumberTheory.BSD.C11.B.Extra
import OAI.NumberTheory.BSD.C11.B.DyeClosed
import OAI.NumberTheory.BSD.C05.Energy.Optimize

/-!
# Quaternionic EI inputs from matrix energy
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11
open HeckeWeil.AR Paints MatrixDegree QDegree

variable {ι : Type} [Fintype ι] {L : Type 1} [RankLat L]
  {β : Set.Ioc (0:ℝ) 1} {D : QDegree ι L} {e : BSD.Biform ι}

private theorem stairs [GradeTheory] (hc : D.Closed) (hf : (D.real β).Finite)
    (hs : ∀ X Y, e X Y = e Y X) (h : D.Stairs β.val e) :
    D.BonusEI β e := by
  have k := GradeTheory.stairs (h.real β D hs) (hc.real β) hf (fun _ _ => hs _ _)
  refine ⟨k.1, fun g hg hu => ⟨D.upgraded β g e, ?_, D.upgraded_probe β g e⟩⟩
  exact k.2 g hg hu _ (D.covered_upgraded β g e) (D.upgraded_symm β g e hs)

private theorem pays (hc : D.Closed) (h : D.BonusEI β e) :
    D.Pays e := by
  let X (x : QCol ι) := (qPaint ι β).probe () (QCol.realEquiv x)
  have hn (x) : 0 ≤ X x := (qPaint ι β).probe_nonneg () _
  have eq (x) : D.probe x = (D.real β).view (X x) := by
    unfold X; rw [view_real_probe, LinearEquiv.symm_apply_apply]
  have att (x) := h.ei.toBasic.bare_attains (hc.real β) (hn x)
  constructor
  · intro y
    rw [eq, ← opt_bare]
    simpa only [channel_bare] using (att y).channel
  · intro x y
    rw [eq, eq, ← opt_bare]
    exact (att y).regular.view (hn x)
  · intro x y
    rw [eq, eq, ← opt_bare, spread_view _ (att y).regular.int (hn x),
      ← BSD.Biform.asEuler_probe β, h.ei.symm]
    exact h.ei.toBasic.euler_le_eval (hc.real β) (hn y) (hn x)

public theorem qEngine [GradeTheory] : QEngine where
  stairs := stairs
  pays := pays

end OAI.NumberTheory.BSD.C11
