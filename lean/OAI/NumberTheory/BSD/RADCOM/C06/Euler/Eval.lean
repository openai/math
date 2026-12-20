module

public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Local
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Tuning at local evaluations

Evaluation lengths compatible with tests from neutral category.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

variable [EvalTheory] {W : Coh} [W.Strict] {v : W.Place}

lemma Coh.Place.Ev.scale_len_right (ω : v.Ev) {X A} (hx : v.Local X) (ha : W.Bundle A) :
    ω.len.obj (X*A) = ω.len.obj X * W.r A := by
  rw [mul_comm, ← ω.len_bundle_mul ha hx]
  simpa using ω.len.obj_of_iso (X.iso_swap A) (by simpa using hx.mul_right A)

namespace Tests.Good
variable [W.Metric] [W.TensorCompat] [W.Linear KB]
variable {T : Tower} [T.Laws] {Y : Tests T W.N} (h : Y.Good) (ω : v.Ev)
include h

lemma tuned_eval_local :
    Y.c.Tuned Y.J v.Local ω.len.obj :=
  h.tuned_c (by simpa only [ω.local_full_iff] using ω.len.additiveOn)
    (fun _ _ ha _ => ha.mul_right _)
    (fun _ _ ha hb => ω.scale_len_right ha hb.bundle)

lemma tuned_eval :
    Y.c.Tuned Y.J (fun X => ω.len.Local X.full) ω.len.obj := by
  simp_rw [ω.local_full_iff]
  exact h.tuned_eval_local ω

lemma tuned_eval_killed {r : ℝ} (hr : 0 ≤ r) :
    Y.c.Tuned Y.J (v.Killed r) ω.len.obj :=
  (h.tuned_eval_local ω).restrict (fun _ ha => ha.isLocal) (v.kClosed_killed hr)
    (fun _ _ _ ha _ _ => ha.mul_right _)

end Tests.Good
end OAI.NumberTheory.BSD.RADCOM
