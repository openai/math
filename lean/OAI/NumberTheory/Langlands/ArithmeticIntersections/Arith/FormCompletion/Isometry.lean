module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionBasic
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Met
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.BipSeq

/-! Isometry in any valid form completion. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion

open scoped Ac

variable {R : Arith} {X Y : R.G}

theorem form_bip (Q : R.FormCompletion) (L : Form X) (M : Form Y) :
    Q.form (L.bip M) = (Q.form L).bip (Q.form M) := by
  have i : Q.incl.g.bipIso X Y = IsoA.refl _ := AF.id_bipIso X Y
  have k := Q.incl.form_bip L M
  rw [i, Form.reframe_refl] at k
  exact k

variable {Q : R.FormCompletion}

theorem Valid.pole (h : Q.Valid) (L : Form X) (M : Form Y) (f : Mor X Y) :
    (Q.form L).pole (Q.form M) f = L.pole M f := by
  have e : (Q.form L).deg = L.deg :=
    (Q.incl.bundle L.rep).deg_form.trans (Q.incl.deg_eq _)
  unfold Form.pole
  rw [← Q.form_bip, h.old_degree, e]

theorem Valid.isometry (h : Q.Valid) (X : R.G) :
    Isometry (Q.form (X := X)) := by
  intro L M
  rw [Form.edist_eq, Form.edist_eq, h.pole, h.pole]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompletion
