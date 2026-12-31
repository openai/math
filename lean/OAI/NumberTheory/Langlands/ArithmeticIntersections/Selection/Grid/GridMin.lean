module

public import OAI.NumberTheory.Langlands.GridPrint
public import OAI.NumberTheory.Langlands.LMS.ArithSetup

/-!
# Grid coherence of arithmetic minimizers
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid

open EN Filter

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type}
    {D : LMS.ArithSetup C V}
    {K L : LabelKit} {R : Grid K L}
    {F : SGFun L.groupoid (Row.core C)} {A : Lab K}

theorem combines_minimizer (h : D.Theory) (hn : ∀ X, D.Neutral (F.row X))
    {S : RefSpec V} (hs : S.Valid D.wt)
    (z : ∀ t, D.Refs S (F.row (R.part t A))) (hz : ∀ t i, rk (z t i) = 0)
    {d : Slice} (hc : ∀ i, R.Combines F (fun t => z t i) d) :
    R.Combines F (fun t => D.minimizer S (z t)) d := by
  rw [Combines, ← h.minimizer_mul (hn _) (hn _) hs _ _ (hz _) (hz _),
    ← h.minimizer_act (h.neutral_mul (hn _) (hn _)) (hn _) _ hs, funext hc]

theorem coherent_minimizer (h : D.Theory) (hn : ∀ X, D.Neutral (F.row X))
    {S : RefSpec V} (hs : S.Valid D.wt)
    (z : ∀ t, D.Refs S (F.row (R.part t A))) (hz : ∀ t i, rk (z t i) = 0)
    (hc : ∀ i, R.Coherent F (fun t => z t i)) :
    R.Coherent F (fun t => D.minimizer S (z t)) :=
  (eventually_all.mpr hc).mono fun _ => combines_minimizer h hn hs z hz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
