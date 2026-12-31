module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unbase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Law.Split
import OAI.NumberTheory.Langlands.LawObservations

/-! # Admissibility on based torsion -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Law
open scoped Ac

variable {R : Arith} [NeutralTensor R] [PortCriterion]

private theorem port_eval (cmp : R.EvalComparison)
    {v : R.Place} (e : v.Eval) {n} (p : Fmt v.Tors (Fin n)) :
    AdmissiblePort R.N (e.length p.src) (e.length p.tgt)
      (fun q => e.length.rk (Fmt.pair v.nTors p q)) := by
  have h := PortCriterion.admissible (cmp v e.length (e.evalPositive v)) p
  simp only [TLaw.mass,e.length.respectsSplit.rk_internal,Length.rk_aid] at h
  exact h

public theorem based_port (cmp : R.based.EvalComparison)
    {v : R.Place} (e : v.Eval)
    (eval : ∀ w, R.unbase.place w = v → ∃ e' : w.Eval, ∀ X, e'.len X = e.len (R.unbase.c X))
    {n} (p : Fmt v.Tors (Fin n)) (hx : Based (v.forget p.src)) (hy : Based (v.forget p.tgt)) :
    AdmissiblePort R.N (e.length p.src) (e.length p.tgt)
      (fun q => e.length.rk (Fmt.pair v.nTors p q)) := by
  obtain ⟨w,ew⟩ := unbase_place_surjective v
  obtain ⟨e',he⟩ := eval w ew
  let J : AF w.Tors v.Tors :=
    v.torsSub.lift (w.forget.seq R.unbase.c)
      (fun X => (R.unbase.isLocal_iff ew _).mpr X.2)
  have ej : J.Exact := AF.Exact.of_seq
    (show (J.seq v.forget).Exact from w.torsSub.incl_exact.seq R.basedC.incl_exact)
    v.torsSub.incl_faithful
  have el : e'.length = e.length.precomp ej := by
    ext X
    exact he (w.forget X)
  let lift (X : v.Tors) (h : Based (v.forget X)) : w.Tors :=
    ⟨h.lift, (R.unbase.isLocal_iff ew _).mp X.2⟩
  let p' : Fmt w.Tors (Fin n) := ⟨lift _ hx,lift _ hy,p.arr⟩
  have good := lower_port (port_eval cmp e' p')
  simp only [el,Length.precomp_rk] at good
  exact good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
