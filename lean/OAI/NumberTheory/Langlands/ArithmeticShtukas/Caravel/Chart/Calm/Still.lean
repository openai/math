module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Crew
import OAI.NumberTheory.Langlands.PriceCuts

/-! # Still through the thin gate -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

namespace Chart.Calm

/-- Thin-image objects are quiet. -/
theorem still_thin {x : Plan s} {z : Chart x} {h : x.Helm}
    {u : z.slow.Rate} {v : z.late.Rate}
    (calm : z.Calm h u v) (cohort : z.Cohort h)
    (chains : h.Chains) (echo : z.depot.EchoLaw) (X : z.base.C.Obj) :
    u ((z.thin h).obj X) = 0 := by
  have t : z.thin h ≫ z.replay h = z.blade h :=
    echo.chain.comp chains.top cohort.thin cohort.replay cohort.blade
  have b : z.drop h ≫ z.intern h = z.blade h :=
    echo.chain.comp chains.bottom cohort.drop cohort.intern cohort.blade
  rw [← calm.replay, ← calm.valid.iso ((z.thin h).objComp (z.replay h) X),
    t, ← b, calm.valid.iso ((z.drop h).objComp (z.intern h) X), calm.still]

end Chart.Calm
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
