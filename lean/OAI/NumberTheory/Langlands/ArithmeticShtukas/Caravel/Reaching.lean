module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Beat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Pass
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Landing

/-! # Acceleration along the beat -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission DG Lab PIT Supply Bench

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I : Type} {S : Theme I} {p : Course} {x : Years K S} {U : UFrame I}
  {key : x.Buttons} {b c : Buoy p x U}
  {r : Thread.Coast x.waters} (hr : Reserve x U r)

abbrev Bridge (lb : b.Live) (lc : c.Live) : Prop :=
  Links b.pier.price b.rate (lb.littoral p.c hr.inlet)
    c.pier.price c.rate (lc.littoral p.c hr.inlet)

variable [DayLaw] [BookLaw] [SealLaw] (law : (bareDepot K p.c).BasicLaw)

include law

theorem Tick.reach (t : Tick key b c) : Bridge hr t.1 t.2.1 := by
  rcases t with ⟨lb, lc, m, d, s, wind, vac, rate⟩
  refine ⟨d.h, Pass.shows ?_ rate, ?_⟩
  · exact (s.passport law).shows (law.base.bench s.left.src)
      (law.base.bench s.right.src) p.zone (.self p.zone)
  · obtain ⟨T⟩ := s.tiller
    obtain ⟨f⟩ := vac (T.left.trim lb) (T.right.trim lc) hr
    exact ⟨T.sail wind lb lc hr.inlet f⟩

theorem Beat.reach (h : Beat key b c) (lb : b.Live) (lc : c.Live) :
    Bridge hr lb lc := by
  induction h with
  | refl => exact Links.refl ..
  | tail _ t ih => exact (ih t.1).trans (t.reach hr law)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
