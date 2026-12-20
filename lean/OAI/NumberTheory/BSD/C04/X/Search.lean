module

public import OAI.NumberTheory.BSD.C04.ProbeLaw
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.C04.Specified

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04
open C02 RankCircuits.EC HeckeWeil.AR

structure SearchRun where
  N : Type
  I : Type
  π : I → N
  u : Ultrafilter I
  K : N → NF
  s : I → ℝ
  pos : ∀ i, 0 < s i
  exhausts : Exhausts u (fun i => K (π i))

namespace SearchRun

def Works (r : SearchRun) (b : GRW) (E : Geo) : Prop :=
  ∀ (c : ℝ), 0 ≤ c →
  ∀ {A B : ∀ n, CA (r.K n)} (p : ∀ n, Pair (A n) (B n))
    (z : ∀ n, Probes b (A n).L), (∀ n, ProbeLaw E c b (A n) (z n)) →
  ∃ C, GoodCuts r.u (fun i => B (r.π i)) r.s C ∧
    RestrictionOK r.u r.π (fun i f => dil (r.s i) ((p (r.π i)).G f)) C
      (Specified (Filter.map r.π r.u) (fun n (a : ProbeGen E b) => (z n).eval a))

end SearchRun

class Search : Prop where
  run (b : GRW) (S : Finset Geo) :
    ∃ r : SearchRun, ∀ E ∈ S, r.Works b E

end OAI.NumberTheory.BSD.C04
