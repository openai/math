module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Shell.Origin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-! # The onyx seed: fixed X and canonical aglets -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T} {m : S.Records} {n : T.Records}
  {M : Type} {g : Game M}
  {h : Shell g x U m}


namespace Shell

def Fits (x : Years K S) (g : Game M) (U : UFrame I) (X : K) : Prop :=
  Tendsto (fun i => (x i).bench.rank ((x i).wires X)) U.f (nhds g.rX)

structure Tandem (h : Shell g x U m) (X : K) (a b : Aglet I) : Prop where
  xok : h.h.hedgeX.Ready a
  xwidth : a.width = g.ξ
  yok : h.h.Moon b
  ywidth : b.width = g.ζ
  mass : Fits x g U X

variable {X : K} {a b : Aglet I}

abbrev Tandem.onyx (r : h.Tandem X a b) : h.h.seed :=
  ⟨a.bed (fun i => (x i).wires X), r.xok.usage, r.xok.width,
    g.rX + 1, r.mass.eventually (ge_mem_nhds (by simp))⟩

theorem Tandem.origin (r : h.Tandem X a b) :
    h.Origin r.onyx (a.bed (fun _ => X)) := rfl

theorem Tandem.strung (r : h.Tandem X a b) : h.Strung r.onyx b := by
  refine ⟨⟨?_, ?_⟩, r.yok, r.ywidth⟩
  · exact (add_zero _).trans r.xwidth
  · have k : rank (x.machine m) U (unitX h.h).val.box = 1 :=
      (tendsto_const_nhds.congr fun i => (weight_unit _ i).symm).limUnder_eq
    rw [massX, k, mul_one]
    exact (r.mass.congr fun i => (Grain.weight_box (M := x.machine m) r.onyx.grain i).symm).limUnder_eq

theorem Cameo.nonneg [GeneralizedBooleanAlgebra M] {c : h.Cameo} (z : c.OK) : 0 ≤ g.rX :=
  z.mass ▸ mul_nonneg (c.v.grown.parcel ()).nonneg c.p.ok.1.nonneg

end Shell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
