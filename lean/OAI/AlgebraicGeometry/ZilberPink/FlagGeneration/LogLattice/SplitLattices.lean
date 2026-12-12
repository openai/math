module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Existence
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Pairing
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.PairingAtInfinity
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Infinity
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization

/-!
# Construction of split logarithmic bundles
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

lemma Ready.complete {s : P.Strip} {V : Coeff s.total.H n} {h : P.A[X]}
    {δ S T} (r : Ready V h δ S T) :
    ∃ K : SplitBundle P.A ι n, K.δ = δ ∧ K.S = S ∧ K.T = T ∧ Done s V h K := by
  obtain ⟨ad,⟨t⟩⟩ := r
  obtain ⟨num,M,y⟩ := t.logarithmic
  obtain ⟨Q,e,iQ⟩ := y.pairing
  let K : SplitBundle P.A ι n := ⟨δ,S,T,num,Q⟩
  refine ⟨K,rfl,rfl,rfl, ⟨(fun a => (y.conn_eq a).symm), e⟩,?_⟩
  intro dg d
  have b := t.pair_bounds Q e iQ
  refine ⟨(fun p z => ad p z),
    ⟨?_,(fun a i j => y.base_bound a i j)⟩,
    ⟨(fun i j => (b i j).1),(fun i j => (b i j).2)⟩,
    M,?_,y.spec⟩
  · intro i j
    simp only [SplitBundle.topNum,add_zero]
    exact y.vertical i j
  · intro a i j
    change s.poly ∣ (num a - dg a • M) i j
    have de := s.ringMap_injective ((d a).trans (s.partial_ringMap a _))
    rw [de]
    refine t.line.dvd (fun c hc => ?_)
    rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul]
    exact sub_eq_zero.mpr (congrFun (congrFun (y.residue _ hc a) i) j)

lemma Prepared.equipped {s t : P.Strip} {V : Coeff s.total.H n}
    (h : Prepared s t V) : Equipped s t V := by
  obtain ⟨d,B,_,_,_,k,r⟩ := h
  obtain ⟨K,-,-,-,done⟩ := r.complete
  exact ⟨d,B,K,k,done⟩
