module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.ChartConditions
import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.GroupSizes
import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.CommonBound

/-!
This uses the chart conditions for transport.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Nonstandard Maps

public theorem chartConditions : ChartConditions := by
  unfold ChartConditions
  eventually M =>
  intro S g R fit n O V d c hab ds v cs

  obtain ⟨s,l,r⟩ := ‡stock g hab ds v
  obtain ⟨a,t,f⟩ := ‡canopy g ds l r

  obtain ⟨L,e⟩ : ∃ L : ★ TensorBand, ☆(L = TensorBand.mk n R) := by
    transfer; exact ⟨_,rfl⟩
  have len : Limited ((☆(L.R.len) : ★ ℕ) / S.ρ) := by
    rw [show ☆(L.R.len) = ☆(R.len) by transfer [e]; rw [e]]
    exact fit.len
  have count : Standard ☆(Fintype.card L.n) :=
    ds.of_le (by transfer [v,e]; rw [e]; exact v.rank)

  obtain ⟨N,h,sight⟩ := ‡thrifty g len count ds t
  obtain ⟨p,u⟩ : ∃ p : ★ Adapter.Pool, ☆(p = basin d L a c) := by
    transfer; exact ⟨_,rfl⟩
  refine ⟨p,_,_, (‡standard_reach ds).2,
    h.add ((standard_ofNat 2).mul cs),?_⟩

  have slack := ‡tail g h
  transfer [u,e,s,f,sight,X_ONE g,g.k.one_lt.le,g.C_one,slack]
  rw [u,← e]
  exact cooperative s f sight ‹_› ‹_› ‹_› slack

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
