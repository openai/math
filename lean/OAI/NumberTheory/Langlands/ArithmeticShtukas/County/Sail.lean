module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Fixes.Match

/-!
# High lag ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {c : County g K I} {x : Ramp g.clock I}


namespace County

structure Port.High (p : c.Port) (U : UFrame I) (k : I → g.d.High → ℤ) : Prop where
  stop (i : I) : p.stop i = .high p.d (k i)
  nonneg : ∀ᶠ i in U.f, 0 ≤ k i
  restores : ∀ᶠ i in U.f, g.Fixes (p.d.frobs (k i))

lemma OK.high (h : c.OK U) : ∃ p : c.Port, ∃ k, p.High U k := by
  cases c with
  | absolute a =>
    refine ⟨.absolute _ AbsPlan.visit_mem, 0, fun _ => rfl,
      Eventually.of_forall fun _ => le_rfl, Eventually.of_forall fun _ => ?_⟩
    rw [Pi.zero_apply, Donor.frobs_zero]
    exact .one
  | long a =>
    change a.OK U at h
    obtain ⟨v,m⟩ := h.exists
    have hv := h.visits v m
    exact ⟨.long v m, v.k, fun _ => rfl, hv.nonneg, hv.restores⟩

namespace Port

abbrev desk (p : c.Port) (l : g.setup.Scope p.d.p)
    (k : I → g.d.High → ℤ) (x : Ramp g.clock I) (i : I) :=
  g.plainLag l (k i) (g.clock.fold p.d.p (p.stop i).l ∘ x.colors i)


lemma High.arrives {p : c.Port} {k} (h : p.High U k)
    (hx : c.Eligible U x) (b : U.Branch V)
    {l : g.setup.Scope p.d.p} (theta : l.theta = g.frob p.d.F) :
    p.Arrives p.d b x (p.desk l k x ∘ b.base) := by
  refine ⟨hx,rfl,?_⟩
  filter_upwards [b.tendsto.eventually h.restores] with j hj
  rw [Function.comp_apply, desk, h.stop]
  exact Config.Fixes.bankMatches l theta hj _

end Port
end County

end OAI.NumberTheory.Langlands.ArithmeticShtukas
