module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandTurn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ExposureOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Generic exposure fits
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

variable {s : Stage g.d.N} {x : Ramp g.clock I}

lemma Config.Variegated.packet_year (h : g.Variegated s U x) :
    ∀ᶠ i in U.f, ∀ a ∈ x.shape, g.d.Packets g.clock s.pack (x.colors i a) := by
  suffices ∀ᶠ i in U.f, ∀ a : x.shape, g.d.Packets g.clock s.pack (x.colors i a) from
    this.mono fun _ h a ha => h ⟨a,ha⟩
  apply eventually_all.mpr
  intro a
  obtain ⟨t, ht, hr⟩ := h.all a.1 a.2
  exact ht.eventually hr.eventually

namespace Excursion

variable {e : Excursion g K s I} {y : Ramp g.clock J}
  {S : Finset Nat.Primes} {b : U.Branch V} {k : J → s.Packet → ℤ}

lemma Eligible.range_year (h : e.Eligible S U x) :
    ∀ᶠ i in U.f, ∀ a ∈ x.shape,
      g.d.Range g.clock e.d.P ((e.hues x).colors i a) := by
  suffices ∀ᶠ i in U.f, ∀ a : x.shape,
      g.d.Range g.clock e.d.P ((e.hues x).colors i a) from
    this.mono fun _ h a ha => h ⟨a,ha⟩
  apply eventually_all.mpr
  intro a
  obtain ⟨t, ht, hr⟩ := h.all a.1 a.2
  exact ht.eventually hr.eventually

lemma Exposure.climate (h : e.Exposure S b k x y) (l : g.setup.Scope p)
    (hp : p = e.d.p) :
    ∀ᶠ i in U.f,
      Terrain.Climate (b.over i) x.shape
        (fun j => g.plainLag l (k j ∘ s.pack) (y.colors j))
        (g.plain l (g.lids p) ((e.hues x).colors i)) := by
  subst p
  filter_upwards [h.escapes, h.eligible.range_year,
    eventually_all.mpr fun a : x.shape => h.redo.cols a.1 a.2] with i hi hr hc
  exact Config.plainLag_climate l (fun j => hi.high _) hr (fun a ha => hc ⟨a,ha⟩)

lemma Exposure.fitting (h : e.Exposure S b k x y) (l : g.setup.Scope p)
    (hp : p = e.d.p) :
    Terrain.Fitting V x.shape (fun j => g.plainLag l (k j ∘ s.pack) (y.colors j)) := by
  subst p
  refine Config.plainLag_fitting l (eventually_all.mpr fun a => ?_) (fun a ha => ?_)
  · exact b.eventually_iff.mpr (h.escapes.mono fun _ hi =>
      (hi.high (s.pack a)).eventually (eventually_ge_atTop 0))
  · exact (h.convergence a ha).imp fun _ => And.symm

end Excursion
end OAI.NumberTheory.Langlands.ArithmeticShtukas
