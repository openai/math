module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Road
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.Short.SparkMission
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark.SparkMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Road probes over the good primes

Eligibility lemmas. E.g.:
take one road supporting a family of parlors.
At any design with success through that eligible road,
one can also test through *any* sufficiently large donor.
At literal singleton or spark, can even call on the straight road
for any good donor.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial

open LatticeModifications Supply Provenance
open Filter Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I : Type} {U : UFrame I} {S : Finset Nat.Primes}
variable {s : Stage g.d.N} {x : Ramp g.clock I}

lemma larger {r : Road g K s} (h : (r.excursion I).Eligible S U x)
    {d : Donor K} (hd : d.p ∉ S) (large : r.d.P ≤ d.P) :
    ((⟨d, r.pre⟩ : Road g K s).excursion I).Eligible S U x where
  nonempty := h.nonempty
  all a ha := by
    obtain ⟨c, lim, range⟩ := h.all a ha
    exact ⟨c, lim, range.mono large⟩
  ok := {
    prime := hd
    stabilizes := by simp [Road.excursion]
    kernel := by simpa [Road.excursion, Excursion.curr] using h.ok.kernel
    lim := h.ok.lim
  }


lemma straight {p : Spark g} (hp : p.Short)
    {d : Donor K} (hd : d.p ∉ S) (L : UFrame MainIdx) :
    (Excursion.straight g (loose g) _ d).Eligible S L (fullSpark p).toRamp ∧
    (Excursion.straight g (loose g) _ d).Eligible S L (hubOnly p).toRamp := by
  have h := hp.straight L (loose g) hd
  refine ⟨h, ⟨⟨Finset.singleton_nonempty _, fun a ha => h.all a ?_⟩, h.ok⟩⟩
  rw [Finset.mem_singleton.mp ha]
  exact p.hub_mem

/-- Even offsets varying within compact range. Displaced clocks at
all names in a compact subset of the chamber range. No assumption
here that the original colors were constant. -/
lemma compact_road (ne : x.shape.Nonempty)
    {d : Donor K} (hd : d.p ∉ S)
    {Ω : Set (s.Packet → TimeGroup K)} (hc : IsCompact Ω)
    {pre : I → s.Packet → TimeGroup K}
    (kernel : ∀ᶠ i in U.f, ∀ a, g.frob (pre i a) = 1)
    (h : ∀ᶠ i in U.f, pre i ∈ Ω)
    {C : Set g.clock.Color} (cc : IsCompact C)
    (range : ∀ c ∈ C, g.d.Range g.clock d.P c)
    (placed : ∀ a ∈ x.shape, ∀ᶠ i in U.f,
      g.clock.shift (g.lag s (pre i)) (x.colors i a) ∈ C) :
    (⟨d, 0, pre⟩ : Excursion g K s I).Eligible S U x where
  nonempty := ne
  all a ha := by
    obtain ⟨c, cin, lim⟩ := cc.ultrafilter_le_nhds (U.ultra.map _)
      (le_principal_iff.mpr (placed a ha))
    exact ⟨c, lim, range c cin⟩
  ok := {
    prime := hd
    stabilizes := by simp
    kernel := by simpa [Excursion.curr] using kernel
    lim := by
      obtain ⟨z, _, lim⟩ := hc.ultrafilter_le_nhds (U.ultra.map pre)
        (le_principal_iff.mpr h)
      exact ⟨z, lim⟩
  }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.OTrial
