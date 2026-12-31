module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Regalia
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Brooch

/-!
# From royal comparison to reconstruction and splitting
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Studio CMP _root_.Filter

variable {acute : Prop}

section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  [Nonempty Δ] {c : Cargo K p Δ ι d}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [DecidableEq I]
  {A : Aura K} {e : Court A.S} {z : Zenith R c.χ A e}
  {S : Finset VPlace} {tr : Routes c S} {a : Axes A.b} {f : Orb z.sound c.q S}
  {d₀ : Dress e tr} {r : ℕ} {m : I → Mode c J}

private theorem triumph (solo : Solos m) (h : Venture acute r z tr a f d₀)
    (cap : 2 * (score a e.B tr.safe c.ink - r) ≤ total m) :
    Triumph acute r m z tr a f d₀ := by
  choose L claim using fun i ↦
    h.marker (m i).R (m i).C (solo.good i).sound (solo.good i).lesser
      (solo.good i).rate (solo.good i).choir
  have low i := (claim i).mono (solo.good i).rank
  have assemble := brooch tr.legal solo a f
  have prize := h.offer.prize (assemble.claim low).mass_bound cap
  obtain ⟨joint, seals⟩ := assemble.seals low prize.mass.le
  refine ⟨h, solo.good, fun i ↦ ?_, assemble, ⟨L, joint, seals⟩, prize⟩
  exact Nat.cast_injective (((L i).length_rack (m i).C).symm.trans (seals i).exact_length)

end

theorem Royal.reflect (h : Royal acute)
    (pal : ∀ (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
      [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
      [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
      (R : Rates K) [R.Valid], PaletteAPI K) :
    Regalia acute := by
  intro K _ _ _ _ _ _ _ _ _ _ _ _ R _ p _ Δ ι d _ _ _ _ _ _ _ _ c
    t u r I J _ _ _ _ m hc header orb ht hu seed solo ceiling
  have := pal K R
  obtain ⟨init, trials⟩ := h R c t u r hc header orb ht hu seed
  refine ⟨init, ?_⟩
  intro A e z
  obtain ⟨axes, ev⟩ := trials z
  refine ⟨axes, ?_⟩
  filter_upwards [ev,
    ceiling _ _ e.B _ e.checked (e.benchmark 2 Fact.out) (e.benchmark p Fact.out)]
  rintro S ⟨tr, s, orbs, clothes, trial⟩ ceil
  refine ⟨tr, s, orbs, clothes, ?_⟩
  intro a
  obtain ⟨coal, result⟩ := trial a
  refine ⟨coal, fun f d₀ ↦ triumph solo (result f d₀) ?_⟩
  exact ceil _ _ _ (throws a e.B s t.ink) (throws a e.B tr.safe u.ink)
    (throws a e.B tr.safe c.ink) coal

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
