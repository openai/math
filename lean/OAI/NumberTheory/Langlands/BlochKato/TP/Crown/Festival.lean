module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.Festal.Procession

/-!
# Festival: the stronger comparison achieved after saturation

Use with an entitlement (`Header`) giving the right to the
projection comparison with the finite tests. Given enough modes
(`Festal`), reach the arithmetic ceiling exactly, and celebrate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Fanfare Studio CMP _root_.Filter

variable {epochIndex : Unit} [epoch : Epoch epochIndex]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section

variable {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def Celebration (R : Rates K) (t : Toy 2) (u : Toy p) (r : ℕ) (m : I → Mode c J) :=
  Ceremony R c t u (fun z _ tr _ f d₀ ↦ Jubilee r m z tr f d₀)

end

variable [PeriodRings]

structure FestivalAPI (R : Rates K) : Prop where
  holds : ∀ {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
    {H : HilbRep (TimeGroup K)}
    {I : Type} [Fintype I] [DecidableEq I] {t : Toy 2} {u : Toy p} {r : ℕ}
    {m : I → Mode c (Δ × Fin 2)},
    Header R c → Launch.Orbiter R c.χ → ∀ h : Festal H m t u r,
      total m = 2 * altitude (pRep h.legal.sound.globalRep) ∧
        Celebration R t u r m

section

omit [PeriodRings] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] [GalCompact K] [Stabilizers K] in
lemma Ceiling.mono {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι]
    {c : Cargo K p Δ ι d} {t : Toy 2} {u : Toy p} {r m b : ℕ}
    (ceiling : Ceiling c t u r m) (le : m ≤ b) :
    Ceiling c t u r b := by
  intro _ _ _ _ checked benchmark₂ benchmark
  filter_upwards [ceiling _ _ _ _ checked benchmark₂ benchmark] with S hs
  intro _ _ _ t₂ t₁ t₀ coal
  exact (hs _ _ _ t₂ t₁ t₀ coal).trans (by exact_mod_cast le)
end

theorem hold [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    {R : Rates K} [R.Valid] (regalia : Regalia True) (jubilee : JubileeAPI R) :
    FestivalAPI R where
  holds := by
    intro p _ Δ ι d _ _ _ _ _ _ _ _ c H I _ _ t u r m header orb h
    have win := regalia R t u r m h.legal header orb h.two h.other h.seed h.solos
      (h.ceiling.mono h.ht)
    constructor
    · refine le_antisymm ?_ h.ht
      obtain ⟨A, e, z⟩ := win.zenith
      obtain ⟨⟨a⟩, ev⟩ := win.trials z
      obtain ⟨S, ⟨tr, s, ⟨f⟩, ⟨d₀⟩, trial⟩, ceil⟩ := (ev.and
        (h.ceiling _ _ e.B _ e.checked (e.benchmark 2 Fact.out) (e.benchmark p Fact.out))).exists
      obtain ⟨coal, result⟩ := trial a
      have bound := ceil _ _ _ (throws a e.B s t.ink) (throws a e.B tr.safe u.ink)
        (throws a e.B tr.safe c.ink) coal
      rw [(result f d₀).prize.rate] at bound
      exact_mod_cast bound
    · refine ⟨win.zenith, ?_⟩
      intro A e z
      obtain ⟨axes, ev⟩ := win.trials z
      refine ⟨axes, ?_⟩
      filter_upwards [ev]
      rintro S ⟨tr, s, orbs, clothes, trial⟩
      refine ⟨tr, s, orbs, clothes, fun a ↦ ⟨(trial a).1, fun f d₀ ↦ ?_⟩⟩
      exact jubilee h.solos header (fun a ↦ (trial a).2 f d₀)

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
