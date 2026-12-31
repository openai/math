module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Loom
public import OAI.NumberTheory.Langlands.RunnerMorphOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseAPI

/-! # Cloth for image pennants -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {φ : Map R S}
variable {X : Pennant P L G}
variable (g : PhaseMorph φ l m l' m') (x : X.Valid l m)
include g x
local notation "Y" => postPennant φ Q X

theorem matching : φ.Matches P Q X.tape.uses := by
  rw [x.uses]
  exact ⟨g.strong,g.left.tape.places,g.uses.symm ▸ g.right.tape.places,fun _ => g.place _⟩

variable [R.Full] [S.Full]
variable [TapeMap.PhaseAPI] [SetupPricesAPI]

theorem post_valid : (Y).Valid l' m' := by
  have := g.left.prices.ambient
  have := g.right.prices.ambient
  have map := matching g x
  have lab := TapeMap.PhaseAPI.pre_map map x.toPrePhase
  exact {
    tape := lab.tape
    motion := g.right.motion
    label := lab.label
    separation := lab.separation
    subset := by rw [← g.retained]; exact lab.subset
    localAt := by
      intro p hp
      rw [← g.retained] at hp
      have eq : m'.h p = (m.extend φ Q).h p := (funext (g.motion hp)).symm
      rw [eq]
      exact lab.localAt hp
    horizon := g.right.horizon
    full := TapeMap.TapeAPI.full_map map x.full
    mult := x.mult
    uses := x.uses.trans g.uses
  }

variable [EvalMPAPI] [RatesAPI]

theorem post_loom : Loom Q l φ X := by
  have := g.left.prices.ambient
  have := g.right.prices.ambient
  have r := g.left.prices
  have a := x.toUnitPhase.prices
  have b := (post_valid g x).toUnitPhase.prices
  exact {
    src := a.slots.valid
    tgt := b.slots.valid
    left := by
      rw [← (RatesAPI.compare r a rfl (fun _ _ => rfl)).slotOK]
      exact fun hf _ => hf.all_width _
    right := by
      rw [← (RatesAPI.compare r b g.retained g.laws).slotOK]
      exact fun hf _ => hf.all_width _
    uses := x.uses
    slotK := (TapeMap.LabelAPI.map (matching g x) x.tape x.label).slotK
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
