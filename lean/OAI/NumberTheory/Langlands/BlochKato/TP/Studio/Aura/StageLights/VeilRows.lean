module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Veil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.Spark
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sheet.PayRead
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sheet.DeckRead

/-!
# Decks and paid rows for the grid gauge
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura.StageLights

variable {A : Aura K} {R : Rates K} (h : A.StageLights R)
include h

lemma gauge {I : ℕ → Type} {f : ∀ n, I n → Paint K} (hf : Sheet A.P A.b f) :
    Gauge (fun _ => A.E) (restricted (A.cloudbank f) (A.cloud f)) :=
  hf.gauge (fun n => h.mist h.ok.choose_spec (mg n))

theorem veilRect (r : HR) : (A.veil r).RectRule where
  le _ := A.T.lobe_le _ _ _
  read hd he _ _ deal _ _ hz hw read :=
    Sheet.deck (M := A.ink.system.stage)
      (fun n => h.mist h.ok.choose_spec (mg n)) rfl
      (A.sheet_of_rectDomain hd) (A.sheet_of_rectDomain he) deal hz hw read

theorem veil_rows (x : ℕ) (L : A.ink.system.License A.ink.system)
    (pay : ∀ H : ℕ → ℝ, (∀ n, 2 ≤ H n) → QP' H →
      ∃ B : ℕ → ℝ, QP' B ∧ ∀ᶠ n in uf.f,
        1 ≤ B n ∧ ∀ (a : Pole K) (F : Module.End A.E.R (A.ink.M n)), L n a F →
          ∀ d, Quarto A.P A.b d → Quarto A.P A.b (d + mark x a) →
          Expense A.E (A.mist (mg n) d) (A.mist (mg n) (d + mark x a))
            F (B n) ((Raw.vol A.P A.b d + Raw.vol A.P A.b (d + mark x a)) / H n))
    (r : HR) :
    (A.veil r).Rows (A.veil r) A.space.rectDomain x L := by
  intro I d e hd he a f ok z w hz read
  have sd := A.sheet_of_rectDomain hd
  have se := A.sheet_of_rectDomain he
  refine Sheet.pays (fun n => h.mist h.ok.choose_spec (mg n)) sd se f ?_ ?_ hz read
  · filter_upwards [ok, sd.quarto] with n g q i
    rw [(g i).1]
    exact (g i).2.2 _ (q i).2.1
  · intro H h2 hH
    obtain ⟨B,hB,p⟩ := pay H h2 hH
    refine ⟨B,hB,?_⟩
    filter_upwards [ok,sd.quarto,se.quarto,p] with n g q q' p'
    refine ⟨p'.1,fun i => ?_⟩
    rw [(g i).1]
    exact p'.2 _ _ (g i).2.1 _ (q i) ((g i).1 ▸ q' i)

end Aura.StageLights

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
