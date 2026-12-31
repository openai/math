module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Podium
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Fuse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Assembly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Concert
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Acoustic
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.DaisClip
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Tints

/-!
# Completing the concrete board, given bridges
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {χ : Chime K d} {w : Widths}
variable [Division] [TorsionData] [Quartic] [Package]
variable (R : Rates K) (W : World (Chart.little K) w χ.weight)

variable [Code.Phases] [ActorLaws] [W.B.Scalar]
variable {W} {M z : ℕ}

theorem Carol.plays (car : Carol W M z)
    (ward : UnaryWard (Chart.little K) w W.B W.E M) :
    (podium R W z M).Plays unaryCost car.Z where
  mem hx _ hu _ _ _ _ hb _ := by
    rw [podium_crit,podium_wire _ _ _ _ (Floor.price ..)]
    exact car.Z_mem hx hu hb _ _ _
  compat hx _ _ _ _ _ _ _ hb le _ := by
    rw [podium_crit,podium_wire _ _ _ _ ((Floor.price ..).sub (Floor.toll ..))]
    exact car.Z_compat hx hb le _ _ _ _
  radius hx _ hu _ ha _ _ hb _ hT _ ht _ hH := by
    simp_rw [podium_crit,podium_low _ _ _ _ (Floor.price ..)]
    exact car.acoustic ward hx hu ha _ hb hT hH ht

def knobsOf (c : ℕ → ℕ) (hc : ∀ n, 0 < c n) : Knobs :=
  ⟨unaryCost,c,summit,by decide,hc⟩

variable [SMulCommClass K0 W.E.R W.R] [RadAPI]
variable {c : ℕ → ℕ}

theorem crescendo (assem : Assembly R χ w W)
    (book : ∀ z, w.b z = 1 → ∀ M : ℕ, ∀ [NeZero M],
      2 ≤ M → Nonempty (Carol W M z))
    (hc : ∀ n, 0 < c n)
    (bridge : ∀ {M z : ℕ} [NeZero M] (car : Carol W M z)
      (ι : Type) [Fintype ι], (podium R W z M).Bridges ι (c (Fintype.card ι)) car.Z) :
    Fuse (W.B.cadre W.E w) (W.B.dye W.E w) χ R := by
  refine ⟨_,assem.oil,knobsOf c hc,?_⟩
  intro z hz M _ many
  obtain ⟨car⟩ := book z hz M many
  have laws : (podium R W z M).Laws (knobsOf c hc) car.Z := by
    refine ⟨car.plays R (assem.market M).ward, ?_, bridge car⟩
    intro ι _ p ortho x hx v g hg b gain a ha hak B A hB hBA hA t ht w hw low
    rw [podium_crit,podium_low _ _ _ _ (Floor.price ..)] at low
    exact car.independent (M := M) ortho hx v hg ha hak hB hBA hA
      (t := t) ht hw low

  have ok : ∃ Z, (podium R W z M).Laws (knobsOf c hc) Z := ⟨_,laws⟩
  let D := W.B.cadre W.E w
  let f : D.scalar M →ₗ[W.E.R] dial W M := W.B.includeX W.E w (.of (ZMod M)) 0
  unfold podium at ok
  have done := restrict_dais (W.B.generated W.E (J M))
    (X₀ := fun d => W.B.slot W.E (J M) (bench d))
    (fun d => W.B.slot_le_generated (G := J M) W.E d)
    f ok
  exact done

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
