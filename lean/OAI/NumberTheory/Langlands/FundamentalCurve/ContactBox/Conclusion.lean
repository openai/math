module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Source
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.At
import OAI.Combinatorics.Langlands.RankUltra
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.ContactInnerEngine
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Engine.Factory
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Roll

/-!
# From positive-width sector sources to all projected laws
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Combinatorics.Langlands


theorem haveRoll : HasRoll := by
  constructor
  intro ι U _ X _ _ _ c b hc hz hb
  have : RankUltraBound U X c :=
    { nonneg := .of_forall fun n => (hc n).le
      below := ⟨0,.of_forall fun n => by rw [hz,mul_zero]⟩
      above := ⟨b,.of_forall fun n => (hb n).le⟩ }
  have : CutOK (RankUltra U X c) := by
    refine { rk_bot := ?_ }
    have h := (RankUltra.lim U X c).tendsto_rk ⊥
    rw [map_bot] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr
      fun n => by change 0 = _ * rk (⊥ : X n);rw [hz,mul_zero])
  exact ⟨{ L := RankUltra U X c
           cls := (RankUltra.lim U X c).toBoundedLatticeHom
           onto := RankUltra.lim_surjective U X c
           limit := (RankUltra.lim U X c).tendsto_rk }⟩

variable {K : Type} [TopologicalSpace K] [MeasurableSpace K] [Group K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]

theorem boxes_of_sources (h : ∀ x : PlacePt K,
    Nonempty (Source (Ω := ℕ) Filter.atTop (here x))) : ContactBoxes K := by
  have := haveRoll
  apply contactBoxes
  intro x
  obtain ⟨s⟩ := h x
  exact (s.engine UFrame.omega_le_atTop).exists_sound

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
