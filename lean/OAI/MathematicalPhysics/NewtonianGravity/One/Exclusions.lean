module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Units
public import OAI.MathematicalPhysics.NewtonianGravity.One.SA.Excess
public import OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Count
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dichotomy
import OAI.MathematicalPhysics.NewtonianGravity.LevelInvariance
import OAI.MathematicalPhysics.NewtonianGravity.Transfer
import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Result
import OAI.MathematicalPhysics.NewtonianGravity.Volumes
import OAI.MathematicalPhysics.NewtonianGravity.Fiber

/-!
# Paper I: exclusions

Standalone, not using the escape construction.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Set MeasureTheory
open scoped Topology

variable {n d : ℕ} {m : Mass (Fin n)} {l : Level d}

private theorem joint_future_allowed
    (hn : 4 ≤ n) (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1)
    (e : ℝ) (j : Biv d) :
    ∀ᵐ z ∂m.vol (.joint e j), m.outcome .future z ∈ allowed n d := by
  suffices (∀ᵐ z ∂m.vol (.joint e j), m.Super .future z →
      (m.lowerPower .future z, m.upperPower .future z) ∈ triangle (superInterval n d)) ∧
      (∀ᵐ z ∂m.vol (.joint e j), m.Explosive .future z →
      (m.lowerPower .future z, m.upperPower .future z) ∈ triangle (explInterval n d)) by
    filter_upwards [this.1, this.2] with z hs he
    unfold Mass.outcome
    split
    · exact hs ‹_›
    split
    · exact he ‹_›
    · trivial
  by_cases h : n = 4
  · subst n
    have ae := Four.result endsVolume e j hd hm ht
    exact ⟨ae.mono fun _ hz hs => (hz (.inl hs)).elim,
      ae.mono fun _ hz he => (hz (.inr he)).elim⟩
  have h5 : ¬ n < 5 := by omega
  constructor
  · rw [superInterval, ite_eq_right h5]
    split
    · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
      obtain ⟨_, good⟩ := SA.speedLimits hm
      filter_upwards [good .five (.joint e j)] with z hz hs
      have hl := hs.one_le_lowerPower
      have hu := (hz .future).upperPower hm hs (β := 6 / 5) (by norm_num) (by norm_num)
      have hle := m.lowerPower_le_upperPower .future z
      exact ⟨⟨hl, hle.trans hu⟩, ⟨hl.trans hle, hu⟩, hle⟩
    · filter_upwards with z hs
      have hl := hs.one_le_lowerPower
      have hle := m.lowerPower_le_upperPower .future z
      exact ⟨hl, hl.trans hle, hle⟩
  · unfold explInterval
    split
    · have : n = 5 := by omega
      subst n
      filter_upwards [Flux.highSpeeds.ae_joint (.inr rfl) hd hm e j] with z hz he
      exact (he.2.1 (hz .future)).elim
    split
    · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
      obtain ⟨_, good⟩ := SA.speedLimits hm
      filter_upwards [good .six (.joint e j)] with z hz he
      have hl := (hz .future).lowerPower hm he (β := 3) (by norm_num) (by norm_num)
      have hle := m.lowerPower_le_upperPower .future z
      exact ⟨hl, hl.trans hle, hle⟩
    · filter_upwards with z he
      have hl := he.zero_le_lowerPower
      have hle := m.lowerPower_le_upperPower .future z
      exact ⟨hl, hl.trans hle, hle⟩

private theorem ae_allowed
    (hd : d = 2 ∨ d = 3) (hm : m.Pos) (ht : m.total = 1)
    (hv : EndsVolumeAt m l) (s : Side) :
    ∀ᵐ z ∂m.vol l, m.outcome s z ∈ allowed n d := by
  rcases le_or_gt n 3 with hn | hn
  · filter_upwards [hv.ae_normal (by rwa [Fintype.card_fin])] with z hz
    rw [(hz s).outcome]
    trivial
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have := Outcome.borelSpace
  rw [ae_iff]
  apply hm.vol_eq_zero hd
  · exact (isClosed_allowed.measurableSet.preimage (m.measurable_outcome _)).compl
  · intro w z _
    simp only [mem_ofPred_eq, (m.sameEnd_galilean _ z w).outcome]
  intro e j
  rw [← ae_iff]
  cases s with
  | future => exact joint_future_allowed hn hd hm ht e j
  | past =>
    have hrev := (m.transform_reverse (.joint e j)).ae_vol_iff.mp
      (joint_future_allowed hn hd hm ht e (-j))
    filter_upwards [hrev] with z hz
    rwa [(m.sameEnd_reversePhase .future z).outcome] at hz

private theorem ordinary_ends {s : Side} {z : Phase (Fin n) d}
    (hc : m.Classified s z) (ha : m.outcome s z ∈ allowed n d) (hn : n ≤ 5) :
    (m.vf d).life s z = ⊤ ∧ (n ≤ 4 → m.Normal s z) := by
  rcases hc with h | h | h
  · exact ⟨h.2.1, fun _ => h⟩
  · refine ⟨h.2.1, fun h4 => False.elim ?_⟩
    rw [h.outcome] at ha
    have : m.lowerPower s z ∈ superInterval n d := ha.1
    rw [superInterval, ite_eq_left (show n < 5 by omega)] at this
    exact this
  · rw [h.outcome] at ha
    have : m.lowerPower s z ∈ explInterval n d := ha.1
    rw [explInterval, ite_eq_left (show n < 6 by omega)] at this
    exact False.elim this

/-- Upper bounds for the support theorem, and exclusions in the particle number thresholds. -/
public theorem exclusions : Exclusions := by
  intro n d m l hn hd hm ht hl
  have := Fin.nontrivial_iff_two_le.mpr hn
  have hv := endsVolume (by rwa [Fintype.card_fin]) hd hm hl
  have hc : ∀ᵐ z ∂m.vol l, ∀ s, m.Classified s z := by
    filter_upwards [m.ae_mem_locus l, hv.ae_not_collision] with z hz h s
    exact (hm.alternatives hz.2 s).imp_right fun h' =>
      h'.imp_right (·.resolve_right (h s))
  have ha : ∀ᵐ z ∂m.vol l, ∀ s, m.outcome s z ∈ allowed n d := by
    filter_upwards [ae_allowed hd hm ht hv .past,
      ae_allowed hd hm ht hv .future] with z hp hf s
    cases s <;> assumption
  refine ⟨hc, ha.mono fun _ h => ⟨h _, h _⟩, fun hn => ?_, fun hn => ?_⟩
  · exact (hc.and ha).mono fun _ h s => (ordinary_ends (h.1 s) (h.2 s) hn).1
  · exact (hc.and ha).mono fun _ h s =>
      (ordinary_ends (h.1 s) (h.2 s) (hn.trans (by decide))).2 hn

open Flux

open scoped FastNormed FastBox FastVolume in
/-- Nonvacuity, also for the angular-only measure in `Flux.highSpeeds`. -/
public theorem Flux.Centered.nonzero {ν : Measure (Phase (Fin n) d)} (h : Centered m ν)
    (hm : m.Pos) (hn : 3 ≤ n) (hd : d = 2 ∨ d = 3) : ν ≠ 0 := by
  rw [← Fintype.card_fin n] at hn
  have ne (l : Level d) : m.vol l ≠ 0 := by
    intro h
    have := (endsVolume (by omega) hd hm (m.admissible_of_three_le l hn)).pos_normal
    rw [h, Measure.coe_zero, Pi.zero_apply] at this
    exact this.false
  cases h with
  | phase | energy | joint => exact ne _
  | angularMomentum J =>
    have : NeZero (m.vol (.joint 0 J)) := ⟨ne _⟩
    obtain ⟨z, ⟨hr, he⟩, hz⟩ := (m.ae_mem_locus (.joint 0 J)).exists
    rw [← Measure.measure_univ_ne_zero, angular, Measure.smul_apply, Measure.restrict_apply_univ]
    refine mul_ne_zero (hm.scaling_pos d).ne' (fiberVol_pos ?_ (isOpen_ordinary.mem_nhds hz)).ne'
    let p : ((V d × V d) × ℝ × Biv d) →L[ℝ] _ :=
      (ContinuousLinearMap.id ℝ _).prodMap (.snd ℝ _ _)
    have hp : Function.Surjective p := fun ⟨x, j⟩ => ⟨(x, 0, j), rfl⟩
    exact ⟨regularSet_comp (f := m.trunk) (regularSet_of_linear hp) hr, congrArg p he⟩

end OAI.MathematicalPhysics.NewtonianGravity.One
