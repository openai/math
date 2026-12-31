module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.CapacityGoal
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.BarRank
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Detection
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Music.Probes

/-!
# Capacity by quadratic versus linear rank
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Studio DuoLight Real

private lemma threshold {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K] {E : Point} {p : ℕ} [Fact p.Prime]
    {F : Fabric E.R (Paint K)}
    (s : Scene p F) (B w : ℝ) :
    ∃ C, 0 < C ∧ B ≤ C ∧ ∀ {t} (_ht : 0 ≤ t) {T : Tile},
      C*(t+1) ≤ 4 * (fine T).w * p →
      w ≤ T.w ∧ t ≤ (fine T).w ∧ s.duration t ≤ (fine T).w := by
  obtain ⟨A,h₁,h₂,h₃,h₄⟩ :
      ∃ A : ℝ, 1 ≤ A ∧ w ≤ A ∧ exp s.h ≤ A ∧ s.fee ≤ A :=
    ⟨max (max 1 w) (max (exp s.h) s.fee),
      le_max_of_le_left (le_max_left ..),
      le_max_of_le_left (le_max_right ..),
      le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hA : 0 < A := zero_lt_one.trans_le h₁
  refine ⟨max B (4*A*p),by positivity,le_max_left ..,?_⟩
  intro t ht T bound
  have le : A*t + A ≤ (fine T).w := by
    apply le_of_mul_le_mul_right _ hp
    have H := (mul_le_mul_of_nonneg_right (le_max_right B _) (by positivity)).trans bound
    linarith only [H]
  refine ⟨h₂.trans ?_, le_trans ?_ le, le_trans ?_ le⟩
  · change A*t+A ≤ T.w/4 at le
    linarith only [mul_nonneg hA.le ht, le, T.pos]
  · linarith only [mul_le_mul_of_nonneg_right h₁ ht,hA]
  · rw [Scene.duration,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_right h₃ ht) h₄

theorem capacityGoal : CapacityGoal := by
  intro K _ _ _ _ _ E p _ F s back m
  obtain ⟨J,w,-,-,detect⟩ := m.detection back
  obtain ⟨C,hC,hB,width⟩ := threshold s (256*J*p) w
  refine ⟨C,hC,?_⟩
  intro e he L r v g hue d hd t ht f hq cyclo z id sub i lock c lift j n cost hN
  have finite : E.length (s.V e d t) ≠ ⊤ := by
    have h := (back.trackX he hd).finite 0 ht
    rwa [map_zero,sub_zero] at h
  -- Choose the matched tiles.
  have hp := (Fact.out : p.Prime).pos
  have hk : 0 < p^i.natAbs * p^n := by positivity
  obtain ⟨T,-,cut,wid,room⟩ := tiles hk (pow_pos hp j) hp 0
  rw [Nat.cast_pow] at wid room
  obtain ⟨wide,sx,sy⟩ := width ht (cost.trans_eq wid.symm)
  -- Trap bar rank between the two bounds; cancel.
  have up := m.upper back detect he hd hue wide ht id
  have low := lower finite hq cyclo id lock
    (m.probe he d ht hk sx sy wid.le room id sub) le_rfl hN lift
  have bal := balance (pow_pos hp n) cut up low (E.rk_nonneg _)
  rw [Nat.cast_pow,Nat.cast_pow,← pow_add] at bal
  exact bal.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity)) (E.rk_nonneg _))

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
