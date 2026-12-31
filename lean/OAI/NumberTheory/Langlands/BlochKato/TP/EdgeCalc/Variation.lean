module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Optic
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Flutter
import OAI.NumberTheory.Langlands.BlochKato.TP.GentleOps
import OAI.NumberTheory.Langlands.BlochKato.TP.Drop

/-!
# Variation and finiteness on full tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open scoped NNReal

open _root_.MeasureTheory TimeGroup ArithmeticIntersections FundamentalCurve
open scoped ENNReal

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [T2Space K]

private lemma tame_drop {q : LieQuotient K} {A H L : ℝ} {F : Profile K} (h : Bound q A H L F) :
    Tame A (2*A*H) L (drop q F) := by
  let p := TimeGroup.map q.proj
  have hd := h.onLevel
  have eq x : (drop q F).signal (p x) = F.signal x := by
    rw [Profile.signal_apply, Profile.signal_apply, hd.drop_apply]; rfl
  have hp : Function.Surjective p := by
    rintro ⟨s,y⟩
    obtain ⟨x,rfl⟩ := q.proj_surjective y
    exact ⟨(s,x),rfl⟩
  have hs := h.signal
  constructor
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    rw [hd.drop_apply]
    exact h.region x
  · rw [hd.mass_drop]
    exact bound_mass h
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    rw [eq, abs_of_nonneg (F.signal.nonneg _)]
    exact hs.height _
  · intro w y
    obtain ⟨x,rfl⟩ := hp y
    obtain ⟨z,rfl⟩ := hp w
    rw [← map_mul, eq, eq]
    apply le_mul_radial hs.height_nonneg
    · exact abs_sub_le_iff.mpr
        ⟨(sub_le_self _ (F.signal.nonneg _)).trans (hs.height _),
         (sub_le_self _ (F.signal.nonneg _)).trans (hs.height _)⟩
    rintro r ⟨ht,X,hx,he⟩
    apply (hs.lip x z X he.symm).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (add_le_add ht hx) (Real.exp_pos _).le).trans_eq (by ring))
      hs.height_nonneg

end

variable [WaveTheory.{0}] [HavePureJump] [HaveTails]
variable [HaveWave] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

private lemma cost (q : LieQuotient T.K) {A H L : ℝ}
    (ha : 1 ≤ A) (hh : 0 ≤ H) (hl : 1 ≤ L) :
    (∀ F : Profile T.K, Bound q A H L F → light T F ≠ ∞) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : Profile T.K, Bound q A H L F → Bound q A H L G → F ≤ G →
      |(light T G).toReal - (light T F).toReal| + (G.moment - F.moment) ≤
        C * (G.mass - F.mass) := by
  have he : HasJumpFormula (modeEnergy (T.motion q).retainedᶜ (T.motion q).law)
      (Wave.omega q.G) :=
    (Tower.motion_wave q).cost.pureJump (HavePureJump.level (Tower.Valid.level q))
  have ht : LogTail (Wave.omega q.G) := by
    rw [← (Tower.push q).omega_eq]; exact Wave.Tails.bound q
  have : 0 < A := zero_lt_one.trans_le ha
  obtain ⟨fin,C,hc,est⟩ := tame_cost he ht ha (B := 2*A*H) (by positivity) hl
  refine ⟨fun F hf ↦ ?_, C, hc, fun F G hf hg h ↦ ?_⟩
  · rw [light_level T _ hf.onLevel.drop_apply]
    exact fin _ (tame_drop hf)
  · rw [light_level T _ hf.onLevel.drop_apply, light_level T _ hg.onLevel.drop_apply]
    simpa only [hf.onLevel.mass_drop, hg.onLevel.mass_drop, hf.onLevel.moment_drop,
      hg.onLevel.moment_drop] using
      est _ _ (tame_drop hf) (tame_drop hg) ((hf.onLevel.drop_le_drop hg.onLevel).mpr h)

lemma light_finite {F : Profile T.K} (h : Gentle F) : light T F ≠ ∞ := by
  obtain ⟨q,A,H,L,h⟩ := h
  exact (cost T q h.one_le h.height_nonneg h.one_le_lip).1 F h

lemma light_variation (q : LieQuotient T.K) (A H L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : Profile T.K, Bound q A H L F → Bound q A H L G → F ≤ G →
      |(light T G).toReal - (light T F).toReal| + (G.moment - F.moment) ≤
        C * (G.mass - F.mass) := by
  by_cases h : ∃ F, Bound q A H L F
  · obtain ⟨F,h⟩ := h
    exact (cost T q h.one_le h.height_nonneg h.one_le_lip).2
  · exact ⟨0,le_rfl,fun F _ hf ↦ (h ⟨F,hf⟩).elim⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc
