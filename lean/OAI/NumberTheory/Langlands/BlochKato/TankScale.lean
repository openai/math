module

public import OAI.NumberTheory.Langlands.BlochKato.Hydrated
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rescale
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryRescale
import OAI.NumberTheory.Langlands.BlochKato.SR.Lower

/-!
# Changing units in fleets
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato

open _root_.MeasureTheory Filter Lab SR

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (c : PosReal)

namespace SR.Fleet

open Analysis.Langlands Geometry.Langlands

variable {M : Age.Score G} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {lab : Ω → TimeGroup G}
  {X : Type} [PseudoMetricSpace X] (F : Fleet M μ lab X)

@[instance_reducible]
noncomputable def rescale : Fleet M μ lab X where
  I := F.I
  U := F.U
  B i := (F.B i).rescale c
  path := F.path.stagesRescale (fun _ => c)

variable {F}

theorem Ready.rescale {d a χ} (h : F.Ready d a χ) :
    (F.rescale c).Ready d (c * a) ((c : ℝ)^2 * χ) where
  law i := (h.law i).rescale c
  scale i := by
    change F.path.scale i / c = _
    rw [h.scale, mul_inv_rev, div_eq_mul_inv]
  grades := by
    obtain ⟨ch, cv, hg⟩ := h.grades
    exact ⟨ch,cv,hg.stagesRescale (fun _ => c)⟩
  intercept := h.intercept.const_mul (sq_nonneg _)

theorem Sees.rescale {f D} (h : F.Sees f D) :
    (F.rescale c).Sees f (fun x y ω => (c : ℝ)^2 * D x y ω) := by
  intro x y
  convert! (h x y).smul ((c : ℝ)^2) using 1
  funext i ω
  rw [Rescaled.dist_eq, mul_pow]
  rfl

theorem Swims.rescale {f N ε χ j} (h : F.Swims f N ε χ j) :
    (F.rescale c).Swims f (fun ω => (c : ℝ)^2 * N ω)
      ((c : ℝ)^2 * ε) ((c : ℝ)^2 * χ)
      (fun x y ω => (c : ℝ)^2 * j x y ω) := by
  obtain ⟨m,a,earn,lower,bound,w⟩ := h
  have cp := pow_pos c.property 2
  refine ⟨fun i ω => ⟨m i ω⟩, fun i => (c : ℝ)^2 * a i, earn.mono ?_,
    lower.const_mul cp.le, ?_, ?_⟩
  · intro i hi
    change ((F.B i).rescale c).Earn _ _ (_ - ((F.B i).rescale c).deduction ..)
    rw [Mint.earn_rescale, Mint.deduction_rescale, ← mul_sub, mul_div_cancel_left₀ _ cp.ne']
    exact hi
  · intro δ hδ
    filter_upwards [bound _ (div_pos hδ cp)] with i hi
    filter_upwards [hi] with ω hω
    rw [Rescaled.dist_eq, mul_pow, ← mul_sub, abs_mul, abs_of_pos cp]
    apply le_trans (mul_le_mul_of_nonneg_left hω cp.le)
    rw [← mul_assoc, mul_add, mul_div_cancel₀ _ cp.ne']
  · intro x y
    convert! (w x y).smul ((c : ℝ)^2) using 1
    exact funext fun i => funext fun ω => (F.B i).inc_rescale c _ _ _ ω

end SR.Fleet

namespace Engine

variable {B : Surface G} {A : Lab finiteKit} {E : Engine B} {P : Plan E.remote A}

theorem Tank.rescale {a F} (h : E.Tank P a F) :
    E.Tank P (c * a) (F.rescale c) where
  ready := by
    rw [mul_pow, mul_assoc]
    exact h.ready.rescale c
  sees hf := by
    simp only [mul_assoc, mul_pow]
    simpa only [mul_pow] using Fleet.Sees.rescale c (h.sees hf)
  swims hf _ hσ honly hw := by
    simp only [mul_pow, mul_assoc]
    simpa only [mul_zero] using Fleet.Swims.rescale c (h.swims hf hσ honly hw)

theorem hydrated_of_tanks
    (h : ∀ {A} (P : Plan E.remote A), P.Valid → P.rel = 0 → ∃ F, E.Tank P 1 F) :
    E.Hydrated := by
  intro A P hv hz c cp
  obtain ⟨F,hF⟩ := h P hv hz
  exact ⟨_, (mul_one c ▸ hF.rescale ⟨c,cp⟩)⟩

end Engine
end OAI.NumberTheory.Langlands.BlochKato
