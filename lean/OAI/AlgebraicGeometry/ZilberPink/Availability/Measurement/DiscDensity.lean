module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.LowEnergy
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Parameters
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatHomogeneousFieldsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-! Tightness of the low-edge disk and DiskErrorBound at half radius. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability.LowEnergy

open Grid OAI.NumberTheory.Transcendence PeriodBounds OAI.NumberTheory.Transcendence.Schanuel.CAT
open Metric Vec

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.WireModerateLaw.holds OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Density.holds
  OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskErrorBound.holds OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds

section

variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {g : ℂ → Matrix ι ι ℂ} {p : ι → ℤ} {L : ℝ}

open scoped Matrix.Norms.Frobenius in
private lemma Frame.cont (h : Frame g p L) {z} (hz : ‖z‖ ≤ 1) :
    ContinuousAt g z := (h.hol hz).continuousAt

open scoped Matrix.Norms.Elementwise
-- cf. PeriodBounds.FlagInterpolation.TransverseCharts.Screen, close_wire
lemma tight (h : Frame g p L) {x : ComplexState A t ι} (hx : x.Localized) :
    ∃ b, ∀ z : ℂ, ‖z‖ ≤ 1 → (x.wire (g z)).Close b 1 := by
  have u z (hz : z ∈ closedBall (0:ℂ) 1) : ‖z‖ ≤ 1 := by simpa using hz
  have c : ContinuousOn g (closedBall 0 1) :=
    fun z hz => (h.cont (u z hz)).continuousWithinAt

  have d : ContinuousOn (fun z => (g z)⁻¹) (closedBall 0 1) :=
    fun z hz => (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (h.det (u z hz)))).comp_continuousWithinAt (c z hz)
  obtain ⟨K,w⟩ := (isCompact_closedBall _ _).bddAbove_image (c.norm.sup d.norm)
  obtain ⟨a,r⟩ := hx
  obtain ⟨b,t⟩ := StateSpace.wire_close (ι := ι) t.width a K
  refine ⟨b,fun z hz => t le_rfl r ?_⟩
  have y : max ‖g z‖ ‖(g z)⁻¹‖ ≤ Real.exp K :=
    (w ⟨z,by simpa using hz,rfl⟩).trans (by linarith [Real.add_one_le_exp K])
  rw [max_self,mul_one]
  rw [max_le_iff] at y
  exact ⟨h.det hz,fun i j => (g z).norm_entry_le_entrywise_sup_norm |>.trans y.1,
    fun i j => Matrix.norm_entry_le_entrywise_sup_norm _ |>.trans y.2⟩

end

lemma threshold :
    ∃ d : ℕ, ∀ {e : Engine} {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]
      {k c : ℝ} {g : ℂ → Matrix ι ι ℂ} {p : ι → ℤ}
      {f : ι → ComplexState e.arena t Unit},
    d ≤ k → (Fintype.card ι : ℝ) ≤ k → 1 ≤ c → c ≤ k →
    Frame g p ((k^12)⁻¹) → LowEnergyBounds f p k 50 (Real.exp (c*k)) →
    (StateSpace.cfamily f).Localized →
    ∃ u : C(Circle, ComplexState e.arena t ι), (∀ z : Circle, u z = shot f g z) ∧
      (∃ b S, ∀ z, (u z).Close b S) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → dist (fill u z) (shot f g z) ≤ 1 := by
  obtain ⟨n,s⟩ := splash
  refine ⟨n+6000, ?_⟩
  intro e t ι _ _ k c g p f dk card one ck h m loc
  push_cast at dk
  have lo : (6000:ℝ) ≤ k := by linarith
  have big : 2 ≤ k := by linarith
  have kp : 1 ≤ k := by linarith
  obtain ⟨u,y,w⟩ := s (show Real.log 4 < c*k by
    nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]) h m
  obtain ⟨b,r⟩ := tight h loc

  refine ⟨u,fun z => (y z).symm,⟨b,1,fun z => by rw [← y]; exact r _ (by simp)⟩, ?_⟩
  intro z hz
  rw [dist_comm]
  refine (w z hz).trans ?_
  rw [← div_eq_mul_inv,div_le_one (by positivity)]
  have bump (m : ℕ) : 1 + k^m ≤ k^(m+1) := by
    rw [pow_succ]; nlinarith [one_le_pow₀ kp (n := m)]
  have b₁ : Real.log 2 + c*k ≤ k^3 :=
    (add_le_add (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
      (show c*k ≤ k^2 by rw [sq]; gcongr)).trans (bump 2)
  have b₂ : Real.pi ≤ k := by linarith [Real.pi_le_four]
  have b₃ : tag ι ≤ k^3 := by
    unfold tag
    rw [add_comm]; apply le_trans _ (bump 2); gcongr
  have b₄ : k + 2*50^2 ≤ k^2 := by nlinarith
  have : 0 ≤ tag ι := by unfold tag; positivity
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
   _ ≤ k * (1 + k^3 * k * k^3 * k^2) := by
     gcongr; linarith
   _ = k * (1+k^9) := by ring
   _ ≤ k * k^10 := by gcongr; exact bump 9
   _ ≤ k^12 := by rw [← pow_succ']; gcongr; decide

end OAI.AlgebraicGeometry.ZilberPink.Availability.LowEnergy
