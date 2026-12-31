module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rubbing

/-!
# Etching heat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Digit Filter Measurements
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
local notation "g" => physical p D

namespace Epoch

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable (r : Epoch p N) [PacketAPI] [PeriodAPI]

lemma heat_etch {b : ℝ} (hb : 0 ≤ b) : r.Etch (r.heat b) ((g).delta b (g).std) := by
  let h : DigitPacket p D := ⟨0,b,[]⟩
  have hr : (r.heat b : r.Clip (fun _ => D)) = r.sketch (fun _ => h) := by
    funext s
    simp [heat,sketch,LocalScene.packet,h,Cuts.fire]
  rw [hr]
  refine r.etch ?_ ?_
  · have hl : h.lattice = (g).delta b (g).std := by
      simp only [DigitPacket.lattice,h,rows_nil]
      exact congrArg _ ((fPeriodic_std (p := p) (D := D)).eq_period 0).symm
    have hw := ((g).window_delta_std b).mono hb le_rfl
    refine ⟨fun s => ?_, ⟨_,hw,fun _ => hl.symm ▸ hw⟩, ?_⟩
    · exact ⟨hb,by simp [h],by simp [h],by simp [h],by simp [h]⟩
    · simp only [hl,(g).rank_self hw.valid]
      exact tendsto_const_nhds
  · filter_upwards [reach_top.eventually (eventually_ge_atTop b)] with s hs
    exact ⟨hs,by simp [h]⟩


lemma blank_etch : r.Etch r.blank (g).std := by
  rw [blank_eq, ← (g).delta_zero (g).std]
  exact r.heat_etch le_rfl

variable {r} {U V : DShell p D} {x y : r.Clip (fun _ => D)}

lemma Etch.tame (h : r.Etch x U) : r.Tame (fun _ => 1) x :=
  h.tame_of_blank (r.blank_etch)

lemma Rubbed.tame {t : ℝ} (h : r.Rubbed t x U) : r.Tame (fun _ => 1) x :=
  h.etch.tame

lemma Rubbed.curve {t : ℝ} (h : r.Rubbed t x U) (k : r.Rubbed t y V) :
    r.Curve (fun _ => 1) x y (Real.exp t ^ 2 * (g).dSq U V) := by
  rw [← dSq_rescale h.cert.choose_spec.1.stony.shell k.cert.choose_spec.1.stony.shell]
  exact h.etch.curve k.etch

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
