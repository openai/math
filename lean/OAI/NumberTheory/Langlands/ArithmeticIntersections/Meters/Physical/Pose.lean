module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Button
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.Reel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical

/-!
# Physical samples
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Lab _root_.Filter Measurements Selection Lantern Stack _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Photo Epoch Digit Drawer
open scoped SG _root_.Topology NNReal
open BX

namespace Physical

variable {T : PlaceTower} {p : Nat.Primes} {A B : Lab finiteKit}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable [VerticalSystem]

def pose (i : Name p) : Reel p i.D.lab :=
  fun j s => Button.press i.ok 1 (red s) j.m i.U j.ear.r

variable {D : ALab finiteKit} {U : DShell p D}
variable (u : Basis) [PeriodAPI] [PacketAPI] [Digit.RowAPI]

lemma pose_bright (i : Name p) (j) : Bright (pose i j) :=
  fun _ => Button.tame (mul_nonneg (by positivity) (red_pos _).le)

lemma pose_filed (i : Name p) (w) :
    (Reel.photo u w (pose i)).Filed :=
  ⟨fun m _ s a => echo _ (Button.press i.ok 1 (red s) m i.U a.r),
    fun _ _ _ => Button.written.echo _,fun _ _ => rfl⟩

lemma pose_raw [PPower p D] (hu : IsShell U) :
    ∀ᶠ j in sky u.U p, ∀ s,
      Button.Raw 1 (red s) j.m U (pose ⟨D,U⟩ j s) := by
  obtain ⟨a,_,h⟩ := hu.bounded
  filter_upwards [(sky_M u.U p).eventually (eventually_ge_atTop (-a))] with j hj s
  exact Button.on (ok := (Name.mk D U).ok) ⟨inferInstance,hu⟩ hu
    (Button.stable hu h (by linarith))


lemma pose_travel (i : Name p) (z : ℝ) :
    Reel.Travel (sky u.U p) (pose i) (Reel.fever _ _ z)
      (samples.sq i - 2*z*samples.lon i + z^2 * rate i.D.lab) := by
  have hz : ∀ᶠ j in sky u.U p, 0 ≤ (j.m:ℝ)+z :=
    ((sky_M u.U p).eventually (eventually_ge_atTop (-z))).mono fun _ h => by linarith
  unfold Reel.Travel Reel.fever
  by_cases h : i.ok
  · let := h.1
    filter_upwards [hz,pose_raw u h.2] with j hj kj s
    refine ⟨_,?_, (kj s).trace.spread zero_lt_one (red_pos _) (Button.trace_heat zero_lt_one (red_pos _) hj)⟩
    rintro rfl
    simp [mass_physical, samples, h, rate]
  filter_upwards [hz] with j hj s
  rw [pose, Button.off h]
  have hm : 0 ≤ j.m * red s := mul_nonneg (by positivity) (red_pos _).le
  refine ⟨_,?_,heat_letter_curve _ i.D.lab hm (reds_nonneg hj s),?_⟩
  · rintro rfl
    simp only [reds,samples,rate,h,ite_false,red_none]
    ring
  rw [sub_sq_comm]
  exact heat_letter_curve _ i.D.lab (reds_nonneg hj s) hm

end Physical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
