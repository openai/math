module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudePrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Beam.BeamGlow

/-!
# Active clips with side symbol are raw
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Amplitude

open Set Real Filter MeasureTheory Measurements Beam Cuts Epoch Lineup
open scoped Topology


variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {X D : Type} [Finite X] [Finite D]
variable {N : Type} [Nontrivial N] [VerticalSystem] [TestAPI] [Pricing] [Nonempty X]
variable (b : Beam p X D) (e : Epoch p N)
local notation "basic" => log (Nat.card X)
local notation "side" => log (Nat.card D)

lemma tame {x : Mode} (hx : x.Ok) :
    e.Tame (fun _ => 1) (b.clip e x) where
  mosaic := by
    apply Eventually.filter_mono haze_free
    filter_upwards [b.mosaic e hx.1 hx.2.1,reach_top.eventually (eventually_ge_atTop x.n)]
      with s hs k
    apply hs.sup
    have h : Patchwork.Mosaic (e.guard s) ((e.c s).D.record (e.ap.atTime 0 x.n) (id (α := D))) :=
      Cuts.mosaic_record _ <| le_sup_right.trans ((Cuts.mono_fire _ _ (hx.1.trans hx.2.2) k).trans le_sup_left)
    have h := h.pull b.side
    rw [Scene.pull_record] at h
    exact h
  self := by simpa [Beam.energy,warmth] using b.curve e hx hx
  origin := by
    have z := ok_mode le_rfl le_rfl
    rw [blank_eq,← b.zero e,sound_eq]
    exact ⟨_,b.curve e z hx, by convert b.curve e hx z using 1; unfold Beam.energy warmth; ring⟩

lemma finish {x : Mode} (hx : x.Ok) :
    End (fun _ => 1) (b.clip e x)
      (fun s => cost b.t.a b.t.b basic side b.weight (b.t.crest.σ s) x) :=
  ⟨tame b e hx,price b e hx⟩

end Amplitude
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
