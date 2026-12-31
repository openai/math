module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.EtchHeat
public import OAI.NumberTheory.Langlands.Digit.MovesBound

/-!
# Moderate raw energy for digit packet streams
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Filter Cuts Digit Real
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {N : Type} [Nontrivial N] [VerticalSystem] [PacketAPI] [PeriodAPI]

local notation "g" => physical p D

namespace Epoch

variable (r : Epoch p N)

private lemma price {x y : ℕ → DigitPacket p D} {B}
    (hx : ∀ s, (x s).Valid) (hy : ∀ s, (y s).Valid)
    (mx : ∀ s, (g).Window 0 B (x s).lattice)
    (my : ∀ s, (g).Window 0 B (y s).lattice)
    {v} (he : Tendsto (fun s => (g).dSq (x s).lattice (y s).lattice) haze.f (𝓝 v)) :
    r.Curve (fun _ => 1) (r.sketch x) (r.sketch y) v := by
  have h := fun s => packet_slip (r.c s) r.ap (hx s) (hy s) (mx s) (my s)
  have a := fun s => packet_paid (r.c s) r.ap (hx s) (mx s)
  have b := fun s => packet_paid (r.c s) r.ap (hy s) (my s)
  refine ⟨fun s _ hH => (h s).link (a s) (b s) hH.le, fun J hJ => ?_⟩
  choose w hw hd using fun s => h s (height J s) (mul_pos (scale_pos _) hJ).le
  have hH : Tendsto (height J) atTop atTop := scale_top.atTop_mul_const hJ
  exact (dip_limit (hH.mono_left haze_free) he (.of_forall hd)).congr fun s => by
    rw [div_one,bill,sketch,sketch,hw,castReal (hd s).finite,EReal.toReal_coe,(a s).real,(b s).real]

theorem moderate (A : ℝ) : ∃ C, ∀ x : ℕ → DigitPacket p D,
    (∀ s, (x s).Valid) → (∀ s, (g).Window 0 A (x s).lattice) →
    (∀ᶠ s in atTop, Braced (x s) (reach s)) →
    r.Tame (fun _ => 1) (r.sketch x) ∧ ∃ v ≤ C,
      r.Curve (fun _ => 1) (r.sketch x) r.blank v ∧ r.Curve (fun _ => 1) r.blank (r.sketch x) v := by
  obtain ⟨y,hy,e⟩ := (r.blank_etch (D := D)).sketch
  obtain ⟨E,_,ey⟩ := hy.window
  let B := max (max A E) 0
  let C := (2*(B-0))^2 * (g).mass
  refine ⟨C,fun x hx ex hk => ?_⟩
  have mx s := (ex s).mono le_rfl (show A ≤ B from le_max_of_le_left (le_max_left ..))
  have my s := (ey s).mono le_rfl (show E ≤ B from le_max_of_le_left (le_max_right ..))
  let f s := (g).dSq (x s).lattice (y s).lattice
  obtain ⟨v,hv,h⟩ : ∃ v ∈ Set.Icc 0 C, Tendsto f haze.f (𝓝 v) :=
    isCompact_iff_ultrafilter_le_nhds.mp isCompact_Icc (f := haze.ultra.map f)
      (le_principal_iff.mpr (show ∀ᶠ s in haze.f, f s ∈ Set.Icc 0 C from .of_forall fun s =>
        ⟨(g).dSq_nonneg (mx s).valid (my s).valid,
          (mx s).dSq_mass_bound (my s) (le_max_right ..)⟩))
  have a := price r hx hy.valid mx my h
  have b := price r hy.valid hx my mx (h.congr fun s => (g).dSq_comm _ _)
  rw [← e] at a b
  refine ⟨{ origin := ⟨v,b,a⟩, mosaic := ?_, self := ?_ },v,hv.2,a,b⟩
  · exact (hk.filter_mono haze_free).mono fun s k => r.mosaic_sketch s (hx s) k
  · exact price r hx hx ex ex (tendsto_const_nhds.congr fun s => ((g).dSq_self (ex s).valid).symm)

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
