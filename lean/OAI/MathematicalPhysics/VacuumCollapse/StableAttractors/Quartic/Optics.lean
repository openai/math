module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Correction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.RadAPI
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl.Cap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.BandImpl.Kernel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- end internal

/-!
# API: flat optics ([V] K3)

See `Flat` and `Correction` for definitions.

* `ErrorData.correct` solves for the Green correction to a conic
  field; controls bands and caps.
* Namespace `HyperBand`: rules for spatial Fourier support on hyper-fields.
* `RadAPI` (reexported) includes the radiation rule for homogeneous solutions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic

set_option autoImplicit false
public section
noncomputable section

open Corner
open BandImpl -- internal

variable {S : Set ℝ} {d : X 3} {b k : ℝ} {u v f : ℋ W}

/-- Correction of a rapid error by the outgoing inverse.
See specifications in the imported file. Direction membership is natural
in the intended usage but not needed. -/
theorem ErrorData.correct {G : Gauge} (h : ErrorData G S d b k u f)
    (hS : IsOpen S) (_hd : d ∈ shell 3) (hb : 0 ≤ b) (hb' : b < 1 / 8) :
    ∃ a : ℋ (ℝ × Pt → ℂ), Correction G S d b k u f a := /-impl-/
  BandImpl.correct h hS hb (hb'.trans (by norm_num))

namespace HyperBand

theorem zero : HyperBand S d b k (fun _ => 0) := /-impl-/
  fun _ _ => .all band_zero

theorem time (a : ℋ (ℝ → ℂ)) (ha : Ev (COn ⊤ a S)) :
    HyperBand S d b 0 (fun x => a (x 0)) := /-impl-/ by
  intro r hr
  simp only [abs_zero, zero_mul] at hr
  evt [ha] with ha
  rw [neg_zero, zero_smul]
  exact band_mono (band_time a ha) hr.le

theorem const (a : ℋ ℂ) : HyperBand S d b 0 (fun _ => a) := /-impl-/
  time (fun _ => a) (.all (fun _ _ => .const _))

theorem coord (i : Fin 4) : HyperBand S d b 0 (fun x => (x i : ℂ)) := /-impl-/ by
  intro r hr
  simp only [abs_zero, zero_mul] at hr
  evt []
  rw [neg_zero, zero_smul]
  exact band_mono (band_coord i) hr.le

theorem congr (hu : HyperBand S d b k u) (hS : IsOpen S)
    (h : Ev (Set.EqOn u v (cyl S))) : HyperBand S d b k v := /-impl-/ by
  intro r hr
  evt [hu r hr, h] with hu h
  exact band_congr hu hS h

theorem add (hu : HyperBand S d b k u) (hv : HyperBand S d b k v) :
    HyperBand S d b k (u + v) := /-impl-/ by
  intro r hr
  evt [hu r hr, hv r hr] with hu hv
  exact band_add hu hv

theorem neg (hu : HyperBand S d b k u) : HyperBand S d b k (-u) := /-impl-/ by
  intro r hr
  evt [hu r hr] with hu
  exact band_neg hu

/-- Multiplication adds widths; the result fits the prescribed width when
`b = 0` or there is no cancellation of harmonic. (Openness and nonnegativity
are natural for the API but not needed here.) -/
theorem mul {l : ℝ} (hu : HyperBand S d b k u) (hv : HyperBand S d b l v)
    (_hS : IsOpen S) (_hb : 0 ≤ b) (hs : b = 0 ∨ 0 ≤ k * l) :
    HyperBand S d b (k + l) (u * v) := /-impl-/ by
  intro r hr
  have sum : |k + l| * b = |k| * b + |l| * b := by
    rcases hs with e | h
    · simp [e]
    · rw [(abs_add_eq_add_abs_iff k l).mpr (mul_nonneg_iff.mp h), add_mul]
  rw [sum, ← lt_sub_iff_add_lt] at hr
  obtain ⟨s, h₁, h₂⟩ := exists_between hr
  evt [hu s h₁, hv (r - s) (lt_sub_comm.mp h₂)] with hu hv
  rw [neg_add, add_smul]
  simpa only [add_sub_cancel] using band_mul hu hv

theorem pd (hu : HyperBand S d b k u) (i : Fin 4) : HyperBand S d b k (pd i u) := /-impl-/ by
  intro r hr
  evt [hu r hr] with hu
  exact band_pd hu i

end HyperBand

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic
