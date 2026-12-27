module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Duplex.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Light
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Generate

/-!
# A genuine anti axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes} (o : Gauge)

theorem βσ (h : o.loop ∈ gSub) :
    beta p o.σ = star (beta p o.loop) / beta p o.loop := by
  have f := beta_conjugate p c h
  rw [inv_qbarConj, skewU_conj] at f
  apply Eq.symm
  rw [div_eq_iff_eq_mul]
  apply Eq.symm
  conv_lhs => rw [← skewU_pos (σ_mem o) (beta p o.loop),
    ← beta_mul, Gauge.σ, inv_mul_cancel_right]
  exact f

variable (p)

def rise := (digit p (beta p o.σ)).im

theorem rise_of (h : o.loop ∈ gSub) :
    rise p o = -(2 * (digit p (beta p o.loop)).im) := by
  rw [rise, βσ o h, digit_div, QuadraticAlgebra.im_sub, digit_im]
  ring

def Axis : Prop := rise p o ≠ 0

variable {p o}

theorem Axis.ne (h : Axis p o) : beta p o.σ ≠ 1 :=
  fun e => h (by simp [rise,e])

theorem Axis.light (h : Axis p o) : Light (blue p) o := blue_light h.ne

variable (p o)

/-- Infinitesimal anti-direction: tilt on σ with no cyclotomic tilt. -/
def tilt := (amp p * rise p o) • (gDelta : O p)

local notation "Y" => algebraMap (Λ p) (Gauss (Λ p)) X

theorem jet_σ :
    Y^2 ∣ (sail p (beta p o.σ)).val - (1 + Y * gMap C (tilt p o)) := by
  have e : beta p o.σ * star (beta p o.σ) = 1 :=
    Units.ext (by
      change (beta p o.σ).val * star (beta p o.σ).val = _
      rw [← gN_in, ← val_gN,
        gN_beta p (σ_mem o), o.kills]
      simp)
  have d : digit p (star (beta p o.σ)) = -digit p (beta p o.σ) :=
    eq_neg_of_add_eq_zero_right (by rw [← digit_mul, e, digit_one])
  have he := sail_jet p (beta p o.σ)
  rw [sailHalf, sailHalf, d, smul_neg, star_neg, ← sub_eq_add_neg,
    ← smul_gDelta] at he
  exact he

variable {p o}

theorem Axis.tilt_ne (h : Axis p o) : tilt p o ≠ 0 :=
  smul_ne_zero (mul_ne_zero (amp_unit p).ne_zero h) gDelta_ne_zero

theorem find_axis (p : Primes) : ∃ o, Axis p o := by
  obtain ⟨N,hN,h⟩ := beta_power p
  obtain ⟨g,hg,e⟩ := h (enter p gI)
  refine ⟨⟨g⟩, ?_⟩
  rw [Axis,rise_of _ _ hg]
  simp [e, digit_pow, mult_ne, hN]

variable (p o)

structure High : Prop where
  un : IsUnit (rise p o)
  gate : IsUnit (factor (blue p) o)

variable {p o}

theorem High.axis (h : High p o) : Axis p o := h.un.ne_zero

theorem High.jet_unit (h : High p o) (hp : Free p) : IsUnit (tilt p o) := by
  rw [tilt, Algebra.smul_def]
  exact (((amp_unit p).mul h.un).map _).mul hp.delta

theorem find_high_with (hp : Free p) (d : GLabel p)
    (hu : IsUnit (1 - ((star d / d)⁻¹).val)) :
    ∃ o, High p o ∧ betaMod p o.σ = star d / d := by
  obtain ⟨g,hg,e⟩ := beta_onto hp.1 (enter p gI * hp.lift d)
  let o : Gauge := ⟨g⟩
  have e' : beta p o.loop = _ := e
  have f : redLabelOne p (beta p o.σ) = star d / d := by
    simp [βσ o hg, e', red_enter]
  refine ⟨o,⟨?_,?_⟩,by rw [← redLabelOne_beta,f]⟩
  · rw [rise_of p o hg, e', digit_mul, digit_enter, hp.digit_lift, add_zero]
    simpa using (hp.two.mul hp.mult_unit).neg

  · rw [factor, blue_pos p (σ_mem o),
      ← QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_gauss_padic_iff,
      map_sub, map_one, ← val_redLabelOne, map_inv, f]
    exact hu

theorem find_high (hp : Free p) : ∃ o, High p o := by
  let d : GLabel p := (delta_unit hp.1).unit
  have e : star d / d = -1 := by
    rw [div_eq_iff_eq_mul]
    simp
    exact Units.ext (by simp [d])
  obtain ⟨o,h,_⟩ := find_high_with hp d (by
    simpa [e, one_add_one_eq_two,map_ofNat] using hp.twoO.map (gRedOne p))
  exact ⟨o,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
