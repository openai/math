module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Anchor

/-!
# Vary the tame component
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

open scoped West

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L


variable (hp : p.val ≠ 2) (τ : Branch p)

def tame : (O p)ˣ →* Zˣ :=
  (Brand.turn τ).comp ((reduce p).comp gN)

include hp in
theorem tame_red {u v : (O p)ˣ} (h : redLabelOne p u = redLabelOne p v) :
    tame τ u = tame τ v := by
  suffices reduce p (gN u) = reduce p (gN v) from congrArg (Brand.turn τ) this
  apply reduce_eq hp
  have e := congrArg gN h
  rw [gN_redLabelOne,gN_redLabelOne] at e
  exact congrArg Units.val e

noncomputable def aim : Ch p :=
  ⟨{ toFun d := ((free_ref hp).lift d)⁻¹ * Duplex.plain (tame τ ((free_ref hp).lift d))
     map_one' := by simp
     map_mul' := by simp; intros; ac_rfl },
    fun d => by
      change ((free_ref hp).lift (star d))⁻¹ * _ = star (_ * _)
      simp [tame]⟩

theorem aim_value (u) :
    (aim hp τ).val (redLabelOne p u) =
      ((free_ref hp).lift (redLabelOne p u))⁻¹ * Duplex.plain (tame τ u) := by
  rw [← tame_red hp τ ((free_ref hp).red_lift (redLabelOne p u))]
  rfl

theorem aim_detect {d} (h : gN d = 1) (ne : d ≠ 1) : (aim hp τ).val d ≠ 1 := by
  have e : gN ((free_ref hp).lift d) = 1 := by
    rw [Duplex.norm_one, ← (free_ref hp).lift_star, ← map_mul, Duplex.norm_one.mp h,map_one]
  simpa [aim,tame,e] using (free_ref hp).injective.ne ne

theorem aim_on {b} (hb : Anchors p b) : On b (aim hp τ) :=
  ⟨aim_detect hp τ gN_gIU gIU_ne_one, aim_detect hp τ hb.norm hb.ne⟩

variable (χ : Ch p)

def changePart : (O p)ˣ →* (Gauss YZ)ˣ :=
  (gUnits C).comp ((χ / aim hp τ).val.comp (redLabelOne p))

/-- Change only the tame character, for the other components. -/
def part := trim (pearl p) (changePart hp τ χ) (by
  simp only [changePart, MonoidHom.comp_apply, redLabelOne_star, ch_star,gUnits_star]; intro; trivial)

theorem part_seed : Seed p (part hp τ χ) := by
  apply (pearl_seed p).trim
  exact continuous_of_discreteTopology (f := fun d => gUnits C ((χ / aim hp τ).val d))
    |>.comp (continuous_redLabelOne p)

theorem part_value (g) : (part hp τ χ).val g =
    (pearl p).val g * gMap C ((χ / aim hp τ).val (redLabelOne p (beta p g))).val := rfl

theorem part_aim : part hp τ (aim hp τ) = pearl p := by
  ext g : 2
  rw [part_value]
  simp

/-- Augmentation, killing both principal components. -/
def bow := (glide p).comp (map (constantCoeff : L →+* Z))

abbrev run := duo τ (part hp τ χ)
def close := (run hp τ χ).move bow

theorem bow_duo (T : Tint YZ) (g : Γ) :
    ((duo τ T).move bow).val g =
      algebraMap Z (O p) (constantCoeff (wind τ g)) * gMap (glide p) (T.val g) := by
  rw [Tint.move_val, duo, riff, Tint.tint_val, pushC_apply, Tint.move_val,
    map_mul, gMap_algebraMap]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [bow, glide]
  · have e (x : YZ) : bow (map (algebraMap Z L) x) = glide p x := by
      rw [bow, RingHom.comp_apply]
      apply congrArg (glide p)
      ext; simp
    ext <;> simp only [re_gMap, im_gMap, e]

theorem close_real : (close hp τ χ).val c = -(sign τ : O p) := by
  simp [close, run, bow_duo, (part_seed hp τ χ).real, wind_conj]

theorem glide_map (z : O p) : gMap (glide p) (gMap C z) = z := by
  ext <;> simp [glide]

theorem close_pos {g : Γ} (hg : g ∈ gSub) :
    (close hp τ χ).val g = (χ.val (betaMod p g)).val := by
  rw [close, run, bow_duo, wind_apply, gal_apply, char_constant, ← gN_beta p hg,
    part_value, pearl_val, blue_pos p hg, map_mul, map_mul, glide_map, glide_map,
    ← val_gUnits, (free_ref hp).glide_sail, ← redLabelOne_beta]
  have e (u : (O p)ˣ) :
      Duplex.plain (tame τ u) *
        (u⁻¹ * (u / (free_ref hp).lift (redLabelOne p u)) *
          (χ / aim hp τ).val (redLabelOne p u)) =
      χ.val (redLabelOne p u) := by
    change _ * (_ * (χ.val _ / (aim hp τ).val _)) = _
    rw [aim_value, div_eq_mul_inv u, ← mul_assoc u⁻¹, inv_mul_cancel, one_mul,
      ← mul_assoc, mul_comm (Duplex.plain _), mul_div_cancel]
  exact congrArg Units.val (e _)



include hp

theorem plus_unit : IsUnit (1 + gI : O p) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, gN_formula]
  simpa [one_add_one_eq_two] using (free_ref hp).two

theorem find_rotor : ∃ o, High p o ∧ betaMod p o.σ = gIU := by
  have hu : IsUnit (1 + gI : Gd p) := by simpa using (plus_unit hp).map (gRedOne p)
  let d := star hu.unit
  have e : star d / d = gIU := by
    rw [div_eq_iff_eq_mul]
    exact Units.ext (by simp [d, mul_add, ← sq, add_comm])
  obtain ⟨o,h,r⟩ := find_high_with (free_ref hp) d (by simpa [e])
  exact ⟨o,h,r.trans e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
