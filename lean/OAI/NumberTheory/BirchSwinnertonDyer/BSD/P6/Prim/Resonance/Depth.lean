module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Orbit.Sieve.Sieve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Origin

/-!
# The bottom Galois group; power classes and their actions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance

open Common Orbit.Sieve
open Nat (Primes)

open scoped West
local notation "Γ" => GalAbs ℚ

/-- Power classes at precision $p^n$ over L. -/
abbrev Skin (p : Primes) (n : ℕ) := M (rayField p) (p.val ^ n)

variable {p : Primes} {n : ℕ}
local notation "L" => rayField p
local notation "Q" => ZMod (p.val ^ n)
local notation "q" => (p.val ^ n : ℕ)
local notation "Δ" => GLabel p
local notation "X" => Skin p n
local notation "Z" => ℤ_[p]

/-! ## The bottom group over L -/

theorem beta_inverse {g : Γ} (hg : g ∈ gSub) :
    betaMod p g⁻¹ = (betaMod p g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← skewU_pos hg (betaMod p g⁻¹), ← betaMod_mul, mul_inv_cancel, betaMod_one]

/-- Absolute Galois group over L as a subgroup of the one over ℚ. -/
def depth (p : Primes) : Subgroup Γ where
  carrier := {g | g ∈ gSub ∧ betaMod p g = 1}
  one_mem' := ⟨gSub.one_mem, betaMod_one _⟩
  mul_mem' := by
    rintro g h ⟨hg, g1⟩ ⟨hh, h1⟩
    exact ⟨gSub.mul_mem hg hh, by rw [betaMod_mul, g1, h1, map_one, one_mul]⟩
  inv_mem' := by
    rintro g ⟨hg, g1⟩
    exact ⟨gSub.inv_mem hg, by rw [beta_inverse hg, g1, inv_one]⟩

instance : (depth p).Normal where
  conj_mem g hg h :=
    ⟨(gChar_eq_one _).mp (by simp [(gChar_eq_one _).mpr hg.1]),
      by rw [betaMod_conjugate _ _ hg.1, hg.2, map_one]⟩

theorem in_field {y : Qa} :
    y ∈ L ↔ ∀ g ∈ depth p, g y = y := by
  rw [mem_rayField]
  exact ⟨fun h g hg => h g hg.1 hg.2, fun h g hg h1 => h g ⟨hg, h1⟩⟩

theorem inertia_le_depth {r : Primes} (hr : r.val ≠ 2) (rp : r ≠ p) :
    (ratPlace r).inertia ≤ depth p := by
  have h := sound_ref r hr
  have nd : ¬ r.val ∣ p.val :=
    fun dv => rp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.prop p.prop).mp dv))
  exact fun g hg => ⟨inertia_mem h hg, betaMod_inertia h nd hg⟩

theorem depth_index (hp : p.val ≠ 2) :
    (depth p).index = Nat.card (GLabel p) * 2 := by
  have le : depth p ≤ gSub.toSubgroup := fun _ hg => hg.1
  rw [← Subgroup.relIndex_mul_index le, gSub_index]
  let f : gSub.toSubgroup →* GLabel p := {
    toFun g := betaMod p g
    map_one' := betaMod_one _
    map_mul' g h := (betaMod_mul ..).trans
      (congrArg _ (skewU_pos (g := g.val) g.property _))
  }
  have eq : (depth p).subgroupOf gSub.toSubgroup = f.ker :=
    Subgroup.ext fun g => ⟨fun h => h.2, fun h => ⟨g.property, h⟩⟩
  have s : Function.Surjective f := fun d => by
    obtain ⟨g, hg, h⟩ := ref_onto hp d
    exact ⟨⟨g, hg⟩, h⟩
  rw [Subgroup.relIndex, eq, Subgroup.index_ker, MonoidHom.range_eq_top.mpr s]
  simp

section

/-! ## Actions upstairs and downstairs -/

variable (hp : p.val ≠ 2)

/-- Element of L as scalar in ℚ-bar. -/
def value : Lˣ →* Qa := (L).val.toMonoidHom.comp (Units.coeHom _)

theorem value_ne (x : Lˣ) : value x ≠ 0 :=
  (map_ne_zero (L).val).mpr x.ne_zero

theorem value_injective : Function.Injective (value (p := p)) :=
  fun _ _ h => Units.ext (Subtype.ext h)

/-- Action of g over ℚ. -/
def rotate (g : Γ) : Lˣ →* Lˣ :=
  Units.map (rayGal p g).toRingHom.toMonoidHom

/-- Action of d over the Gaussian field. -/
def turn (d : Δ) : Lˣ →* Lˣ :=
  Units.map ((spin hp).symm d).toAlgHom.toMonoidHom

lemma rotate_value (g : Γ) (x : Lˣ) :
    value (rotate g x) = g (value x) :=
  val_rayGal p g x

lemma turn_beta {g : Γ} (hg : g ∈ gSub) (x : Lˣ) :
    turn hp (betaMod p g) x = rotate g x := by
  apply value_injective
  rw [rotate_value]
  exact val_spin_symm hp hg x

lemma rotate_turn (g : Γ) (d : Δ) (x : Lˣ) :
    rotate g (turn hp d x) = turn hp (skewU g d) (rotate g x) :=
  Units.ext (conjugate_spin hp g d x)

lemma rotate_depth (x : Lˣ) {g : Γ} (hg : g ∈ depth p) :
    g (value x) = value x := in_field.mp x.val.property g hg

/-- Applying $2-d-d^{-1}$ to L×. -/
def dif (d : Δ) (x : Lˣ) : Lˣ :=
  x ^ 2 / (turn hp d x * turn hp d⁻¹ x)

lemma rotate_dif (d : Δ) (hd : star d = d⁻¹) (g : Γ) (x : Lˣ) :
    rotate g (dif hp d x) = dif hp d (rotate g x) := by
  unfold dif
  rw [map_div, map_mul, rotate_turn, rotate_turn, map_inv, map_pow]
  by_cases hg : g ∈ gSub
  · rw [skewU_pos hg]
  · rw [skewU_neg hg, hd, inv_inv, mul_comm]

end

section

/-! ## Field actions on classes -/

/-- Action on power classes. -/
def wake (g : Γ) : X →+ X := carries q (rotate g)

/-- Conjugation on power classes. -/
abbrev flip : X →+ X := wake qbarConj

theorem wake_cl (g : Γ) (x : Lˣ) :
    wake g (cl q x) = cl q (rotate g x) := rfl

theorem flip_flip (x : X) : flip (flip x) = x := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [wake_cl, wake_cl]
  apply congrArg _
  apply value_injective
  rw [rotate_value, rotate_value, qbarConj_qbarConj]

variable (hp : p.val ≠ 2)

/-- Tame action on power classes. -/
abbrev sweep : Δ →* AddMonoid.End X := ride q (spin hp).symm

theorem sweep_cl (d : Δ) (x : Lˣ) :
    sweep hp d (cl q x) = cl q (turn hp d x) := rfl

lemma sweep_flip (d : Δ) (x : X) :
    sweep hp d (flip x) = flip (sweep hp (star d) x) := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [wake_cl, sweep_cl, sweep_cl, wake_cl, rotate_turn, skewU_conj, star_star]

lemma flip_sweep (d : Δ) (x : X) :
    flip (sweep hp d x) = sweep hp (star d) (flip x) := by rw [sweep_flip, star_star]

lemma wake_beta {g : Γ} (hg : g ∈ gSub) (x : X) :
    wake g x = sweep hp (betaMod p g) x := by
  obtain ⟨x, rfl⟩ := surj_cl _ x
  rw [wake_cl, sweep_cl, turn_beta hp hg]

/-- $(d-1)(d^{-1}-1)$ -/
abbrev notch (d : Δ) : AddMonoid.End X :=
  mask (sweep hp) d d⁻¹

lemma notch_apply (d : Δ) (x : X) :
    notch hp d x = x + x - (sweep hp d x + sweep hp d⁻¹ x) := by
  rw [mask_apply, delta_apply, delta_apply, map_sub, ← acts_mul, mul_inv_cancel, acts_one]
  abel

lemma notch_cl (d : Δ) (x : Lˣ) :
    notch hp d (cl q x) = cl q (dif hp d x) := by
  rw [notch_apply, sweep_cl, sweep_cl, dif, sq, div_eq_mul_inv, cl_mul, cl_mul, cl_inv,
    cl_mul, sub_eq_add_neg]

end

section

/-! ## p-adic scalar convenience -/

scoped instance : Module Z X := Module.compHom X (PadicInt.toZModPow n)

lemma volume_smul (z : Z) (x : X) :
    z • x = PadicInt.toZModPow n z • x := rfl

lemma volume_mem {H : AddSubgroup X} {x : X} (z : Z) (hx : x ∈ H) : z • x ∈ H :=
  ZMod.smul_mem hx (PadicInt.toZModPow n z)

lemma volume_map (f : X →+ X) (z : Z) (x : X) : f (z • x) = z • f x :=
  ZMod.map_smul f (PadicInt.toZModPow n z) x

variable {m : ℕ}

lemma volume_lower (h : n ≤ m) (z : Z) (x : Skin p m) :
    lower (pow_dvd_pow p.val h) (z • x) = z • (lower (pow_dvd_pow p.val h) x : X) := by
  rw [volume_smul, volume_smul, ← show ZMod.castHom (pow_dvd_pow p.val h) Q
    (PadicInt.toZModPow m z) = _ from PadicInt.cast_toZModPow n m h z,
    ← ZMod.natCast_zmod_val (PadicInt.toZModPow m z),
    map_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

end

/-! ## Stable subgroups -/

/-- Stable also under complex conjugation, not just Δ. -/
structure Shell (hp : p.val ≠ 2) (H : AddSubgroup X) : Prop where
  stable : Stable (sweep hp) H
  reflect {x} : x ∈ H → flip x ∈ H

lemma shell_V (hp : p.val ≠ 2) : Shell hp (V L q) where
  stable := stable_V _
  reflect hx := via_mem_V (rayGal p qbarConj).toRingHom hx

lemma shell_U (hp : p.val ≠ 2) : Shell hp (U L q) where
  stable := stable_U _
  reflect hx := via_mem_U (rayGal p qbarConj).toRingHom hx

lemma shell_orbitY (hp : p.val ≠ 2) {y : Lˣ} (hy : flip (cl q y) = cl q y) :
    Shell hp (orbitY q (spin hp).symm y) where
  stable := stable_orbitY _ _ _
  reflect := by
    suffices orbitY q (spin hp).symm y ≤ (orbitY q (spin hp).symm y).comap flip from this
    refine orbitY_le _ _ _ fun d => ?_
    change flip (sweep hp d (cl q y)) ∈ orbitY q (spin hp).symm y
    rw [flip_sweep, hy]
    exact orbitY_mem _ _ _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Resonance
