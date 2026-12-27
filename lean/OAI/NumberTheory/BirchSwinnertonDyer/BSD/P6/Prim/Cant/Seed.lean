module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Record
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler

/-!
# Seeds and cyclotomic twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

variable [Palette]
variable {R S : Type} [CommRing R] [CommRing S]

open Brand _root_.Matrix Matrix
open scoped PowerSeries.WithPiTopology

variable {p : Primes} [TopologicalSpace R] [TopologicalSpace S]

/-- A multiplier depending (on the subgroup) only on p-adic β,
for deformation *before* cyclotomic twisting. -/
structure Seed (p : Primes) (T : Tint R) : Prop where
  real : T.val c = -1
  continuous : Continuous T.val
  factors : ∀ {g h}, g ∈ gSub → h ∈ gSub → beta p g = beta p h → T.val g = T.val h

theorem Seed.sight {T : Tint R} (h : Seed p T) (t : ℕ) : Sight p T t :=
  ⟨h.continuous, fun hg hj hb _ => h.factors hg hj hb⟩

theorem Seed.move [Tight R] [Tight S] {T : Tint R} (h : Seed p T)
    (f : R →+* S) : Seed p (T.move f) where
  real := by rw [Tint.move_val, h.real, map_neg, map_one]
  continuous := (continuous_gMap (Tight.continuous f)).comp h.continuous
  factors := fun hg hj hb => congrArg (gMap f) (h.factors hg hj hb)

variable [Algebra ℤ_[p] R] (T : Tint ℤ_[p])

def bias (χ : Γ →* R) := (T.move (algebraMap ℤ_[p] R)).tint χ

omit [TopologicalSpace R] in
theorem bias_val (χ : Γ →* R) (g : Γ) :
    (bias T χ).val g =
      algebraMap R (Gauss R) (χ g) * gMap (algebraMap ℤ_[p] R) (T.val g) := rfl

private theorem dual (g : Γ) : arithDual (rep p T) g⁻¹ = (raw T g)ᵀ := by
  rw [arithDual, starM_apply, inv_inv, rep, twistM_apply, transpose_smul, pushC_apply,
    Algebra.algebraMap_self_apply, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

omit [TopologicalSpace R] in
theorem wheel_fee (χ : Γ →* R) (q : Primes) :
    fee (bias T χ) q = algebraMap R (Gauss R)
      (wheel (rep p T) q (algebraMap ℤ_[p] R) χ) := by
  rw [fee_det, bias, tint_raw, twistM_apply, ← move_raw, wheel, pushM_apply, pushM_apply,
    dual]
  conv_lhs => rw [← det_transpose]
  rw [transpose_sub, transpose_one, transpose_smul]
  rfl

/-! ## Twisted moments -/

variable [Tight R] [Algebra ℤ_[p] S] [Tight S]

theorem move_bias (f : R →+* S) (χ : Γ →* R) (χ' : Γ →* S)
    (e : ∀ g, f (χ g) = χ' g) : (bias T χ).move f = bias T χ' := by
  ext g : 2
  simp only [Tint.move_val, bias_val, map_mul, gMap_algebraMap, e]
  congr 1
  ext <;> simp [honors]

theorem rep_bias (χ : Γ →* R) :
    rep p (bias T χ) = twistM χ (pushM (algebraMap ℤ_[p] R) (rep p T)) := by
  rw [bias, tint_rep, move_rep]

omit [Algebra ℤ_[p] R] in
theorem Seed.sight_tint {T : Tint R} (h : Seed p T)
    (t : ℕ) (χ : Γ →* R) (hχ : Continuous χ)
    (e : ∀ g j, g ∈ gSub → j ∈ gSub → cyc ℚ p g = cyc ℚ p j →
      chip t g = chip t j → χ g = χ j) :
    Sight p (T.tint χ) t where
  continuous := by
    have k : Continuous (fun g => algebraMap R (Gauss R) (χ g)) :=
      continuous_gauss hχ continuous_const
    exact k.mul h.continuous
  factors {g j} hg hj hb hc := by
    rw [Tint.tint_val, Tint.tint_val, h.factors hg hj hb, e g j hg hj _ hc]
    rw [← gN_beta p hg, ← gN_beta p hj, hb]

variable {T}

theorem Seed.sight_wind (h : Seed p T) (τ : Branch p) (t : ℕ) :
    Sight p (bias T (wind τ)) t :=
  (h.move _).sight_tint _ _ (continuous_wind τ)
    (fun _ _ _ _ e _ => by simp only [wind_apply, gal_apply, e])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
