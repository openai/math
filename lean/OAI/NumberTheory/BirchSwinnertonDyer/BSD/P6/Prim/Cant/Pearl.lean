module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Variation

/-!
# CM two-variable tilt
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
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L

/-- Modify by a star-compatible character on β. -/
def trim (T : Tint YZ) (f : (O p)ˣ →* (Gauss YZ)ˣ)
    (hs : ∀ u, f (star u) = star (f u)) : Tint YZ where
  val g := T.val g * (f (beta p g)).val
  mul g h := by
    rw [T.mul, beta_mul, map_mul, Units.val_mul, map_mul]
    have e (u : (O p)ˣ) : (f (skewU g u)).val = skew g (f u).val := by
      by_cases hg : g ∈ gSub
      · rw [skewU_pos hg, skew_pos hg]
      · rw [skewU_neg hg, skew_neg hg, hs]
        rfl
    rw [e, mul_mul_mul_comm]
  one := by simp [T.one]

theorem Seed.trim {T : Tint YZ} (h : Seed p T)
    {f : (O p)ˣ →* (Gauss YZ)ˣ} (hf : Continuous f) {hs} :
    Seed p (trim T f hs) where
  real := by simp [Cant.trim, h.real]
  continuous := h.continuous.mul (Units.continuous_val.comp (hf.comp (continuous_beta p)))
  factors hg hh hb := by simp [Cant.trim, h.factors hg hh hb, hb]

variable (p)

def pearl := trim ((blue p).move C) (sail p) (sail_star p)

theorem pearl_val (g : Γ) :
    (pearl p).val g = gMap C ((blue p).val g) * (sail p (beta p g)).val := rfl

theorem pearl_seed : Seed p (pearl p) :=
  ((blue_seed p).move _).trim (continuous_sail p)

theorem pearl_base : point (pearl p) none = blue p := by
  rw [point_none]
  ext g : 2
  rw [Tint.move_val, pearl_val, map_mul, ← val_gUnits, constant_sail, Units.val_one, mul_one]
  ext <;> simp

variable {p} (τ : Branch p)

abbrev concert := duo τ (pearl p)

theorem slice : (concert τ).move constantCoeff = cyclic τ := by
  rw [concert, duo_slice, pearl_base, cyclic]

variable {o : Gauge}

theorem Axis.pearl (h : Axis p o) : Light (point (pearl p) none) o := pearl_base p ▸ h.light

theorem rent_slice (a w : Gauss ℤ) : constantCoeff (rent o (concert τ) a w) =
    rent o (cyclic τ) a w := by rw [move_rent, slice]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
