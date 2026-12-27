module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TiltModelExists

/-!
# The tilt of Cp

Characterization by the compatible-system equivalence and the usual
limit formula for addition. The existence input is standard background
on perfectoid fields.
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

open Filter Topology


@[no_expose] def tiltModel (p : Nat.Primes) := Classical.choice (tilt_exists p)

/-- Cp^flat. -/
abbrev Tilt (p : Nat.Primes) : Type := (tiltModel p).carrier

namespace Tilt

variable {p : Nat.Primes}

/-- Coordinate #n in the tower. -/
def coord (n : ℕ) : Tilt p →*₀ Cp p := (tiltModel p).coord n

/-- The multiplicative sharp map. -/
abbrev sharp : Tilt p →*₀ Cp p := coord 0

lemma coord_succ_pow (x : Tilt p) (n : ℕ) : coord (n+1) x ^ (p : ℕ) = coord n x :=
  (tiltModel p).compat x n

lemma exists_coord (x : ℕ → Cp p) (hx : ∀ n, x (n+1) ^ (p : ℕ) = x n) :
    ∃ y : Tilt p, ∀ n, coord n y = x n :=
  ((tiltModel p).classify x hx).exists

lemma ext {x y : Tilt p} (h : ∀ n, coord n x = coord n y) : x = y :=
  ((tiltModel p).classify _ (coord_succ_pow y)).unique h (fun _ => rfl)

@[simp] lemma norm_sharp (x : Tilt p) : ‖sharp x‖ = ‖x‖ := (tiltModel p).norm_spec x

lemma tendsto_coord_add (x y : Tilt p) (n : ℕ) :
    Tendsto (fun m : ℕ => (coord (n+m) x + coord (n+m) y) ^ ((p : ℕ)^m))
      atTop (𝓝 (coord n (x+y))) :=
  (tiltModel p).add_spec x y n

lemma coord_smul (n : ℕ) (g : Gp p) (x : Tilt p) :
    coord n (g • x) = g • coord n x :=
  (tiltModel p).smul_spec g x n

lemma sharp_smul (g : Gp p) (x : Tilt p) : sharp (g • x) = g • sharp x :=
  coord_smul 0 g x

instance : IsIsometricSMul (Gp p) (Tilt p) where
  isometry_smul g := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← norm_sharp, sharp_smul]
    simpa only [smul_zero, dist_zero_right, norm_sharp] using dist_smul g (sharp (x - y)) 0

end Tilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
