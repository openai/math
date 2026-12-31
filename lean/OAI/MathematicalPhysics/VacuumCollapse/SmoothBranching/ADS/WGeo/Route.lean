module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase

/-!
# Classical meridian test

See ADS Proposition “Frequency weight.” Here we state the test in
full phase coordinates, without switching to meridian coordinates. This
is convenient e.g. near-vertical rays, or when passing to limits on the
meridian set.

Coordinates: rays are x = tn − y. Momentum p has direction n.
Branches: we use the *already compensated* formula, so the determinant
logarithms have canceled out. `J` encodes the bracket logarithm: a
weighted longitude average as in Lemma “Meridian and pair delays.”

We test on the common zero set (both Hamiltonian and vertical angular
momentum). At a branch switch we allow either gradient or anything on
the segment between, independently for all simultaneous switches
(including those in the compensator). To implement this, formally replace
|D₂| by s·D₂, where s is a sign (set-valued sign graph). Differentiate
with s frozen. Changing s within that graph doesn't affect the value,
and interpolates the gradients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Route

abbrev ax : V 3 := Pi.single 2 1

def u (T : ℝ) (y n : V 3) : ℝ :=
  T - y ⬝ᵥ n

def k (R : ℝ) (y n : V 3) : V 3 :=
  R • ax - cross3 y n

def B (T R : ℝ) (y n : V 3) : ℝ :=
  let t := u T y n
  let b := k R y n
  (t^2 + b ⬝ᵥ b) / 2

def D (T R : ℝ) (y n : V 3) : V 3 :=
  let t := u T y n
  let b := k R y n
  ((t^2 - b ⬝ᵥ b) / 2) • n + (b ⬝ᵥ n) • b - t • cross3 b n

def J (T R s : ℝ) (y n : V 3) : ℝ :=
  let d := D T R y n
  let c := (B T R y n + s * d 2) / 2
  Real.log c / 2 - (d ⬝ᵥ n - d 2 * n 2) / (4 * c)

def Sign (s x : ℝ) : Prop := |s| ≤ 1 ∧ s * x = |x|

variable {l : ℕ} (b : Pattern l)

def Active (s : Fin l → ℝ) (y n : V 3) : Prop :=
  ∀ i, Sign (s i) (D (b.T i) (b.R i) y n 2)

def delay (s a : Fin l → ℝ) (y n : V 3) : ℝ :=
  ∑ i, b.m i * (J (b.T i) (b.R i) (a i) 0 n - J (b.T i) (b.R i) (s i) y n)

def ham (s a : Fin l → ℝ) (z : V 3 × V 3) : ℝ :=
  rad z.2 * delay b s a z.1 ((rad z.2)⁻¹ • z.2)

def Switch (y n X P : V 3) : Prop :=
  ∃ s a, Active b s y n ∧ Active b a 0 n ∧ ham b s a (y,n) = 0 ∧
    ∀ dy dp, fderiv ℝ (ham b s a) (y,n) (dy,dp) = X ⬝ᵥ dy + P ⬝ᵥ dp

def Pass (k : ℕ) : Prop :=
  ∃ G : V 3 × V 3 → ℝ, ContDiff ℝ 1 G ∧
    (∃ C, ∀ z, |G z| ≤ C) ∧
    ∀ y n X P, rad n = 1 → cross3 y n 2 = 0 → Switch b y n X P →
      -target / (2 * (k + 1)) ≤ -(n ⬝ᵥ X) +
        fderiv ℝ G (y,n) (P, -X + (X ⬝ᵥ n) • n)

end Route
end

class BlueTest [Blue] : Prop where
  ok_iff {l : ℕ} (k : ℕ) (b : Pattern l) : Blue.ok k b ↔ Route.Pass b k

@[instance_reducible] def route : Blue where
  ok k _ b := Route.Pass b k

attribute [local instance] route

theorem route_test : @BlueTest route := ⟨fun _ _ => Iff.rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.WGeo.route
  SmoothBranching.ADS.WGeo.route_test

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
