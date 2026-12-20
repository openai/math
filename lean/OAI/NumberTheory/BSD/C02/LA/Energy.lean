module
public import OAI.NumberTheory.BSD.C02.LA.Note
public import OAI.NumberTheory.BSD.C02.Chime.Market

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open Filter Topology
open scoped Classical RankCircuits
open RankCircuits (Cp)

namespace Silk

/-- Price of a single planar tensor under an arithmetic price at step t.
Dummy 0 on zero tensors. -/
def warm {p : Nat.Primes} {t : ℕ+} (P : Bell.Rate p t) (x : Silk Arena2 (Cp p)) : ℝ :=
  ((x.send BSD.C02.loc).device.price P.P).toReal

end Silk

namespace Note

variable {p : Nat.Primes} {A : Row ℕ+}

def contrast (x y : Note p A) (n d : ℕ+) (H : ℝ) {t : ℕ+} (P : Bell.Rate p t) : ℝ :=
  (Silk.cross H (x n d t) (y n d t)).warm P - H * Real.log (Nat.card (A n))

def Expands (x y : Note p A) (n d : ℕ+) (H z : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in divF, ∀ P : Rot.Hot p t, |contrast x y n d H P.rate - z| < ε

def Energy (M : Scale) (x y : Note p A) (D : ℝ) : Prop :=
  ∃ e : ℕ+ → ℝ,
    Tendsto (fun n : ℕ+ => e n / ((n:ℝ)^3 * M.M n)) divF (𝓝 D) ∧
    ∃ C : ℝ, ∀ᶠ n in divF, 0 ≤ e n ∧
      ∀ (d : ℕ+) (H : ℝ), 0 < H →
        ∃ z : ℝ, Expands x y n d H z ∧
          |4 * H * (d:ℝ)^2 * z - e n| ≤ C * e n * n / (d * H)

/-- Suitable to define a point, of squared norm proportional to D. -/
structure Funded (M : Scale) (x : Note p A) (D : ℝ) : Prop where
  fits : x.Fits
  self : Energy M x x 0
  left : Energy M x (origin p A) D
  right : Energy M (origin p A) x D

/-- Suitable to define a ray, of squared speed proportional to D. -/
structure Ray (M : Scale) (x : Note p A) (D : ℝ) : Prop where
  funded (h : ℝ) (hh : 0 < h) : Funded M (x.dilate h) (h^2 * D)
  cross (h k : ℝ) (hh : 0 < h) (hk : 0 < k) :
    Energy M (x.dilate h) (x.dilate k) ((h-k)^2 * D)

end Note
end OAI.NumberTheory.BSD.C02
