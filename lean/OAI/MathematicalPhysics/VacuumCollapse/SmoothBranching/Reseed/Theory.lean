module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Datum
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Density of special examples

As in Ig, in rest norms we can obtain not just existence but **density**
of two types of special examples. See `Theory`.

Kerr convention of Zd3.1: the data compared with agree on the far end
with those at Boyer-Lindquist time zero. To interpret `profile`, let
e be the inverse centered Euclidean radius and n the spatial unit
direction; then dr = n·dx for Boyer-Lindquist radius r = 1/e+m,
and σ = e² Σ. `space` is spatial identity. Combine angular terms here;
indeed `σ |dn|² + e² ((a×n)·dn)²` is e² times
the oblate angular line element
`(r²+|a|²) |dn|² − (a·dn)²`,
where a is spin per unit mass.
We always express decay of remainders in the fixed, unshifted
Cartesian coordinates on `V 3`.

The radius and decay constants in this file needn't themselves be
computed (they can be rounded up). For `Eff` see `Ana`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Matrix Matrix.Norms.Elementwise

def sq (v : V 4) : Mat 4 4 := Matrix.vecMulVec v v

def profile (m : ℝ) (a : V 3) (e : ℝ) (n : V 3) : Mat 4 4 :=
  let dt := tx 1 (0 : V 3)
  let dr := tx 0 n
  let s := 1 + m * e
  let σ := s^2 + e^2 * (a ⬝ᵥ n)^2
  let Δ := 1 + e^2 * ((a ⬝ᵥ a) - m^2)
  let space := 1 - sq dt
  let β := tx 0 (a ⨯₃ n)
  (-sq dt) + (σ / Δ - σ) • sq dr + σ • space + (e^2) • sq β + (2*m*e*s/σ) • sq (dt - e • β)

def kerr (m : ℝ) (z a : V 3) (p : V 4) : Mat 4 4 :=
  let y := sp p - z
  let e := (rad y)⁻¹
  profile m a e (e • y)

def rest (m : ℝ) (z a : V 3) : Data := Coord.sliceData (kerr m z a) 0

def Exact (m : ℝ) (z a : V 3) (d : Data) : Prop :=
  ∃ R, ∀ x, R ≤ rad x → d x = rest m z a x

def Spark (m : ℝ) (z a : V 3) (d : Data) : Prop :=
  AnalyticOnNhd ℝ d Set.univ ∧ Ana.ComputableData d ∧
  ∃ R C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : V 3), R ≤ rad x →
    Real.exp (rad x ^ 2 / 2) * ‖iteratedFDeriv ℝ n (d - rest m z a) x‖ ≤ C * (C * n) ^ n

def Rational (m : ℝ) (z a : V 3) : Prop :=
  let r x := ∃ q : ℚ, (q : ℝ) = x
  r m ∧ (∀ i, r (z i)) ∧ (∀ i, r (a i))

def remainder (m : ℝ) (d : Data) : Data := d - Strong.model m 0

def Close (j : ℕ) (m : ℝ) (d : Data) (ε : ENNReal) (m' : ℝ) (d' : Data) : Prop :=
  (∀ k, Wide k d' ∧ Strong k m' 0 d') ∧
    edist (m', (0 : V 3)) (m, 0) < ε ∧
    ∀ k ≤ j, wideSq k (d' - d) < ε ∧ strongSq k (remainder m' d' - remainder m d) < ε

def Dense (j : ℕ) (m : ℝ) (d : Data) (P : ℝ → Data → Prop) : Prop :=
  ∀ ε > (0 : ENNReal), ∃ m' > 0, ∃ z a v w,
    Rational m' z a ∧ Exact m' z a v ∧ Spark m' z a w ∧
    Close j m d ε m' v ∧ Close j m d ε m' w ∧ P m' v ∧ P m' w

class Theory : Prop where
  dense {j : ℕ} (hj : 100 ≤ j) {m : ℝ} {d : Data} :
    Strong j m 0 d → Launch.SpliceWitness d → Dense j m d (fun _ _ => True)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Reseed
