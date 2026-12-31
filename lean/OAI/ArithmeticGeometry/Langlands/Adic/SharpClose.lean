module

public import OAI.NumberTheory.Langlands.Tilt.GaloisTilt
public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Comparing a tilt map and Galois on sharps

See also Motion. Precision D here refers to a lower bound on
the depth of differences. Prime-to-p roots of unity (needed to
pin down Weil degree) can have arbitrarily large field degree,
so are tested separately.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

local notation "C♭" => Tilt p (Cp p)

/-- Precision on tests of controlled degree. -/
structure SharpClose (y : C♭ →+* C♭) (g : Gp p) (D : ℝ) : Prop where
  small (x : C♭) (hx : ‖x‖ ≤ 1) (n : ℕ) (hi : IsIntegral ℚ_[p] x.sharp)
    (hn : (minpoly ℚ_[p] x.sharp).natDegree ≤ p ^ n) :
    Deep p ((y x).sharp - g • x.sharp) (D - 1 - n)
  residue (x : C♭) (n : ℕ) (hn : 0 < n) (hx : x.sharp ^ p ^ n = x.sharp) :
    Deep p ((y x).sharp - g • x.sharp) D

lemma SharpClose.mono {y : C♭ →+* C♭} {g : Gp p} {D D' : ℝ} (h : SharpClose y g D)
    (hD : D' ≤ D) : SharpClose y g D' where
  small x hx n hi hn := (h.small x hx n hi hn).mono (by gcongr)
  residue x n hn hx := (h.residue x n hn hx).mono hD

lemma SharpClose.galois (g : Gp p) (D : ℝ) : SharpClose (Tilt.galois g) g D where
  small := by intros; simp [Tilt.galois_apply]
  residue := by intros; simp [Tilt.galois_apply]

end OAI.ArithmeticGeometry.Langlands.Adic
