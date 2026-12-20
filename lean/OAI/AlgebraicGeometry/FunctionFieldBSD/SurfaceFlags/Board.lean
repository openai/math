module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Point
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-!
# Board: smooth surface panel with a Frobenius

For the surface rank argument we fix a power `q` of the characteristic
at least two, and a k-linear Frobenius acting as qth powers in the marked
coordinates. `Board` packages this situation.

The `Panel.Tilt` structure includes hypotheses on endomorphisms scaling our
coordinates. The examples in use are powers of this Frobenius; also absolute
Frobenius (acts similarly but not k-linear).
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {k : Type} [Field k] {d : ℕ}

namespace Panel

@[ext (iff := false)]
structure Tilt (P : Panel k d) (r : ℕ) where
  hom : P.X ⟶ P.X
  pos : 0 < r
  raw_x : hom.rawMap P.F.x = P.F.x ^ r
  raw_y : hom.rawMap P.F.y = P.F.y ^ r
  raw_w : hom.rawMap P.F.w = P.F.w ^ r
  raw_z : hom.rawMap P.F.z = P.F.z ^ r
  line_H : hom.lineMap P.F.H = P.F.H ^ r
  fix_point (b) : hom (P.point b) = P.point b
  isFinite : IsFinite hom
  flat : Flat hom
  surjective : Surjective hom
  radicial : UniversallyInjective hom
  finrank (x) : hom.finrank x = r ^ 2

attribute [instance] Tilt.isFinite Tilt.flat Tilt.surjective Tilt.radicial

namespace Tilt

variable {P : Panel k d} {r : ℕ} (T : P.Tilt r)

/-- The k-linear case. -/
def Over : Prop := T.hom ≫ P.π = P.π

/-- Maps maximal ideals into their squares. -/
def Contractive : Prop :=
  ∀ x : P.X,
    Ideal.map (T.hom.mapOs x) (IsLocalRing.maximalIdeal _) ≤ IsLocalRing.maximalIdeal _ ^ 2

def onD {m n : ℕ} (h : m ≤ r*n) : P.D m ⟶ P.D n :=
  T.hom.cutMap fun _ => by
    rw [map_pow, T.raw_x, ← pow_mul, Pi.pow_apply, Pi.pow_apply]
    exact pow_dvd_pow _ h

@[reassoc]
lemma onD_ι {m n : ℕ} (h : m ≤ r*n) :
    T.onD h ≫ P.ι n = P.ι m ≫ T.hom :=
  T.hom.cutMap_ι _

/-- Tilt on thick curves, using the full pullback at the source. -/
abbrev totalD (n : ℕ) : P.D (r*n) ⟶ P.D n := T.onD le_rfl

abbrev selfD (n : ℕ) : P.D n ⟶ P.D n := T.onD (Nat.le_mul_of_pos_left n T.pos)

end Tilt
end Panel

structure Board (k : Type) [Field k] (d q : ℕ) extends Panel k d where
  smooth_X : Smooth π
  smooth_D : Smooth (toPanel.ι 1 ≫ π)
  q_ge : 2 ≤ q
  q_power : ∃ p n : ℕ, p.Prime ∧ CharP k p ∧ q = p ^ n
  Q : toPanel.Tilt q
  Q_over : Q.hom ≫ π = π
  Q_contractive : Q.Contractive

end OAI.AlgebraicGeometry.FunctionFieldBSD
