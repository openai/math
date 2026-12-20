module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.PushSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Dilation

/-!
# Interpolation vanishing interface

On the compact-base dilation model consider vector bundles on thickenings
of D. Use H for the hyperplane class. Given thickness m and Q a large power
of the characteristic, push a bundle on thickness mQ to thickness m using
absolute Frobenius. As Q grows only the restriction of the source bundle
to D needs to be fixed.

* After twisting by sH plus a base line of positive degree, where s > m,
  all higher cohomology vanishes.
* After restricting to any thickened corner and twisting by a base line of
  degree less than -m deg(Δ), all sections vanish.

We also record torsion-freeness over the base without asymptotics.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

section
variable {k : Type} [Field k] [Fact (ringChar k).Prime] {d : ℕ} (L : Dilation k d)
local notation "p" => ringChar k

abbrev Dilation.frobD (q m : ℕ) : L.F.D (m * p ^ q) ⟶ L.F.D m :=
  L.X.thickFrob p ((L.π ≫ L.β).charP p) q L.F.x m

namespace Endpoint


def TorsionFreeOver {X B : Scheme.{0}} (f : X ⟶ B) (M : X.Mod) : Prop :=
  ∀ (x : X) (t : B.Os (f x)), IsRegular t → IsSMulRegular (M x) (f.mapOs x t)

structure DilateLaws : Prop where
  regular (q m : ℕ) {M : (L.F.D (m * p ^ q)).Mod} (h : M.VB) :
    TorsionFreeOver (L.F.ι m ≫ L.π) (M.fwd (L.frobD q m))
  regular_corner (q m : ℕ) {M : (L.F.D (m * p ^ q)).Mod} (h : M.VB) (b n) :
    TorsionFreeOver (L.F.κι b m n ≫ L.F.ι m ≫ L.π)
      ((M.fwd (L.frobD q m)).pb (L.F.κι b m n))
  positive {m s : ℕ} (hm : 0 < m) (hs : m < s) {A : L.B.Line} (hA : 0 < A.degree L.β)
      (E : (L.F.D 1).Mod) (hE : E.VB) :
    ∀ᶠ q in atTop, ∀ M : (L.F.D (m * p ^ q)).Mod, M.VB →
      (M.pb (L.X.thickIncl L.F.x (mul_pow_pos' hm q))).Equiv E →
      ((M.fwd (L.frobD q m)).twist
        (L.F.HD m ^ s * (L.F.ι m ≫ L.π).lineMap A)).Acyclic
  negative {m : ℕ} (hm : 0 < m) {A : L.B.Line}
      (hA : A.degree L.β < - ((m : ℤ) * L.Δ.degree L.β))
      (E : (L.F.D 1).Mod) (hE : E.VB) :
    ∀ᶠ q in atTop, ∀ M : (L.F.D (m * p ^ q)).Mod, M.VB →
      (M.pb (L.X.thickIncl L.F.x (mul_pow_pos' hm q))).Equiv E →
      ∀ b n, Subsingleton
        ((((M.fwd (L.frobD q m)).pb (L.F.κι b m n)).twist
          ((L.F.κι b m n ≫ L.F.ι m ≫ L.π).lineMap A)).Sections)

end Endpoint
end

namespace Endpoint

class DilateVanish : Prop where
  laws {k : Type} [Field k] [Fact (ringChar k).Prime] [IsAlgClosed k]
    {d : ℕ} (L : Dilation k d) : DilateLaws L

end Endpoint
end OAI.AlgebraicGeometry.FunctionFieldBSD
