module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Catalog
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Sheaf
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Line

/-!
# The proxy and sampling interface

This is the endpoint, i.e. the Hermitian side, of carrier approximation.
Starting with a stationary data set (family/path and lattice), we obtain
uniform bounds c,A and an abundance of templates; see `Catalog` for the
two-arrow comparison. Usage:

1. Specify finite list of admissible **charges** (Kummer condition).
   Obtain templates. Count and ranks polynomial in requested thicknesses
   j,m. Fit bound c.
2. Specify a twisted bundle on the surface, of some charge in that list.
3. Now the p-power Q runs through 1 mod n, sufficiently large depending
   on the bundle and all data. Any prolongation to the jQ-jet is covered
   by the templates.

Notably no boundedness or uniformity hypothesis on the twisted bundles.
-/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

section

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

/-- The absolute Kummer condition; we ask for it multiplicatively shifted
by any integer prime to n. -/
structure Admissible {b : ℕ} (L : Fin b → P.X.Line)
    (n : ℕ) (g : P.X.Gerb) : Prop where
  pow : g ^ n = 1
  pointed : (P.ι 1).gerbMap g = 1
  root (r : ℕ) (hr : r.Coprime n) :
    ∃ (v : Fin b → Fin n) (T : P.X.TL), T.curv = g ∧
      T ^ n = P.X.tl ((∏ i, L i ^ (v i).val) ^ r)

variable {P} [Fact (ringChar k).Prime]
local notation "p" => ringChar k


def Samples (R : P.Path) {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    {c : ℤ} {limit : ℕ} (T : Templates R hj hm c limit)
    (n : ℕ) (g : P.X.Gerb) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (G : P.X.TB I), G.Charge g →
    ∀ᶠ q : ℕ in atTop, p ^ q ≡ 1 [MOD n] →
      ∀ (g' : (R.Jet (j * p ^ q)).Gerb) (G' : (R.Jet (j * p ^ q)).TB I),
        g' ^ n = 1 → G'.Charge g' →
        (R.closed (mul_pow_pos' hj q)).gerbMap g' = g →
        G'.pull (R.closed (mul_pow_pos' hj q)) = G →
        T.Covers (Fintype.card I * (p ^ q) ^ 3)
          ((G'.pull ((R.jetF _).ι (m * p ^ q))).sheaf.fwd (R.jetFrobD q j m))

def Abundant (R : P.Path) {b : ℕ} (L : Fin b → P.X.Line) (c : ℤ) (A : ℕ) : Prop :=
  ∀ {j m : ℕ} (hj : 0 < j) (hm : 0 < m)
    (n : ℕ), 0 < n → Nat.Coprime p n →
    ∀ {ι : Type} [Finite ι] (g : ι → P.X.Gerb), (∀ i, Admissible P L n (g i)) →
      ∃ T : Templates R hj hm c ((j + m) ^ A), ∀ i, Samples R hj hm T n (g i)

end

class Available : Prop where
  abundant {k : Type} [Field k] [Fact (ringChar k).Prime] [IsAlgClosed k]
    {d : ℕ} (P : Panel k d) (R : P.Path)
    (family : SmoothOfRelativeDimension 2 R.π)
    (surface : Smooth P.π)
    (curve : Smooth (P.ι 1 ≫ P.π))
    {b : ℕ} (L : Fin b → P.X.Line) (triv : ∀ i, (P.ι 1).lineMap (L i) = 1) :
    ∃ c A, 3 ≤ c ∧ Abundant R L c A

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
