module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.Frob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.JetCompression.Good
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IterExt

/-!
# Frobenius goodness and jet layer interface

Given a bundle on thickness m Q, letting Q tend to infinity while fixing
its restriction to D, pushing to thickness m produces good modules. This
is where the argument accommodates completely uncontrolled carriers.

On path jets, such Frobenius images are filtered by identical copies of
the modules on the closed fiber. Likewise for any bundle on a jet;
we also record that vb's are always flat in the required sense.
-/

@[expose] public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint

section
variable {k : Type} [Field k] [Fact (ringChar k).Prime] {d : ℕ} (P : Panel k d)

local notation "p" => ringChar k

lemma mul_pow_pos' {m : ℕ} (hm : 0 < m) (q : ℕ) : 0 < m * p ^ q :=
  Nat.mul_pos hm (pow_pos (Fact.out : Nat.Prime p).pos _)


structure PushLaws : Prop where
  flat {m : ℕ} {M : (P.D m).Mod} (h : M.VB) :
    M.PowFlat ((P.ι m).rawMap P.F.x) m
  good_frobD {r : ℕ} (hr : 0 < r) (E : (P.D 1).Mod) (hE : E.VBOfRank r) :
    ∀ᶠ q : ℕ in atTop, ∀ {m} (hm : 0 < m) (M : (P.D (m * p ^ q)).Mod), M.VB →
      ((M.pb (P.X.thickIncl P.F.x (mul_pow_pos' hm q))).Equiv E) →
      P.Good hm 3 (r * (p ^ q) ^ 2) (M.fwd (P.frobD q m))
  layers (R : P.Path) {j m : ℕ} (hj : 0 < j)
      {M : ((R.jetF j).D m).Mod} (hM : M.VB) :
    ModSh.IterExt ((M.pb (R.closedD hj m)).fwd (R.closedD hj m)) j M
  layers_frobD (R : P.Path) (q : ℕ) {j m : ℕ} (hj : 0 < j)
      {M : ((R.jetF (j * p ^ q)).D (m * p ^ q)).Mod} (hM : M.VB) :
    ModSh.IterExt (((M.pb (R.closedD (mul_pow_pos' hj q) _)).fwd (P.frobD q m)).fwd
      (R.closedD hj m)) (j * p ^ q) (M.fwd (R.jetFrobD q j m))

end

class PushGood : Prop where
  laws {k : Type} [Field k] [Fact (ringChar k).Prime] [IsAlgClosed k]
    {d : ℕ} (P : Panel k d) : PushLaws P

end OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint
