module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Finite
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Smooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Frobenius scales degree
-/

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}} {k : Type} [Field k] [PerfectField k]
  (f : X ⟶ Sp k) [IsProper f] [Smooth f] (hd : ∀ x, f.rdim x = 1)
  (p : ℕ) [Fact p.Prime] [CharP k p] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)
include hd

public theorem VBOfRank.degree_frob {V : X.Mod} {r : ℕ} (hv : V.VBOfRank r) :
    (V.pb (X.iterateFrobenius p h n)).degree f r = (p : ℤ)^n * V.degree f r := by
  have := f.iterateFrobenius_finite p h n
  have := f.iterateFrobenius_flat p h n
  have rk (x : X) : (X.iterateFrobenius p h n).finrank x = p^n := by
    rw [f.iterateFrobenius_finrank, hd, pow_one]
  have dim : Order.krullDim X ≤ 1 := by
    rw [← X.topologicalKrullDim_eq, f.dim_eq_iSup_rdim]
    exact iSup_le (fun x => by simp [hd])
  have e : X.iterateFrobenius p h n ≫ f = f ≫ Sp.map (iterateFrobenius k p n) := by
    rw [← Scheme.iterateFrobenius_Sp]
    exact (Scheme.iterateFrobenius_naturality ..).symm
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have hs : Function.Bijective (iterateFrobenius k p n) :=
    (iterateFrobeniusEquiv k p n).bijective
  rw [← Nat.cast_pow, ← hv.degree_pb f _ dim rk, e, degree, degree,
    euler_restrict_bijective _ f hs, euler_restrict_bijective _ f hs]

end OAI.NumberTheory.Transcendence.ModSh
