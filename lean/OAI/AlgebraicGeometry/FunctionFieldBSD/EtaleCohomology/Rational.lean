module

public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.KrullDimension

/-!
# Rational cohomological dimension bound for the étale topology

On a scheme with Noetherian underlying space, for arbitrary abelian sheaves,
cohomology above dimension is torsion. More precisely it suffices to measure
dimension where stalks are not torsion.
-/

@[expose] public section

open _root_.AlgebraicGeometry TopologicalSpace OAI.NumberTheory.Transcendence
universe u

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

class RationalEt : Prop where
  bound {X : Scheme.{0}} [NoetherianSpace X] (A : AbSh.{1,u} (EtSite X)) {d : ℕ}
    (h : ∀ x : X.GeomPt, d < Order.height x.center → IsAddTorsion (A.stalk x))
    {i : ℤ} (hi : d < i) : IsAddTorsion (A.H i)
  torsion {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X]
    (A : AbSh.{1,u} (EtSite X)) (h : ∀ x : X.GeomPt, IsAddTorsion (A.stalk x))
    (i : ℤ) : IsAddTorsion (A.H i)

namespace RationalEt

variable [RationalEt.{u}]

lemma above {X : Scheme.{0}} [NoetherianSpace X] (A : AbSh.{1,u} (EtSite X)) {d : ℕ}
    (hd : Order.krullDim X ≤ d) {i : ℤ} (hi : d < i) :
    IsAddTorsion (A.H i) :=
  bound _ (fun x hx => (not_lt_of_ge ((Order.height_le_krullDim x.center).trans hd)
    (by exact_mod_cast hx)).elim) hi

lemma field {k : Type} [Field k] (A : AbSh.{1,u} (EtSite (Sp k))) {i : ℤ} (hi : 0 < i) :
    IsAddTorsion (A.H i) :=
  above (d := 0) A (by simp [Order.krullDim_eq_zero]) (by simpa)

end RationalEt
end OAI.AlgebraicGeometry.FunctionFieldBSD
