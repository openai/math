module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.PointReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Strictness along arithmetic functors
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open FundamentalCurve
open scoped Ac
variable {R S : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen}

namespace AddMap
variable (m : AddMap R S) (a : S.C → ℝ) (b : R.C → ℝ)

public theorem obsDefect (ha : IsReading a) (he : ∀ X, a (m.c X) = b X) (hf : A.Rat B f) :
    a ((m.bundle A).domain (m.bundle B) (m.g.map f)).quot = b (A.domain B f).quot := by
  rw [m.domain hf, ← he]
  exact ha.iso (m.exactC.rightExact.quotComp_isIso _).iso

public theorem strictAt_iff (ha : IsReading a) (he : ∀ X, a (m.c X) = b X) (hf : A.Rat B f) :
    (m.bundle A).StrictAt (m.bundle B) a (m.g.map f) ↔ A.StrictAt B b f := by
  constructor
  · intro h
    exact ⟨hf,(m.obsDefect a b ha he hf).symm.trans h.eq⟩
  · intro h
    exact ⟨m.rat hf,(m.obsDefect a b ha he hf).trans h.eq⟩

end AddMap

namespace TMap
variable (m : TMap R S) (hm : ∀ X, S.rank (m.g X) = R.rank X)
include hm

theorem lifts_point (y : Point S) : ∃ x : Point R, ∀ X, y (m.c X) = x X := by
  let P := y.rep
  let Q : PointFunctor R :=
    { D := P.D
      F := m.cT.seq P.F
      rightExact := m.exactC.rightExact.seq P.rightExact
      rank_bundle := by
        intro X _
        change len P.D (P.F (m.c X)) = _
        rw [P.rank_bundle]
        exact (S.rank_iso (m.fiber.app X)).trans (hm (R.η X)) }
  exact ⟨Q.point,fun X => (y.len_rep (m.c X)).symm⟩

public theorem strict (h : A.Strict B f) :
    (m.bundle A).Strict (m.bundle B) (m.g.map f) where
  rat := m.rat h.rat
  strictAt y := by
    obtain ⟨x,e⟩ := lifts_point m hm y
    exact (m.strictAt_iff _ _ y.read e h.rat).mpr (h.strictAt x)

public theorem strictIso {e} (h : A.StrictIso B e) :
    (m.bundle A).StrictIso (m.bundle B) (m.g.iso e) :=
  ⟨m.strict hm h.hom,m.strict hm h.inv⟩

end TMap

public theorem Map.strict (m : Map R S) (h : A.Strict B f) :
    (m.bundle A).Strict (m.bundle B) (m.g.map f) :=
  m.toTMap.strict m.rank_eq h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
