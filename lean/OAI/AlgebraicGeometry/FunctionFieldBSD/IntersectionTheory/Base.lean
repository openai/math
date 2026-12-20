module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# Base change of degree and intersection
-/

public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {k k' : Type} [Field k] [Field k'] {X Y : Scheme.{0}}

section
variable [Algebra k k'] (f : X ⟶ Sp k') (L K : X.Line)

lemma euler_restrict :
    L.euler (f ≫ Sp.map (algebraMap k k')) = Module.finrank k k' * L.euler f :=
  L.toMod.euler_restrict f

lemma degree_restrict :
    L.degree (f ≫ Sp.map (algebraMap k k')) = Module.finrank k k' * L.degree f := by
  simp only [degree, euler_restrict, mul_sub]

lemma inter_restrict :
    L.inter (f ≫ Sp.map (algebraMap k k')) K = Module.finrank k k' * L.inter f K := by
  simp only [inter, degree_restrict, mul_sub]
end

open TopologicalSpace
variable [CompactSpace X] [QuasiSeparatedSpace X]
    {p : Y ⟶ X} {f : X ⟶ Sp k} {g : Y ⟶ Sp k'} {σ : k →+* k'}
    (sq : IsPullback p g f (Sp.map σ)) (L K : X.Line)
include sq

lemma euler_baseChange : (p.lineMap L).euler g = L.euler f :=
  (p.map𝒪.isBC_mapLine L).euler_eq sq L.qc

lemma degree_baseChange : (p.lineMap L).degree g = L.degree f := by
  rw [degree, euler_baseChange sq, ← map_one p.lineMap, euler_baseChange sq]
  rfl

lemma inter_baseChange : (p.lineMap L).inter g (p.lineMap K) = L.inter f K := by
  simp only [inter, ← map_mul, degree_baseChange sq]

end OAI.NumberTheory.Transcendence.LineBundle
