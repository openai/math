module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Seeds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralFunctor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-!
# Comparing neutral cuts with generic cuts on arithmetic wires
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

namespace NWire
variable {O R : Arith} {X Y : O.N}

theorem rank (x : Sb X) : rk (O.nGen.sub x) = rk x :=
  O.scales_nGen.sb_eq x

theorem le (x y : Sb X) : O.nGen.sub x ≤ O.nGen.sub y ↔ x ≤ y := by
  rw [← inf_eq_left, ← O.exact_nGen.sub_inf,
    (O.isometry_sub_nGen X).injective.eq_iff, inf_eq_left]

variable [O.NeutralTensor] [R.NeutralTensor]

theorem tMap {X' Y' : O.N} (f : Mor X X') (g : Mor Y Y') :
    O.nGen.map (f ⊗ₐ g) = O.nGen.map f ⊗ₐ O.nGen.map g :=
  Bundle.map_tensor (O.ofN X) (O.ofN Y) (O.ofN X') (O.ofN Y') f g

theorem assoc (X Y Z : O.N) :
    O.nGen.map (tAssoc X Y Z).hom = (tAssoc (O.nGen X) (O.nGen Y) (O.nGen Z)).hom :=
  Bundle.map_tAssoc_hom (O.ofN X) (O.ofN Y) (O.ofN Z)

theorem braid (X Y : O.N) :
    O.nGen.map (tBraid X Y).hom = (tBraid (O.nGen X) (O.nGen Y)).hom :=
  Bundle.map_tBraid_hom (O.ofN X) (O.ofN Y)

theorem tensor (x : Sb X) (y : Sb Y) :
    O.nGen.sub (x.tensor y) = (O.nGen.sub x).tensor (O.nGen.sub y) := by
  rw [Sb.tensor, O.exact_nGen.sub_range, tMap, Mor.range_tensor]
  rfl

theorem cyl (x : Sb X) (Y : O.N) :
    O.nGen.sub ((tRight Y).sub x) = (tRight (O.nGen Y)).sub (O.nGen.sub x) := by
  rw [← Sb.tensor_top, tensor, AF.sub_top, Sb.tensor_top]

theorem lcyl (X : O.N) (y : Sb Y) :
    O.nGen.sub ((tLeft X).sub y) = (tLeft (O.nGen X)).sub (O.nGen.sub y) := by
  rw [← Sb.top_tensor, tensor, AF.sub_top, Sb.top_tensor]

variable {m : Map O R} (h : m.Strong)

theorem old (x : Sb X) :
    R.nGen.sub (h.neutral.sub x) = m.g.sub (O.nGen.sub x) := by
  change R.nGen.sub (h.neutral.map x.incl).range = m.g.sub (O.nGen.map x.incl).range
  rw [R.exact_nGen.sub_range, m.exactG.sub_range]
  exact congrArg Mor.range (m.bundle_map (O.ofN _) (O.ofN _) _)

theorem round (f : Mor X Y) (x : Sb (h.neutral X)) :
    R.nGen.sub ((h.neutral.map f).push x) =
      (R.wireOver m.bundleT).map (O.nIncl.map f) (R.nGen.sub x) :=
  R.exact_nGen.sub_push ..

private theorem mul (X Y : O.N) :
    ((m.bundleT.seq R.genT).mul (O.nIncl X) (O.nIncl Y)).hom =
      R.nGen.map (h.neutral.mul X Y).hom :=
  Mor.aid_seq _

theorem left (x : Sb (h.neutral X)) (Y : O.N) :
    R.nGen.sub ((h.neutral.mul X Y).hom.push ((tRight (h.neutral Y)).sub x)) =
      (R.wireOver m.bundleT).ten.cyl (X := O.nIncl X) (O.nIncl Y) (R.nGen.sub x) := by
  rw [R.exact_nGen.sub_push, ← mul, cyl]
  rfl

theorem right (X : O.N) (y : Sb (h.neutral Y)) :
    R.nGen.sub ((h.neutral.mul X Y).hom.push ((tLeft (h.neutral X)).sub y)) =
      (R.wireOver m.bundleT).ten.lcyl (Y := O.nIncl Y) (O.nIncl X) (R.nGen.sub y) := by
  rw [R.exact_nGen.sub_push, ← mul, lcyl, ← TensorPP.ofCategory_lcyl]
  exact (R.wireSys.pull_lcyl (m.bundleT.seq R.genT) _ (Y := O.nIncl Y) _).symm

end NWire
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
